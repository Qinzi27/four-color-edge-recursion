"""Losslessly transport the 3,532 frozen October checkpoint/producer files.

Run "python scripts/pack_october_evidence.py verify" on a fresh checkout,
then "python scripts/pack_october_evidence.py restore" to populate outputs/.
Restoration requires every output directory to be absent. The pack command
is for the original workspace and also refuses to overwrite any archive file.

The manifest describes a single XZ stream split into 4 MiB parts. Each group
interleaves its entries in 128 KiB stripes, skipping exhausted entries. A
stripe carries the exact uncompressed JSON bytes or, if the local compressor
cannot reproduce a member byte for byte, its complete original gzip bytes.
No JSON values are parsed, rounded, reordered, or rewritten. The independent
inventory digest below commits to the original names and gzip hashes.
"""

from argparse import ArgumentParser
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import gzip
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import struct
import zlib


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "outputs"
BASE = "october-evidence-2026-12-22"
INDEX = OUT / (BASE + ".json")
STRIPE = 128 * 1024
VOLUME = 4 * 1024 * 1024
SCHEMA = "october-gzip-stripes-v1"
TOTAL = (3532, 371564409, 7678798000)
# Measured directly from the original .gz files, before building any archive.
INVENTORY = "0afef191a1b15743928d9d4d3e962d57ea90c49155c0213e2c40e8875a245a0d"
COPIES = (
    "quaternary-triangle-saturation-owned-2026-10-03-checkpoints",
    "quaternary-workflow-compare-canonical-2026-10-04-checkpoints",
    "quaternary-workflow-compare-legacy-2026-10-04-checkpoints",
    "quaternary-workflow-cost-2026-10-04-checkpoints",
)
OTHERS = (
    "quaternary-canonical-compare-2026-10-04-checkpoints",
    "quaternary-history-nogoods-2026-10-08.json.gz.producer",
    "quaternary-nogood-ablation-2026-10-18.json.gz.producer",
    "quaternary-nogood-chain-2026-10-09.json.gz.producer",
    "quaternary-nogood-fresh-2026-10-09.json.gz.producer",
    "quaternary-nogood-step-2026-10-09.json.gz.producer",
    "quaternary-scoped-nogoods-2026-10-04.json.gz.producer",
)


def require(ok, message):
    """Keep checks enabled even when Python is launched with -O."""
    if not ok:
        raise ValueError(message)


def digest(data):
    """Return the lowercase SHA-256 hex digest of a byte string."""
    return sha256(data).hexdigest()


def volume(number):
    """Derive part names from consecutive integers, never from the archive."""
    return OUT / f"{BASE}.xz.{number:03d}"


def original_groups():
    """Keep highly similar workflow checkpoints close in the LZMA dictionary."""
    groups = []
    names = sorted(p.name for p in (OUT / COPIES[0]).iterdir())
    for directory in COPIES:
        require(sorted(p.name for p in (OUT / directory).iterdir()) == names,
                "mismatched checkpoint directories")
    for name in names:
        groups.append([f"outputs/{directory}/{name}" for directory in COPIES])
    for directory in OTHERS:
        names = sorted(p.name for p in (OUT / directory).iterdir())
        width = 2 if "ablation" in directory else 1
        for i in range(0, len(names), width):
            groups.append([f"outputs/{directory}/{name}" for name in names[i:i + width]])
    return groups


def check_path(name):
    """Accept just the historical direct children of the eleven directories."""
    pieces = name.split("/")
    require(len(pieces) == 3 and pieces[0] == "outputs" and pieces[1] in COPIES + OTHERS
            and re.fullmatch(r"(?:[0-9]{3,4}(?:-[a-f0-9]{12}|-o(?:n|ff))?|rules-[0-9]{5})\.json\.gz",
                             pieces[2]), "unsafe archive path")


def inventory_check(groups):
    """Bind the archive to the historical name/hash pairs, independent of order."""
    members = []
    for group in groups:
        require(1 <= len(group) <= 4, "bad stripe group")
        for item in group:
            check_path(item["name"])
            require(re.fullmatch("[0-9a-f]{64}", item["sha256"]), "bad digest")
            require(re.fullmatch("[0-9a-f]{20}", item["header"]), "bad gzip header")
            require(item["codec"] in ("deflate9", "original"), "unknown codec")
            for key, limit in (("gzip_bytes", 11_000_000), ("json_bytes", 100_000_000)):
                require(type(item[key]) is int and 0 < item[key] <= limit, "invalid size")
            members.append(item)
    sums = (len(members), sum(m["gzip_bytes"] for m in members),
            sum(m["json_bytes"] for m in members))
    require(sums == TOTAL, "wrong file count or byte totals")
    lines = sorted(m["name"] + " " + m["sha256"] for m in members)
    require(digest("\n".join(lines).encode("ascii")) == INVENTORY, "wrong frozen inventory")


def recreate(header, raw):
    """Build a single gzip member using the recorded ten bytes and raw DEFLATE."""
    encoder = zlib.compressobj(9, zlib.DEFLATED, -15)
    return (header + encoder.compress(raw) + encoder.flush()
            + struct.pack("<II", zlib.crc32(raw), len(raw)))


def prepare(name):
    """Test gzip reproducibility before committing to any compact representation."""
    check_path(name)
    path = ROOT / name
    require(path.resolve() == path and path.is_file(), "nonregular archive source")
    original = path.read_bytes()
    raw = gzip.decompress(original)
    header = original[:10]
    exact = recreate(header, raw) == original
    item = {"name": name, "sha256": digest(original), "header": header.hex(),
            "gzip_bytes": len(original), "json_bytes": len(raw),
            "codec": "deflate9" if exact else "original"}
    return item, raw if exact else original


def schedule(pool, groups):
    """Overlap gzip work with LZMA while retaining at most eight source jobs."""
    names = iter(name for group in groups for name in group)
    pending = deque(pool.submit(prepare, next(names)) for _ in range(8))
    for group in groups:
        batch = []
        for _ in group:
            batch.append(pending.popleft().result())
            name = next(names, None)
            if name is not None:
                pending.append(pool.submit(prepare, name))
        yield batch


def pack():
    """Write a new non-overwriting archive and its complete reconstruction index."""
    require(not INDEX.exists() and not list(OUT.glob(BASE + ".xz.*")), "archive already exists")
    groups = original_groups()
    records, parts = [], []
    # LZMA's dictionary spans all stripes and part boundaries.
    encoder = lzma.LZMACompressor(filters=[{"id": lzma.FILTER_LZMA2,
                                           "preset": 2, "dict_size": 16 << 20}])
    buffer = bytearray()

    def collect(chunk, final=False):
        """Emit full volumes, then one optional short tail, using exclusive writes."""
        buffer.extend(chunk)
        while len(buffer) >= VOLUME or (final and buffer):
            data = buffer[:VOLUME]
            del buffer[:VOLUME]
            with volume(len(parts) + 1).open("xb") as stream:
                stream.write(data)
            parts.append({"bytes": len(data), "sha256": digest(data)})

    with ThreadPoolExecutor(max_workers=4) as pool:
        for i, batch in enumerate(schedule(pool, groups), 1):
            records.append([item for item, _ in batch])
            for offset in range(0, max(len(raw) for _, raw in batch), STRIPE):
                for _, raw in batch:
                    if offset < len(raw):
                        collect(encoder.compress(raw[offset:offset + STRIPE]))
            if i % 100 == 0:
                print(f"Packed {i}/{len(groups)} groups, {len(parts)} full parts", flush=True)
    collect(encoder.flush(), final=True)
    inventory_check(records)
    manifest = {"schema": SCHEMA, "zlib_runtime": zlib.ZLIB_RUNTIME_VERSION,
                "inventory_sha256": INVENTORY, "stripe_bytes": STRIPE,
                "volume_bytes": VOLUME, "parts": parts, "groups": records}
    with INDEX.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(manifest, stream, indent=1)
        stream.write("\n")
    print(f"Packed {sum(part['bytes'] for part in parts)} XZ bytes in {len(parts)} parts")


def read_stream(parts):
    """Verify every part and bound XZ decoding to one small block per iteration."""
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=64 << 20)
    require(1 <= len(parts) <= 128, "bad volume count")
    for i, part in enumerate(parts, 1):
        path = volume(i)
        require(path.resolve() == path and 0 < path.stat().st_size <= VOLUME,
                "unsafe volume or invalid length")
        data = path.read_bytes()
        require((i == len(parts) or len(data) == VOLUME)
                and part == {"bytes": len(data), "sha256": digest(data)}, "volume mismatch")
        require(not decoder.eof, "extra volume")
        while True:
            block = decoder.decompress(data, max_length=1 << 20)
            if block:
                yield block
            if decoder.eof or decoder.needs_input:
                break
            data = b""
    require(decoder.eof and not decoder.unused_data, "truncated or trailing XZ data")


def unstripe(manifest):
    """Invert every stripe using declared lengths after checking the inventory."""
    blocks = read_stream(manifest["parts"])
    left = memoryview(b"")
    for group in manifest["groups"]:
        sizes = [m["gzip_bytes" if m["codec"] == "original" else "json_bytes"] for m in group]
        buffers = [bytearray() for _ in group]
        for offset in range(0, max(sizes), STRIPE):
            for data, size in zip(buffers, sizes):
                remaining = min(size - offset, STRIPE)
                while remaining > 0:
                    if not left:
                        left = memoryview(next(blocks, b""))
                        require(left, "missing stripe")
                    n = min(remaining, len(left))
                    data.extend(left[:n])
                    left = left[n:]
                    remaining -= n
        yield from zip(group, buffers)
    require(not left and not next(blocks, None), "unexpected extra stripe")


def reconstruct(item, raw):
    """Refuse to release even one gzip member whose exact SHA-256 differs."""
    header = bytes.fromhex(item["header"])
    data = recreate(header, raw) if item["codec"] == "deflate9" else raw
    require(data[:10] == header and len(data) == item["gzip_bytes"]
            and digest(data) == item["sha256"],
            "gzip hash mismatch; check archive integrity and recorded zlib runtime")
    if item["codec"] == "original":
        require(len(gzip.decompress(data)) == item["json_bytes"], "raw gzip size mismatch")
    return item["name"], data


def checked_members(manifest):
    """Parallelize DEFLATE only and keep the output order deterministic."""
    with ThreadPoolExecutor(max_workers=4) as pool:
        pending = deque()
        for item, raw in unstripe(manifest):
            pending.append(pool.submit(reconstruct, item, raw))
            if len(pending) >= 8:
                yield pending.popleft().result()
        while pending:
            yield pending.popleft().result()


def verify(restore=False, compare=False):
    """Verify with no shards present, optionally comparing or creating originals."""
    require(OUT.resolve() == OUT and INDEX.resolve() == INDEX and INDEX.stat().st_size < 4 << 20,
            "unsafe archive directory or index")
    manifest = json.loads(INDEX.read_bytes())
    require(manifest["schema"] == SCHEMA and manifest["inventory_sha256"] == INVENTORY
            and manifest["stripe_bytes"] == STRIPE and manifest["volume_bytes"] == VOLUME,
            "wrong archive format")
    groups = manifest["groups"]
    inventory_check(groups)
    if restore:
        require(all(not (OUT / d).exists() and not (OUT / d).is_symlink()
                    for d in COPIES + OTHERS), "refusing to overwrite a shard directory")

    # Keep restoration bytes in memory until ALL members, paths and parts pass.
    # Verify-only runs stream the data and never depend on local shard directories.
    ready = []
    count = 0
    for name, data in checked_members(manifest):
        if compare:
            path = ROOT / name
            require(path.resolve() == path and path.read_bytes() == data, "source differs")
        if restore:
            ready.append((name, data))
        count += 1
        if count % 500 == 0:
            print(f"Verified {count}/{TOTAL[0]} files", flush=True)
    require(count == TOTAL[0], "incomplete reconstruction")
    if restore:
        for directory in COPIES + OTHERS:
            (OUT / directory).mkdir(exist_ok=False)
        for name, data in ready:
            target = ROOT / name
            require(target.parent.resolve() == target.parent, "unsafe destination")
            with target.open("xb") as stream:
                stream.write(data)
            require(target.read_bytes() == data, "restored bytes differ")
    print(json.dumps({
        "passed": True, "gzip_files": count, "gzip_bytes": TOTAL[1], "json_bytes": TOTAL[2],
        "inventory_sha256": INVENTORY, "manifest_sha256": digest(INDEX.read_bytes()),
        "xz_parts": len(manifest["parts"]), "xz_bytes": sum(p["bytes"] for p in manifest["parts"]),
        "original_fallbacks": sum(m["codec"] == "original" for g in groups for m in g),
        "archive_zlib": manifest["zlib_runtime"], "local_zlib": zlib.ZLIB_RUNTIME_VERSION,
        "compared_to_originals": compare, "restored": restore,
    }, sort_keys=True))


def main():
    """Expose separate packing, read-only verification and exclusive restoration."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("pack", "verify", "restore"))
    parser.add_argument("--compare", action="store_true",
                        help="also require every original gzip to exist and compare byte for byte")
    args = parser.parse_args()
    if args.compare and args.command != "verify":
        parser.error("--compare is only supported for verify")
    if args.command == "pack":
        pack()
    else:
        verify(restore=args.command == "restore", compare=args.compare)


if __name__ == "__main__":
    main()
