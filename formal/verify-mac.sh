#!/bin/bash
# Build the local sources on Apple Silicon using only a verified temporary
# copy of the official release. No network request contains these proofs.
set -euo pipefail
cd "$(dirname "$0")"
if [[ "$(uname -sm)" != 'Darwin arm64' ]]; then
  echo 'This helper targets Apple Silicon only. Use check.py with Lean 4.22.0.' >&2
  exit 2
fi
# Select a Python 3.10+ interpreter, preferring an explicit override.
python=""
for candidate in "${PYTHON:-python3}" python3.13 python3.12 python3.11 python3.10; do
  if command -v "$candidate" >/dev/null && "$candidate" -c 'import sys; sys.exit(sys.version_info < (3, 10))'; then
    python="$candidate"
    break
  fi
done
if [[ -z "$python" ]]; then echo 'Python >= 3.10 required' >&2; exit 2; fi
if command -v lean >/dev/null && lean --version | grep -q 'version 4\.22\.0[, )]'; then
  exec "$python" -B check.py "$@"
fi
stage="$(mktemp -d "${TMPDIR:-/tmp}/strip-lean.XXXXXXXX")"
trap 'rm -rf -- "$stage"' EXIT
base='lean-4.22.0-darwin_aarch64'
file="$base.tar.zst"
expected='84b21a78dc2d3b08b235178faeee4da5c650dad5a9fcafb121022a697d6c56e2'
zipsha='3d0afcbc3e6c7a91afb1a744cdb3db1fe96fb5075bc17d5decadb0c189dec1e0'
# Sizes and SHA-256 strings come from leanprover/lean4 release v4.22.0.
matches() {
  [[ -f "$1" && $(stat -f '%z' "$1") == "$2" ]] &&
    [[ "$(shasum -a 256 "$1" | cut -d ' ' -f 1)" == "$3" ]]
}
if matches "$HOME/Downloads/$base.zip" 533485740 "$zipsha"; then
  cp "$HOME/Downloads/$base.zip" "$stage/$base.zip"
  matches "$stage/$base.zip" 533485740 "$zipsha"
  /usr/bin/ditto -x -k "$stage/$base.zip" "$stage"
else
  command -v zstd >/dev/null || { echo 'zstd required for .tar.zst' >&2; exit 2; }
  if matches "$HOME/Downloads/$file" 381005836 "$expected"; then
    cp "$HOME/Downloads/$file" "$stage/$file"
  else
    for repo in https://github.com/leanprover/lean4 https://mirror.sjtu.edu.cn/elan/leanprover/lean4; do
      echo "Checking $repo release v4.22.0"
      if curl --fail --location --proto '=https' --proto-redir '=https' \
           --connect-timeout 15 --max-time 600 --max-filesize 381005836 \
           --output "$stage/$file" "$repo/releases/download/v4.22.0/$file" &&
         matches "$stage/$file" 381005836 "$expected"; then break; fi
    done
  fi
  if ! matches "$stage/$file" 381005836 "$expected"; then
    echo "No verified archive obtained. Kernel check did not run." >&2
    exit 3
  fi
  zstd -dc "$stage/$file" | tar -x -f - -C "$stage"
fi
"$python" -B check.py --lean "$stage/$base/bin/lean" "$@"
