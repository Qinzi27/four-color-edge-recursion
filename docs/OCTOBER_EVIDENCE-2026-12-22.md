# Writing and evidence guide · 写作与复核索引

## Read in this order

1. [Private-leaf extension and geometric scheduling](PRIVATE_LEAF_EXTENSION-2026-12-22.md) gives the statement, proof, exact count and scope. The static theorem is independent of the heuristic.
2. [October obstacle](SAFE_COMMIT_OBSTRUCTION_RESULTS-2026-10-18.md) describes the two actual recorded runs and the fixed-precommitment check. The two modes share an input and its seventeen distinct raw prefix queries. They do not supply 34 independent instances.
3. [Sufficient conditions](SAFE_COMMIT_THEORY_DRAFT-2026-10-18.md) defines the candidate, Kempe, list and width conditions. The 504 audited commitments came from the off arm of a separate regression set. The [v3 check](../outputs/safe-commit-v3-recheck-2026-12-22.json) includes original anchors. The [withdrawal](../outputs/safe-commit-certificate-coverage-2026-10-18.withdrawn.json) and [self-test failure](../outputs/safe-commit-certificate-coverage-v2-2026-10-18.execution-failed.json) explain why versions 1 and 2 must be excluded.
4. [On/off study](QUATERNARY_NOGOOD_ABLATION_RESULTS-2026-10-18.md) compares 86 paired scenarios. Its nine learned initial exclusions changed no recorded decision sequence. The [fresh inputs](QUATERNARY_NOGOOD_FRESH_RESULTS-2026-10-09.md), [continuation](QUATERNARY_NOGOOD_CHAIN_RESULTS-2026-10-09.md), [single step](QUATERNARY_NOGOOD_STEP_RESULTS-2026-10-09.md), [history scope](QUATERNARY_HISTORY_NOGOODS_RESULTS-2026-10-08.md) and [raw scope](QUATERNARY_SCOPED_NOGOODS_RESULTS-2026-10-04.md) document earlier stages.

The [copy experiment](QUATERNARY_TRIANGLE_SATURATION_OWNED_RESULTS-2026-10-04.md),
[workflow breakdown](QUATERNARY_WORKFLOW_COST_RESULTS-2026-10-04.md),
[serialization comparison](QUATERNARY_CANONICAL_COMPARE_RESULTS-2026-10-04.md)
and [paired workflow](QUATERNARY_WORKFLOW_COMPARE_RESULTS-2026-10-04.md)
measure implementation costs. Keep these timings separate from mathematical claims.

## Reproduce the boundary count

Run from the repository root with Python 3.10 or newer. The standard library
suffices. Neither the archival shards nor a source PDF is needed for this part.

```sh
python scripts/verify_private_leaf_extension.py
```

Compare the JSON with [the recorded count](../outputs/private-leaf-extension-2026-12-22.json).
Its SHA-256 fields bind the prior graph input, the protocol and the verifier.
No existing output is replaced. The weighted join checks arbitrary leaf words.
Algorithmic reachability is established separately, only for the saved paths.

## Replay the two saved abstract paths

The historical reviewer binds 362 source items. One is a third-party paper
that is cited rather than redistributed. Obtain the [author PDF](https://kam.mff.cuni.cz/~bernard/pub/4c4t.pdf)
and keep it locally as `outputs/safe-commit-havel-source-2026-10-18.pdf`.
The required SHA-256 is
`3480389c4555befa0cb6b98ebc92eb2f08b21abdc26ce06b9ffa328725596207`.
A different edition will fail the original source check. The other 361 items
are project sources or research evidence. Keep the checkout's original line
endings. The original ablation runner has a per-file Git attribute for CRLF.

```sh
python outputs/safe-commit-obstacle-independent-review-2026-10-18.py --check-only
python scripts/recheck_private_leaf_path.py
```

The first command checks the static obstacle, including the planarity witness
and saved exact tree. The second checks the 16 SAT witnesses and the 874-node
UNSAT tree on the actual path and replays both structural certificates with
production and exact search guarded. It compares with both historical receipts
in memory, excluding only elapsed seconds. See the new [event check](../outputs/safe-commit-obstacle-path-recheck-2026-12-22-independent-review.json)
and [structural check](../outputs/safe-commit-obstacle-path-recheck-2026-12-22-structural-review.json).
The run stopped at its predeclared limit. No terminal solver outcome after
event 16 is inferred.

## Restore the older bulk evidence

The separate [inventory](../outputs/october-evidence-2026-12-22.json) and seven
XZ parts transport 3,532 gzip members from eleven directories. The original
bytes are preserved by recording headers, lossless JSON bytes and individual
gzip checksums. The [clean restoration check](../outputs/october-evidence-2026-12-22.verify.json)
compared every recovered member to the originals using Python 3.12.14 and
zlib 1.3.2. Another DEFLATE implementation may produce a different encoding.
An unequal digest stops restoration before a destination directory is created.

On a clean checkout, run the following commands in order. If the eleven original
directories are already present, run only the last command.

```sh
python scripts/pack_october_evidence.py verify
python scripts/pack_october_evidence.py restore
python scripts/pack_october_evidence.py verify --compare
```

Use a new output name for each additional certificate review.

```sh
python outputs/safe-commit-certificate-coverage-independent-review-2026-10-18.py --prefix outputs/safe-commit-certificate-coverage-v3-2026-10-18 --output outputs/my-v3-recheck.json
```

Machine logs, discarded temporary files, local handoff backups, and third-party
figures are excluded from the research archive. A historical receipt can refer
to the digest of a local log or an earlier working copy. Such references do not
constitute additional proof. The old dated records have been kept intact.

## December software checks

The native Windows runs of `python -m unittest discover -s tests -v` and
`python scripts/validate.py` each executed 2,207 test methods. Both returned
53 error records, including subtests, across the same 43 methods. All errors
occurred at the existing checkpoint writer's hard-link call (WinError 5).
There were 2,164 unaffected methods, zero assertion failures and zero skips.
The [native validation report](../outputs/validation-safe-commit-2026-12-22.json)
records a failed run.

The [separate diagnostic](../outputs/private-leaf-windows-supplement-2026-12-22.py)
uses Windows same-directory rename for publication of closed files, in its
own process only. It exercised the [43 affected methods](../outputs/private-leaf-windows-supplement-2026-12-22.plan.json)
without changing their test bodies, and separately ran the four mathematical
checks suppressed by the native validation failure. [All supplemental checks passed](../outputs/private-leaf-windows-supplement-2026-12-22.json).
This does not verify hard links or turn the native runs into passes.

## 中文写作提示

可以分三节写。第一节证明纯叶边界何时可延拓。第二节用前态完整见证和后态三色反证，解释为什么抽象调度第 16 次提交确实丢解。第三节用外面末步引理说明为何这个反例不能直接移植到外面未锚的几何调度。涉及旧实验时，只引用 v3 的 504 次证书核查，明确它与 32 点反例来自不同的输入集合。双锚与混合承诺仍待分析。
