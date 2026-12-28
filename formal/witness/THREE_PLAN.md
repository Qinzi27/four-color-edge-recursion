# Three-row instances · 2026-12-28

Use the two existing frozen gzip files. Select the three boards named 2-3x15,
3-3x15 and 2-3x18. Transfer the last board to budget 3 by monotonicity of
minimality. Only the backwards dependency closure of the empty clause is
needed. Emit direct proofs from pins, sides, the two frames and individual
edges. Supply one completed board per occupied position. The kernel checks
the finite goals by ordinary decision and verifies the universal elimination
of one release. All board heights are 3, with no upper-bound claim.

Use only Python 3.10+ standard modules. The translation has no search and no
random choices, at most 3,000 source steps and 120 seconds CPU. Compare
the output text with the checked-in file on replay. Reject truncation and
verify the checker with one altered assignment and one incorrect pin count
in separate temporary copies. Keep Lean's existing 600 second module limit.
No private data, extra proof assumptions, compiler evaluation or external
search is needed. A translation failure or failed build is inconclusive.
