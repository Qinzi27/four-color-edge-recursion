# Fixed-board translation, 2026-12-28

The height-three proof uses a tuple of rows. To cover longer words, use
induction on a list of packed rows for a completion, then induction on
the location of the released cell. Generate a direct contradiction from
the last empty clause, keeping only its transitive dependencies. Each
derived literal is checked against a real edge, pin or frame condition.
No random trials or search. First translate all fixed cases at heights
5, 7 and 9, then the remaining fixed heights in increasing order subject to
compilation limits. Reference populations and file digests are in PLAN.md.
Use at most 4,000 input steps per case and 120 CPU seconds for translation.
Check the generated files byte for byte with Python 3.10+ and rebuild each
Lean module in at most 600 seconds. A build failure leaves the affected
conclusions unverified. No extrapolation from successful heights.
The template families and the upper bounds require separate arguments.
