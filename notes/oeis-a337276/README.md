# oeis-a337276 (Enots Wolley: every 2·odd appears), research notes, 2026-12-01

Status: conjecture **not proved**. Nothing submitted upstream for this problem.
- `prior.md`: why this problem, what was found, why the run stopped.
- `statement_upstream.lean`: code of the merged upstream statement (buggy: no `0 < m`).
- `statement_fixed.lean`: same with `0 < m ∧` added.
- `welldef.lean`: checked against the fixed statement (axioms propext, Classical.choice, Quot.sound):
  `terms_succ_spec` (each step well defined, invariants) and `every_prime_seen` (every prime divides a term).
- `note.txt`: desk note text drafted for a statement_seems_false release. NOT posted: desk returned 429 queue_full.
- `statement-bug/`: evidence of the translation bug, **not** a refutation of the conjecture.
