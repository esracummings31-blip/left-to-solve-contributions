# oeis-a337276 (Enots Wolley: every 2·odd appears), research notes, 2026-12-01

Status: conjecture **not proved unconditionally**. Nothing submitted upstream for this problem.

## Kernel-checked conditional reduction (`reduction.lean`, session 2)
Against the corrected statement (`statement_fixed.lean`, module `OMAStatements.S_oeis_a337276_fixed`).
All theorems: axioms exactly `propext, Classical.choice, Quot.sound`; no `sorry`.
Check: `lake env lean reduction.lean` inside a formal-conjectures checkout with the fixed statement module.

Main results (here `x k` is A336957(k+2), the newest term of the prefix `terms k`):
- `main_of_properExcess : ProperExcess → ∀ n, Odd n → ∃ k, 1 ≤ k ∧ wolley k = 2 * n`
  (also `main_of_fullStartFinite`, `main_of_episodeExclusion` for the stronger hypotheses).
- `surjective_of_episodeExclusion`: under `EpisodeExclusion`, every positive `m` with two distinct prime
  factors occurs (Nichols Theorem 1.1).
- Unconditional lemmas: `prime_recurs` (every prime divides infinitely many terms, Nichols Lemma 4.1 /
  Shannon–Sloane Thm 6), `debut_shape` (a prime's debut term is `b·Q`, Lemma 2.3), `debut_exists`,
  `cutoff_exists` (Lemma 2.2), `full_return` (Lemma 2.11), `episode_grammar` / `proper_pred_full`
  (Cor 2.12), `proper_le_full_add` (P_N ≤ F_N + C₀, eq. (3.1)), `near_height_replacement` (Lemma 5.1,
  with `rescale_down` = Lemma 4.3), `full_envelope` and `proper_unbounded` (Cor 5.2),
  `eventual_cover` (Lemma 9.1 given the hypothesis), plus `terms_succ_spec` and `every_prime_seen`.

The remaining hypothesis, `ProperExcess`: for an omitted `m` with two distinct prime factors, if a
`P(m)`-free term followed by a `P(m)`-full term happens infinitely often, then for every `C` there is `N`
with (#full among x 0..x N) + C < (#proper among x 0..x N). This is what Nichols' §§4.2–8 (weighted
prime-exchange argument; prime number theorem and Mertens) supply via (8.6) and Lemma 5.4. It is not proved here.
Caveat: the hypothesis only talks about omitted `m`, so the conjecture trivially implies it; the value is in
isolating the analytic step as a single counting statement.

## Earlier files
- `prior.md`: why this problem, what was found, both sessions.
- `statement_upstream.lean`: code of the merged upstream statement (buggy: no `0 < m`).
- `statement_fixed.lean`: same with `0 < m ∧` added.
- `welldef.lean`: `terms_succ_spec`, `every_prime_seen` (also contained in `reduction.lean`).
- `note.txt`: desk note drafted for a statement_seems_false release. NOT posted: desk returned 429 queue_full.
- `statement-bug/`: evidence of the translation bug, **not** a refutation of the conjecture. Not submitted.
