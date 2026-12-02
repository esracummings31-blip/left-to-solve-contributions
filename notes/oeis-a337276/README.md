# oeis-a337276 (Enots Wolley: every 2·odd appears), research notes, 2026-12-01

Status: conjecture **not proved unconditionally**. Nothing submitted upstream for this problem.

## Kernel-checked conditional reduction (`reduction.lean`, session 2)
Against the corrected statement (`statement_fixed.lean`, module `OMAStatements.S_oeis_a337276_fixed`).
All theorems: axioms exactly `propext, Classical.choice, Quot.sound`; no `sorry`.
Check: `lake env lean reduction.lean` inside a formal-conjectures checkout with the fixed statement module.

Main results (here `x k` is A336957(k+2), the newest term of the prefix `terms k`):
- `main_of_properRatio : ProperRatio → ∀ n, Odd n → ∃ k, 1 ≤ k ∧ wolley k = 2 * n` (weakest hypothesis).
  Also `main_of_properExcess`, `main_of_fullStartFinite`, `main_of_episodeExclusion` for stronger hypotheses.
  Chain: ProperRatio → FullStartFinite → EpisodeExclusion → surjectivity → main.
- `range_of_properRatio : ProperRatio → (0 < m → (Appears m ↔ m = 1 ∨ m = 2 ∨ TwoPrimes m))` (Theorem 1.1, conditional).
- `surjective_of_episodeExclusion`: under `EpisodeExclusion`, every positive `m` with two distinct prime
  factors occurs (Nichols Theorem 1.1); `twoPrimes_x_succ`: every later term has two distinct primes.
- Unconditional lemmas: `prime_recurs` (every prime divides infinitely many terms, Nichols Lemma 4.1 /
  Shannon–Sloane Thm 6), `debut_shape` (a prime's debut term is `b·Q`, Lemma 2.3), `debut_exists`,
  `historical` and `cutoff_exists` (Lemma 2.2), `full_return` (Lemma 2.11), `episode_grammar` /
  `proper_pred_full` (Cor 2.12), `proper_le_full_add` (P_N ≤ F_N + C₀, eq. (3.1)), `fcount_unbounded`,
  `near_height_replacement` (Lemma 5.1, with `rescale_down` = Lemma 4.3), `full_envelope` and
  `proper_unbounded` (Cor 5.2), `sieve_family_historical` (combinatorial core of Lemma 5.4),
  `exchange_historical` (local core of Lemma 7.3), `eventual_cover` (Lemma 9.1 given the hypothesis),
  plus `terms_succ_spec` and `every_prime_seen`.
- Nichols Lemma 4.4 (quantitative prime recurrence), unconditional: `large_debut_bounded` (Steps 1–3: a debut of a
  prime Q > U at index k+1 forces x (k+3) ≤ p·U), `large_debuts_card` (Step 4), `primeCounting_frontier`
  ((4.2): if every prime below Q is seen by N then π(Q) ≤ π(U) + p·U + 3, U = largest p-multiple so far),
  `frontier_chebyshev` ((4.3) explicitly, via Mathlib's Chebyshev bounds: Q·log 2 − log(Q+1) ≤ ((p+1)U+4)·log Q),
  and `prefix_bound_of_frontier` (Lemma 2.4 input to (4.4)).
- `alpha_gt_beta` (Lemma 8.4: with Σ_T = ∏_{t∈T} 1/(t−1), α_T = (3/16)(1/p+1/q), β_T = Σ_T·log(4/3), any
  primes p < q in T give β_T < α_T), `fifo` (Lemma 2.7(1): same-support values are selected in increasing order),
  `appears_of_frequent_support` (Lemma 2.7(2): a support selected infinitely often is saturated).
- `pmultiple_bound`, `frontier_of_proper_bound` (Cor 5.3, elementary part: every p-multiple so far is at most
  max(B0, p·H) where H bounds the proper terms; then (5.2) in explicit Chebyshev form).
- Faithfulness of the corrected statement: `novelty_forced` (Lemma 2.1, "only if": in any infinite valid sequence
  novelty holds), `seqA_valid` and `seqA_lex_least` (the formal sequence is valid and, among all infinite valid
  sequences 1, 2, ... agreeing with it so far, its next term is least, i.e. it is the lexicographically earliest
  one, A336957's definition), `wolley_eq_seqA`, and `continuation_exists` (Lemma 2.1 "if": a valid finite
  prefix whose last term is novel extends to an infinite valid sequence).
- `pcount_ge_sieve` (Lemma 5.4, counting core: the number of proper terms so far is at least
  #{u : 1 < u, t·u < H, gcd(u, m·A·V) = 1}; Nichols' Mertens-based lower bound for that sieve count is not done).
- `repeated_large_primes` (Lemma 6.3, explicit: at most X/Y integers n ≤ X are divisible by r² for a prime r > Y).
- `check_output.txt`: the `lake env lean reduction.lean` output (45 `#print axioms` lines, all
  `[propext, Classical.choice, Quot.sound]`).

The remaining hypothesis, `ProperRatio` (Nichols' inequality (8.6)): for an omitted `m` with two distinct
prime factors, if a `P(m)`-free term followed by a `P(m)`-full term happens infinitely often, then there is
`a ≥ 1` such that at arbitrarily late `N`, `(a+1)·F_N ≤ a·P_N` (F_N, P_N = numbers of `P(m)`-full / proper
terms among x 0..x N). Nichols gets this from §§6–8 (good sources, weighted prime-exchange multigraph; prime
number theorem and Mertens). It is not proved here.
Caveat: the hypothesis only talks about omitted `m`, so the conjecture trivially implies it; the value is in
isolating the analytic step as a single counting inequality, with everything else kernel-checked.

## Earlier files
- `prior.md`: why this problem, what was found, both sessions.
- `statement_upstream.lean`: code of the merged upstream statement (buggy: no `0 < m`).
- `statement_fixed.lean`: same with `0 < m ∧` added.
- `welldef.lean`: `terms_succ_spec`, `every_prime_seen` (also contained in `reduction.lean`).
- `note.txt`: desk note drafted for a statement_seems_false release. NOT posted: desk returned 429 queue_full.
- `statement-bug/`: evidence of the translation bug, **not** a refutation of the conjecture. Not submitted.
