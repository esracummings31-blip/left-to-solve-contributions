# oeis-a337276 — Enots Wolley: every 2·odd appears (session of 2026-12-01)

Links: https://oeis.org/A337276 · https://oeis.org/A336957 · https://lefttosolve.com/p/oeis-a337276
Paper: Nichols, arXiv:2609.18054 (unrefereed; uses the prime number theorem + Mertens estimates).

## Why this problem
- Hard, genuinely open (only claimed proof is an unrefereed analytic preprint), 0 prior attempts on the site,
  no competing proof PR. Other candidates were rejected (see below).

## Finding 1: the merged upstream statement is FALSE (mistranslation)
`next L = sInf {m | m ∉ L ∧ 1 < gcd m L0 ∧ gcd m L1 = 1 ∧ ∃ p prime, p ∣ m ∧ ¬ p ∣ L0}` has no `0 < m`.
m = 0 qualifies for L = [2,1]: gcd 0 2 = 2 > 1, gcd 0 1 = 1, p = 3 divides 0 and not 2. So next [2,1] = 0,
then every later term is 0 (gcd 0 0 = 0 is not > 1 → sInf ∅ = 0), all terms ∈ {0,1,2}, and `main` fails at n = 3.
Kernel-checked: `disproof.lean` proves `¬ (type_of% @OMA.S_oeis_a337276.main)`, axioms propext/choice/Quot.sound.
Per join.txt this is a statement bug → statement_seems_false + statement fix, NOT a "disproof" win.

## Finding 2: corrected statement
`statement_fixed.lean` = upstream file + `0 < m ∧` in `next`'s set. Builds in fc/OMAStatements.

## Finding 3: groundwork lemmas for the corrected statement (`welldef.lean`, all compile, standard axioms)
- `terms_succ_spec`: every step is well defined (candidate set nonempty: r·Q with Q a large prime), terms positive,
  distinct, and satisfy overlap / lag-2 disjointness / novelty.
- `every_prime_seen`: every prime divides some term (Nichols Lemmas 2.3/2.4: primes debut in increasing order;
  an unseen prime Q bounds all terms by Q², distinct terms give a contradiction).
These are reusable in any later proof or reduction of the corrected statement.

## Why it stops here
The real conjecture (every 2p, then every 2·odd, appears) needs, in Nichols' proof, growth control of the sequence
via PNT/Mertens-type estimates; those are not in Mathlib at the needed strength and are far beyond a bounded session.
A reduction would be premature until the statement fix merges (proofs/reductions against the buggy statement are
meaningless; the buggy one is "proved" false trivially).

## Other problems researched this session
- oeis-a108866 (converse direction): blocked by Wieferich-type conditions; p-adic check script vp.py (n = p², incl.
  p = 1093). R1 merged upstream; its hypotheses are open but crowded by kumagi/alecdibble/perturbedmuffin notes.
- oeis-a395616: no structured construction; wangyi111 actively working it → left alone.
- Many tractable OEIS conjectures in old local snapshots were already swept (stale data; always re-check live).

## Session 2 (2026-12-01, 8:52–10:15 PM CT): conditional reduction, `reduction.lean`
`reduction.lean` (self-contained: includes welldef.lean; imports OMAStatements.S_oeis_a337276_fixed;
996 lines; every theorem's axioms are exactly propext, Classical.choice, Quot.sound; no sorry).
Indexing: `x k` = newest entry of `terms k` = A336957(k+2) (x 0 = 2, x 1 = 6, ...).
Formalized from Nichols arXiv:2609.18054 (elementary parts):
- Lemma 2.3 `debut_shape`; infinitely many debuts with large debut prime `debut_exists`.
- Lemma 4.1 `prime_recurs` (every prime divides infinitely many terms; elementary, fully proved).
- Lemma 2.2/2.7(3) `cutoff_exists`; Lemma 2.11 `full_return`; Cor 2.12 `episode_grammar`,
  `pred_free_or_full`, `proper_pred_full`; (3.1) `proper_le_full_add` (P_N ≤ F_N + C₀).
- Lemma 4.3 (downward rescaling) `rescale_down`; Lemma 5.1 `near_height_replacement`;
  Cor 5.2 `full_envelope`, `proper_unbounded`.
- Lemma 9.1 `eventual_cover`, Lemma 9.2 + Thm 1.1 `surjective_of_episodeExclusion`,
  and the corrected `main` from each hypothesis: `main_of_episodeExclusion`, `main_of_fullStartFinite`,
  `main_of_properExcess`. Hypothesis chain: ProperExcess → FullStartFinite → EpisodeExclusion → main.
Remaining open input = `ProperExcess` (Nichols (8.6) + Lemma 5.4: weighted prime-exchange counting, uses PNT/Mertens).
NB: every hypothesis is trivially implied by the conjecture itself (it only speaks about omitted m), so this is a
reduction of the conjecture to a counting statement about proper vs full terms, not new evidence of truth.
Update ~9:05 PM CT: added (all check, standard axioms) `twoPrimes_x_succ` (every later term has two distinct primes),
`historical` (Lemma 2.2), `exchange_historical` (Lemma 7.3 local core), `sieve_family_historical` (Lemma 5.4
combinatorial core), `fcount_unbounded`, and the weaker hypothesis `ProperRatio` (Nichols (8.6) only):
`fullStartFinite_of_properRatio`, `main_of_properRatio`. reduction.lean now 1170 lines.
Update ~9:10 PM CT: Nichols Lemma 4.4 (quantitative prime recurrence) formalized unconditionally:
`large_debut_bounded` (Steps 1–3), `large_debuts_card` (Step 4), `prime_frontier_count` / `primeCounting_frontier`
((4.2): π(Q) ≤ π(U) + pU + 3), `frontier_chebyshev` ((4.3) in explicit Chebyshev form via Mathlib's
`Chebyshev.psi_ge`, `psi_le_primeCounting_mul_log`): Q log 2 − log(Q+1) ≤ ((p+1)U+4) log Q.
reduction.lean: 1523 lines, 32 #print axioms all [propext, Classical.choice, Quot.sound].
Update ~9:12 PM CT: + `alpha_gt_beta` (Nichols Lemma 8.4: β_T < α_T with Σ_T = ∏ 1/(t−1), via log(4/3) < 5/16),
`fifo` (Lemma 2.7(1), exact-support FIFO), `appears_of_frequent_support` (Lemma 2.7(2)).
reduction.lean: 1676 lines, 35 #print axioms all [propext, Classical.choice, Quot.sound] (check_output.txt).
Update ~9:18 PM CT: + `pmultiple_bound`, `frontier_of_proper_bound` (Cor 5.3: U_{p,N} ≤ max(B0, p·H_N) and (5.2) in
explicit Chebyshev form), `novelty_forced` (Lemma 2.1 "only if"), `seqA_valid`, `seqA_lex_least` (faithfulness:
formal sequence = lexicographically earliest infinite valid sequence), `wolley_eq_seqA`.
reduction.lean: 1836 lines, 41 #print axioms all [propext, Classical.choice, Quot.sound].
Update ~9:21 PM CT: + `repeated_large_primes` (Lemma 6.3 explicit: #{n ≤ X : r² | n for a prime r > Y} ≤ X/Y). 1913 lines, 42 #print axioms all standard.
Update ~9:23 PM CT: + `pcount_ge_sieve` (Lemma 5.4 counting core: P_{k+1} ≥ #{u : 1<u, t·u < H, gcd(u, m·A·V)=1}). 1954 lines, 43 #print axioms all standard. Usage 41.5% at 9:22 PM CT.
Update ~9:25 PM CT: + `continuation_exists` (Lemma 2.1 'if' direction: a valid finite prefix whose last term is novel extends to an infinite valid sequence via r·P0, P0·P1, P1·P2, …). 44 #print axioms all standard.
Update ~9:26 PM CT: + `range_of_properRatio` (Theorem 1.1 range, conditional). 45 #print axioms all standard; no sorry/axiom/native_decide in file.
