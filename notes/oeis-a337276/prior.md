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
