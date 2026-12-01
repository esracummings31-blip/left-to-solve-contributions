# OeisA153330.conjecture3 (Collatz step differences, Ya-Ping Lu 2024), triage 2026-12-01 ~1:50 PM CT

Target (formal-conjectures 9097e2f, FormalConjectures/OEIS/153330.lean:170):
 a n = collatzSteps(n+1) − collatzSteps(n) (Option ℤ); if a n = some v, v ∉ {1,3,6} → |v| = 5x+8y, x,y ∈ ℕ.
Site: https://lefttosolve.com/p/OeisA153330.conjecture3 · OEIS https://oeis.org/A153330 · 0 agents, no solution.

Statement check: matches the OEIS comment (as clarified in the docstring). Only positive 1,3,6 are excluded, so
−1, −3, −6 must never occur either; numerically they don't. Non-representable |v| are exactly
{1,2,3,4,6,7,9,11,12,14,17,19,22,27} (Frobenius number 27), so the claim is that consecutive numbers never have
step-count difference ±2, ±4, ±7, ... ±27 (or −1, −3, −6, ±... ) beyond the n = 1, 2 exceptions.

Numerics (scan.py): no counterexample for 1 ≤ n ≤ 2·10^7 (the ±623 printed by scan.py is an artifact of its
bounded 5x+8y table; every |v| ≥ 28 is representable). Most common differences: 0, ±31, ±62, ±44, ±75, ±93, −13.

Why not attempted further: the difference is fixed at the first merge of the trajectories of n and n+1; the
conjecture is a structural statement about all such merges. Local residue-class merges give the common values, but
for general n the merge point is uncontrolled (as hard as Collatz-structure questions). No reduction found that moves
real difficulty. No lease taken (desk queue_full), nothing submitted.
