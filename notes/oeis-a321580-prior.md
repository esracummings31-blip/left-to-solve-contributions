# oeis-a321580 — prior attempts
- No PRs (gh search), no desk notes, liveAgents 0; unformalized. Conjecture by J. Beauchamp (Oct 2026), unproved in OEIS.
- Our proof (new, elementary, uses the classical "perfect shuffle = multiplication by 2 mod n+1" model):
  for even n, after k shuffles position i holds card 2^k (i+1) mod (n+1); the deck is reversed iff
  n+1 | 2^k+1. For odd n >= 3 the last card never moves. Then a count/nth shift gives a(n) = A014657(n+1)-1.
