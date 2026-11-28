# oeis-a206824 — prior attempts
- No PRs (gh search), no desk notes, liveAgents 0; unformalized. Conjectures by M. De Vlieger (Sep 2017), unproved in OEIS.
- Our proof (new, elementary): s(k) = s(n) (mod n) iff k(k+1) = n(n+1) in ZMod(2n). The number of solutions
  in ZMod(2n) is multiplicative (ZMod.chineseRemainder) with 2 solutions modulo each prime power
  (x(x+1)=0 mod odd p^a or mod 2; x(x+1)=2^e mod 2^(e+1) when n is even), so 2^omega(2n).
  The involution k -> 2n-1-k halves this onto [0,n); k=0 is a solution iff n is odd. All four conjectures follow.
