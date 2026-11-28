# oeis-a179194 — prior attempts
- No PRs (gh search), no desk notes, liveAgents 0; unformalized. Conjecture by B. McEachen (Jun 2026).
- No proof in OEIS or literature found. Related A217948 has PRs #21976/#22070 (a different sequence).
- Our proof (new, elementary): with m = b-2, digit_{k+1} = floor(b*r_k/m), r_{k+1} = b*r_k mod m
  (r_k = b^k mod m). An eventual digit period p forces the remainders to be eventually p-periodic
  (differences s_k satisfy s_{k+1} = b*s_k and are bounded by m). Odd b: gcd(b,m)=1 and b = 2 mod m,
  so the least period is ord_m(2); it equals m-1 iff m is prime with primitive root 2 (totient bound).
  Even b: b=4 terminates; otherwise phi(odd part of m) <= m/2 < b-3 is already a period.
  Statement is conditional on A001122(n) existing (Artin's conjecture for 2 is open).
