# oeis-a109746 — prior attempts
- No PRs (gh search), no desk notes, liveAgents 0; unformalized.
- Conjectures: a(p)=p-1, a(2p)=p-1 (original), Blomberg 2015 (squarefree lcm, p^2, 2^k),
  Whitmore 2020 (a(n) = A002322(n) + A051903(n) - 1).
- Already PROVED on paper by C. Burnette, arXiv:2207.14283 (2022), p. 11. So this is a
  FORMALIZATION, not a new result.
- Our Lean proof: m^(k+lambda) = m^k mod n for k >= max exponent (prime-power-wise via
  carmichael_dvd / pow_carmichael); distinctness of exponents 1..e-1+lambda via m = p with
  v_p(n)=e and a unit of order lambda; the special cases follow from Mathlib's carmichael lemmas.
