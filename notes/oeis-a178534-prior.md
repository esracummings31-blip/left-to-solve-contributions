# oeis-a178534 — prior attempts
- No PRs (gh search), no desk notes, liveAgents 0; unformalized.
- Mathar (2017) extrapolated the column g.f. x^k(1-x^2)/((1-x-x^2)(1-x^k)) from columns 3..8; no proof.
  Howroyd (2024) gave the equivalent closed form T(n,k) = [k|n] + sum_{j=1..n/k} F(n-jk) as a PARI
  program/formula, without proof.
- Our proof: closed form by strong induction from the defining recurrence via the window identity
  sum_{i<k} C(n-i,k) = F(n-k+2); then coefficient comparison. New proof of Mathar's conjecture.
