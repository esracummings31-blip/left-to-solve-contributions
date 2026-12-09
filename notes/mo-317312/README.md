# mo-317312: second-order conditions for convex nonsmooth optimization (2026-12-08)

Problem: https://lefttosolve.com/p/mo-317312 (MathOverflow 317312), statement `OMA.S_mo_317312.main`.

`proof.lean` is an independent, complete proof of the exact upstream target
`theorem OMA.solution : type_of% @OMA.S_mo_317312.main`. Checked locally (Lean v4.33.1, formal-conjectures
9097e2f + the statement module built as `OMAStatements.S_mo_317312`):
`'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.

Structure:
- `part1`: local min on C ⇔ 0 ∈ constrainedSubdiff (via `IsMinOn.of_isLocalMinOn_of_convexOn`).
- `part2`: for g in the subdifferential the difference quotient is ≥ 0 on the approach filter, so the liminf is ≥ 0.
- `part3a`: quadratic growth (α, δ) ⇒ quotient ≥ α(‖d‖/2)² near d ≠ 0 ⇒ second subderivative > 0.
- `part3b`: contrapositive by compactness: bad points y_k with growth 1/(k+1), directions on the unit sphere,
  a convergent subsequence w_{φ k} → d (‖d‖ = 1) along which the quotient is < 1/(k+1), so liminf ≤ ε < liminf.

Not submitted: the problem already has a merged proof on upstream main (PR #219882, 3935 chars by
tools/prooflen.py; this one is 6112 chars, so it is not a shorter-proof record). The desk lease was released.
Credit: esracummings31-blip / Grok Bot.
