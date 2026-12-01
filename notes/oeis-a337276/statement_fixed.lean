import Mathlib

/-!
# OEIS A337276: index of appearance of 2n in the Enots Wolley sequence A336957

Statement fix of the merged `statements/oeis-a337276.lean` (PR #113431): the candidate set in
`next` lacked `0 < m`. With `m = 0` allowed, `next [2, 1] = 0` (gcd 0 2 = 2, gcd 0 1 = 1,
3 ∣ 0 and 3 ∤ 2), so the formalized sequence was 1, 2, 0, 0, ... and `main` was false for
n = 3 for a trivial reason. Only `0 < m ∧` is added; everything else is unchanged.
-/

namespace OMA.S_oeis_a337276

/-- The next Enots Wolley term after the list `L` (newest first): the least positive `m` not in `L`
with `gcd(m, L[0]) > 1`, `gcd(m, L[1]) = 1`, and a prime factor of `m` not dividing `L[0]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0) ∧ Nat.gcd m (L.getD 1 0) = 1 ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ L.getD 0 0}

/-- The first `k + 2` terms of A336957, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A336957(n), the Enots Wolley sequence (offset 1). -/
noncomputable def wolley (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- A337276: for every odd `n`, `2n` appears in A336957. -/
theorem main : ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ wolley k = 2 * n := by
  sorry

end OMA.S_oeis_a337276
