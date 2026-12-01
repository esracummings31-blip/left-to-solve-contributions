import Mathlib

namespace OMA.S_oeis_a337276

noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0) ∧ Nat.gcd m (L.getD 1 0) = 1 ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ L.getD 0 0}

noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

noncomputable def wolley (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ wolley k = 2 * n := by
  sorry

end OMA.S_oeis_a337276
