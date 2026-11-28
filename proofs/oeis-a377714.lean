import OMAStatements.S_oeis_a377714

namespace OMA.S_oeis_a377714.Pf
open OMA.S_oeis_a377714

abbrev G := ZMod 4 × ZMod 2

def c (m : ℕ) (g : G) : ℕ :=
  (Finset.univ.filter (fun w : Fin m → Fin 2 => ∑ i, gen (w i) = g)).card

lemma c_succ (m : ℕ) (g : G) : c (m + 1) g = c m (g - gen 0) + c m (g - gen 1) := by
  unfold c
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1 <;>
  · apply Finset.sum_congr rfl
    intro w _
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    congr 1
    apply propext
    constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel

def T (y : G → ℤ) : G → ℤ := fun g => y (g - gen 0) + y (g - gen 1)

lemma T00 (y : G → ℤ) : T y (0, 0) = y (3, 0) + y (0, 1) := by
  show y _ + y _ = _
  congr 1

lemma T01 (y : G → ℤ) : T y (0, 1) = y (3, 1) + y (0, 0) := by
  show y _ + y _ = _
  congr 1

lemma T10 (y : G → ℤ) : T y (1, 0) = y (0, 0) + y (1, 1) := by
  show y _ + y _ = _
  congr 1

lemma T11 (y : G → ℤ) : T y (1, 1) = y (0, 1) + y (1, 0) := by
  show y _ + y _ = _
  congr 1

lemma T20 (y : G → ℤ) : T y (2, 0) = y (1, 0) + y (2, 1) := by
  show y _ + y _ = _
  congr 1

lemma T21 (y : G → ℤ) : T y (2, 1) = y (1, 1) + y (2, 0) := by
  show y _ + y _ = _
  congr 1

lemma T30 (y : G → ℤ) : T y (3, 0) = y (2, 0) + y (3, 1) := by
  show y _ + y _ = _
  congr 1

lemma T31 (y : G → ℤ) : T y (3, 1) = y (2, 1) + y (3, 0) := by
  show y _ + y _ = _
  congr 1

lemma pts (g : G) : g = (0, 0) ∨ g = (0, 1) ∨ g = (1, 0) ∨ g = (1, 1) ∨ g = (2, 0) ∨
    g = (2, 1) ∨ g = (3, 0) ∨ g = (3, 1) := by
  revert g; decide

lemma key (y : G → ℤ) :
    T^[8] y = 4 * T^[6] y - 4 * T^[4] y + 16 * T^[2] y := by
  funext g
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply]
  rcases pts g with h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [T00, T01, T10, T11, T20, T21, T30, T31] <;> ring


def cz (m : ℕ) : G → ℤ := fun g => (c m g : ℤ)

lemma cz_succ (m : ℕ) : cz (m + 1) = T (cz m) := by
  funext g
  simp only [cz, T, c_succ]
  push_cast; rfl

lemma cz_add (m j : ℕ) : cz (m + j) = T^[j] (cz m) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, cz_succ, ih, Function.iterate_succ_apply']

lemma a_eq (n : ℕ) : (a n : ℤ) = cz (2 * n) 0 := rfl

lemma rec (k : ℕ) : (a (k + 4) : ℤ) = 4 * a (k + 3) - 4 * a (k + 2) + 16 * a (k + 1) := by
  have h := congrFun (key (cz (2 * k))) 0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, ← cz_add] at h
  rw [a_eq, a_eq, a_eq, a_eq]
  convert h using 3 <;> ring_nf

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 1 := by decide
lemma a2 : a 2 = 2 := by decide
lemma a3 : a 3 = 16 := by decide


open PowerSeries in
lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((4 * X - 1) * (4 * X ^ 2 + 1)) =
      4 * X ^ 3 - 2 * X ^ 2 + 3 * X - 1 := by
  set A := PowerSeries.mk (fun n => (a n : ℤ))
  have e1 : A * ((4 * X - 1) * (4 * X ^ 2 + 1)) =
      C (16 : ℤ) * (A * X ^ 3) - C (4 : ℤ) * (A * X ^ 2) + C (4 : ℤ) * (A * X ^ 1) - A := by
    simp only [map_ofNat]; ring
  have e2 : (4 * X ^ 3 - 2 * X ^ 2 + 3 * X - 1 : PowerSeries ℤ) =
      C (4 : ℤ) * X ^ 3 - C (2 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 1 - C (1 : ℤ) * X ^ 0 := by
    simp only [map_ofNat, map_one]; ring
  rw [e1, e2]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', A, coeff_mk]
  rcases k with _ | _ | _ | _ | k
  · simp [a0]
  · simp [a0, a1]
  · simp [a0, a1, a2]
  · simp [a0, a1, a2, a3]
  · have := rec k
    have h1 : k + 1 + 1 + 1 + 1 = k + 4 := by ring
    rw [h1]
    simp only [coeff_C, if_pos (show 3 ≤ k + 4 by omega),
      if_pos (show 2 ≤ k + 4 by omega), if_pos (show 1 ≤ k + 4 by omega), if_pos (show 0 ≤ k + 4 by omega),
      show k + 4 - 3 = k + 1 by omega, show k + 4 - 2 = k + 2 by omega,
      show k + 4 - 1 = k + 3 by omega, show k + 4 - 0 = k + 4 by omega, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, if_false, OfNat.ofNat_ne_zero]
    rw [this]; ring_nf
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring

end OMA.S_oeis_a377714.Pf

open OMA.S_oeis_a377714.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a377714.main := by
  refine ⟨fun n hn => ?_, gf⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [rec k]
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega]
