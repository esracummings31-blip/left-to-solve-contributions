import OMAStatements.S_oeis_a178534

namespace OMA.P178534
open Finset OMA.S_oeis_a178534

def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)

lemma F_add_two (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
  unfold F; rw [Nat.fib_add_two]; push_cast; ring

def C (m k : ℕ) : ℤ := (if k ∣ m then 1 else 0) + ∑ j ∈ range (m / k), F (m - (j + 1) * k)

lemma C_zero_left (k : ℕ) : C 0 k = 1 := by simp [C]

lemma C_zero_of_lt (m k : ℕ) (h1 : 1 ≤ m) (h2 : m < k) : C m k = 0 := by
  unfold C
  rw [Nat.div_eq_of_lt h2, range_zero, sum_empty, if_neg]
  · simp
  · intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

lemma C_rec (r k : ℕ) (hk : 1 ≤ k) : C (r + k) k = C r k + F r := by
  unfold C
  rw [Nat.add_div_right r (by omega : 0 < k), sum_range_succ']
  simp only [Nat.dvd_add_self_right]
  have : ∀ j ∈ range (r / k), F (r + k - (j + 1 + 1) * k) = F (r - (j + 1) * k) := by
    intro j _
    congr 1
    rw [show (j + 1 + 1) * k = (j + 1) * k + k by ring, Nat.add_sub_add_right]
  rw [sum_congr rfl this]
  simp only [zero_add, one_mul, Nat.add_sub_cancel]
  ring

lemma C_one (n : ℕ) : C n 1 = F (n + 1) := by
  induction n with
  | zero => rw [C_zero_left]; simp [F]
  | succ r ih => rw [C_rec r 1 le_rfl, ih, show r + 1 + 1 = r + 2 by ring, F_add_two]; ring

/-- window sums -/
lemma W (k' : ℕ) : ∀ n, k' + 1 ≤ n → ∑ i ∈ range (k' + 1), C (n - i) (k' + 1) = F (n - (k' + 1) + 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sum_range_succ']
    have : ∀ i ∈ range k', C (k' + 1 - (i + 1)) (k' + 1) = 0 := by
      intro i hi
      rw [mem_range] at hi
      exact C_zero_of_lt _ _ (by omega) (by omega)
    have hkk : C (k' + 1) (k' + 1) = 1 := by
      have := C_rec 0 (k' + 1) (by omega)
      rw [zero_add] at this
      rw [this, C_zero_left]; simp [F]
    rw [sum_congr rfl this, sum_const_zero, Nat.sub_zero, Nat.sub_self, hkk]
    simp [F]
  | succ n hn ih =>
    rw [sum_range_succ'] 
    rw [sum_range_succ] at ih
    have e : ∀ i ∈ range k', C (n + 1 - (i + 1)) (k' + 1) = C (n - i) (k' + 1) := by
      intro i _; congr 1; omega
    rw [sum_congr rfl e]
    have h1 : C (n + 1 - 0) (k' + 1) = C (n - k') (k' + 1) + F (n - k') := by
      rw [Nat.sub_zero, show n + 1 = (n - k') + (k' + 1) by omega, C_rec _ _ (by omega)]
    rw [h1]
    have h2 : n + 1 - (k' + 1) + 2 = (n - k') + 2 := by omega
    have h3 : n - (k' + 1) + 2 = (n - k') + 1 := by omega
    rw [h2, F_add_two]
    rw [h3] at ih
    linarith

lemma T_eq_C : ∀ n, 1 ≤ n → ∀ k, 1 ≤ k → T n k = C n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn k hk
    rw [T]
    by_cases hk1 : k = 1
    · subst hk1; rw [if_pos rfl, C_one]; rfl
    rw [if_neg hk1]
    by_cases hlt : n < k
    · rw [dif_pos (Or.inr hlt), C_zero_of_lt n k hn hlt]
    rw [dif_neg (by omega)]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hs : ∀ i : Fin (k' + 2 - 1), T (n - (i.1 + 1)) (k' + 2 - 1) - T (n - (i.1 + 1)) (k' + 2) =
        C (n - (i.1 + 1)) (k' + 1) - C (n - (i.1 + 1)) (k' + 2) := by
      intro i
      have hi := i.2
      rw [ih _ (by omega) (by omega) _ (by omega), ih _ (by omega) (by omega) _ (by omega)]
      rfl
    rw [Fintype.sum_congr _ _ hs, show k' + 2 - 1 = k' + 1 by omega,
      Fin.sum_univ_eq_sum_range (fun i => C (n - (i + 1)) (k' + 1) - C (n - (i + 1)) (k' + 2)),
      sum_sub_distrib]
    have hA : ∑ i ∈ range (k' + 1), C (n - (i + 1)) (k' + 1) = F (n - 1 - (k' + 1) + 2) := by
      rw [← W k' (n - 1) (by omega)]
      apply sum_congr rfl; intro i _; congr 1; omega
    have hB := W (k' + 1) n (by omega)
    rw [sum_range_succ', Nat.sub_zero] at hB
    rw [hA]
    have e2 : n - 1 - (k' + 1) + 2 = n - (k' + 1 + 1) + 2 := by omega
    rw [e2]
    linarith


open PowerSeries

def d (k n : ℕ) : ℤ := if k ≤ n then F (n - k) + (if n = k then 1 else 0) else 0

lemma column_eq (k : ℕ) (hk : 1 ≤ k) : column k = PowerSeries.mk fun n => if k ≤ n then C n k else 0 := by
  ext n
  simp only [column, coeff_mk]
  split_ifs with h
  · exact T_eq_C n (by omega) k hk
  · rfl

lemma step1 (k : ℕ) (hk : 1 ≤ k) : column k * (1 - X ^ k) = PowerSeries.mk (d k) := by
  rw [column_eq k hk]
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, coeff_mk]
  unfold d
  by_cases h : k ≤ n
  · rw [if_pos h, if_pos h, if_pos h]
    obtain ⟨r, rfl⟩ : ∃ r, n = r + k := ⟨n - k, by omega⟩
    rw [C_rec r k hk, Nat.add_sub_cancel]
    by_cases h2 : k ≤ r
    · rw [if_pos h2, if_neg (by omega)]; ring
    · rw [if_neg h2]
      by_cases h3 : r = 0
      · subst h3; rw [C_zero_left, if_pos (by omega)]; ring
      · rw [C_zero_of_lt r k (by omega) (by omega), if_neg (by omega)]; ring
  · rw [if_neg h, if_neg h, if_neg h]; ring

lemma step2 (k : ℕ) (hk : 1 ≤ k) : PowerSeries.mk (d k) * (1 - X - X ^ 2) = X ^ k * (1 - X ^ 2) := by
  ext n
  rw [show (1 - X - X ^ 2 : PowerSeries ℤ) = 1 - X ^ 1 - X ^ 2 by rw [pow_one]]
  rw [mul_sub, mul_sub, mul_one, map_sub, map_sub, coeff_mul_X_pow', coeff_mul_X_pow',
    coeff_mk, mul_sub, mul_one, map_sub, ← pow_add, coeff_X_pow, coeff_X_pow]
  simp only [coeff_mk]
  by_cases h0 : n < k
  · simp [d, show ¬ k ≤ n by omega, show ¬ k ≤ n - 1 by omega, show ¬ k ≤ n - 2 by omega,
      show n ≠ k by omega, show n ≠ k + 2 by omega]
  by_cases h1 : n = k
  · subst h1
    simp [d, F, show ¬ n ≤ n - 1 by omega, show ¬ n ≤ n - 2 by omega, show n ≠ n + 2 by omega]
  by_cases h2 : n = k + 1
  · subst h2
    simp [d, F, show ¬ k ≤ k + 1 - 2 by omega, show k + 1 ≠ k + 2 by omega]
    omega
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 + k := ⟨n - 2 - k, by omega⟩
  have e1 : r + 2 + k - k = r + 2 := by omega
  have e2 : r + 2 + k - 1 - k = r + 1 := by omega
  have e3 : r + 2 + k - 2 - k = r := by omega
  simp only [d, e1, e2, e3, show k ≤ r + 2 + k by omega, show k ≤ r + 2 + k - 1 by omega,
    show k ≤ r + 2 + k - 2 by omega, show 1 ≤ r + 2 + k by omega, show 2 ≤ r + 2 + k by omega,
    if_true, show r + 2 + k ≠ k by omega, show r + 2 + k - 1 ≠ k by omega, if_false, F_add_two]
  by_cases hr : r = 0
  · subst hr; simp; omega
  · simp [show r + 2 + k ≠ k + 2 by omega, show r + 2 + k - 2 ≠ k by omega]

end OMA.P178534

open OMA.P178534 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a178534.main := by
  intro k hk
  rw [show OMA.S_oeis_a178534.column k * ((1 - X - X ^ 2) * (1 - X ^ k)) =
      (OMA.S_oeis_a178534.column k * (1 - X ^ k)) * (1 - X - X ^ 2) by ring, step1 k hk, step2 k hk]
