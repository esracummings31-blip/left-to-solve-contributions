import OMAStatements.S_oeis_a123329

namespace OMA.P123329
open OMA.S_oeis_a123329

/-- g m = c(m+1) = Σ_{j=1..m} (j - 1 - m mod j). -/
def g (m : ℕ) : ℤ := ∑ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - 1 - ((m % j : ℕ) : ℤ))

lemma c_eq (m : ℕ) : ∑ j ∈ Finset.Ico 1 (m + 1), ((M (m + 1) j : ℤ) - M j (m + 1)) = g m := by
  unfold g
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  unfold M
  have h1 : (j - 1) % (m + 1) = j - 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, show m + 1 - 1 = m by omega]
  push_cast [show 1 ≤ j by omega]
  ring

lemma mod_step (m j : ℕ) (hj : 1 ≤ j) :
    ((m % j : ℕ) : ℤ) - (((m + 1) % j : ℕ) : ℤ) = if j ∣ m + 1 then (j : ℤ) - 1 else -1 := by
  have hr := Nat.mod_lt m (show 0 < j by omega)
  have hd := Nat.div_add_mod m j
  by_cases h : m % j + 1 = j
  · have hdiv : j ∣ m + 1 := ⟨m / j + 1, by rw [mul_add, mul_one]; omega⟩
    rw [if_pos hdiv, Nat.mod_eq_zero_of_dvd hdiv]
    push_cast; omega
  · have hm : (m + 1) % j = m % j + 1 := by
      have e : m + 1 = (m % j + 1) + j * (m / j) := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hndiv : ¬ j ∣ m + 1 := by
      intro hdv; have := Nat.mod_eq_zero_of_dvd hdv; omega
    rw [if_neg hndiv, hm]; push_cast; ring

lemma g_succ (m : ℕ) : g (m + 1) = g m + (A001065 (m + 1) : ℤ) := by
  unfold g
  rw [Finset.sum_Ico_succ_top (show 1 ≤ m + 1 by omega), Nat.mod_self]
  have key : ∑ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - 1 - (((m + 1) % j : ℕ) : ℤ)) =
      ∑ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - 1 - ((m % j : ℕ) : ℤ)) +
      ∑ j ∈ Finset.Ico 1 (m + 1), ((if j ∣ m + 1 then (j : ℤ) else 0) - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    have := mod_step m j hj.1
    split_ifs at this ⊢ <;> linarith
  have hA : (A001065 (m + 1) : ℤ) = ∑ j ∈ Finset.filter (fun j => j ∣ m + 1) (Finset.Ico 1 (m + 1)), (j : ℤ) := by
    unfold A001065 Nat.properDivisors
    push_cast; rfl
  have hite : ∑ j ∈ Finset.Ico 1 (m + 1), ((if j ∣ m + 1 then (j : ℤ) else 0) - 1) =
      (A001065 (m + 1) : ℤ) - m := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Nat.card_Ico, hA]
    simp
  rw [key, hite]
  push_cast; ring

lemma g_eq (m : ℕ) : g m = (A153485 m : ℤ) := by
  induction m with
  | zero => simp [g, A153485]
  | succ m ih =>
    rw [g_succ, ih]
    unfold A153485
    rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega)]
    push_cast; ring

lemma a_eq (n : ℕ) : a n = ∑ k ∈ Finset.Icc 1 (n + 1), (A153485 k : ℤ) := by
  induction n with
  | zero =>
    have h1 : (A153485 1 : ℤ) = 0 := by
      unfold A153485 A001065; simp
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, h1]
    unfold a M
    simp
  | succ n ih =>
    have : a (n + 1) = a n + ∑ j ∈ Finset.Ico 1 (n + 3), ((M (n + 3) j : ℤ) - M j (n + 3)) := by
      unfold a
      rw [Finset.sum_Icc_succ_top (show 2 ≤ n + 1 + 2 by omega)]
    rw [this, ih, c_eq (n + 2), g_eq, Finset.sum_Icc_succ_top (show 1 ≤ n + 1 + 1 by omega)]

lemma conv (F : ℕ → ℤ) : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, F k * ((n + 1 - k : ℕ) : ℤ) =
    ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, F k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.Icc 1 (n + 1), F k * ((n + 1 + 1 - k : ℕ) : ℤ) =
        ∑ k ∈ Finset.Icc 1 (n + 1), F k * ((n + 1 - k : ℕ) : ℤ) + ∑ k ∈ Finset.Icc 1 (n + 1), F k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [show n + 1 + 1 - k = (n + 1 - k) + 1 by omega]
      push_cast; ring
    rw [h1, Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega) (fun k => F k * ((n + 1 - k : ℕ) : ℤ)),
      Nat.sub_self, ih, Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega) (fun m => ∑ k ∈ Finset.Icc 1 m, F k)]
    simp

lemma tri (m : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), mul_add, ih]; ring

lemma tetra (n : ℕ) : 6 * ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, k = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega), mul_add, ih]
    have := tri (n + 1)
    nlinarith

lemma A000292_eq (n : ℕ) : (A000292 n : ℤ) = ∑ k ∈ Finset.Icc 1 n, (k : ℤ) * ((n + 1 - k : ℕ) : ℤ) := by
  rw [conv (fun k => (k : ℤ)) n]
  unfold A000292
  rw [← tetra n, Nat.mul_div_cancel_left _ (by norm_num)]
  push_cast; rfl

lemma A175254_eq (n : ℕ) : (A175254 n : ℤ) =
    ∑ k ∈ Finset.Icc 1 n, ((A001065 k : ℤ) + k) * ((n + 1 - k : ℕ) : ℤ) := by
  unfold A175254
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    show n + 1 - k = n - k + 1 by omega]
  unfold A001065
  push_cast [show k ≤ n from hk.2]
  ring

end OMA.P123329

open OMA.P123329 OMA.S_oeis_a123329 in
theorem OMA.solution : type_of% @OMA.S_oeis_a123329.main := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [show n + 1 - 1 = n by omega]
  have h2 := a_eq n
  have hc := conv (fun k => (A001065 k : ℤ)) (n + 1)
  have hA : ∀ m, (A153485 m : ℤ) = ∑ k ∈ Finset.Icc 1 m, (A001065 k : ℤ) := by
    intro m; unfold A153485; push_cast; rfl
  simp only [hA] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, ← hc]; unfold A000027; rfl
  · rw [h2]; simp only [hA]
  · rw [h2, ← hc, A175254_eq, A000292_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
