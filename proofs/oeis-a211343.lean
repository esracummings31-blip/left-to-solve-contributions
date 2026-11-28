import OMAStatements.S_oeis_a211343

namespace OMA.P211343
open OMA.S_oeis_a211343

lemma sum_consec (a k : ℕ) : ∑ i ∈ Finset.range k, (a + i) = k * a + k * (k - 1) / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id]

lemma tri (k : ℕ) (hk : 1 ≤ k) : k * (k + 1) / 2 = k * (k - 1) / 2 + k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega,
    show (j + 1) * (j + 1 + 1) = (j + 1) * j + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num), mul_comm (j + 1) j]

/-- if T n k > 0 then k * T n k + c = n. -/
lemma T_pos (n k : ℕ) (hk : 1 ≤ k) (h : 0 < T n k) : k * T n k + k * (k - 1) / 2 = n := by
  have ht := tri k hk
  unfold T at h ⊢
  rw [ht] at h ⊢
  split_ifs at h ⊢ with hc
  · obtain ⟨hle, q, hq⟩ := hc
    set c := k * (k - 1) / 2 with hc
    rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [mul_add, mul_one]; omega
  · omega

/-- if k*a + c = n with a ≥ 1 then T n k = a. -/
lemma T_of (n k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) (h : k * a + k * (k - 1) / 2 = n) : T n k = a := by
  have ht := tri k hk
  unfold T
  rw [ht]
  set c := k * (k - 1) / 2 with hc
  have e : n - (k * (k - 1) / 2 + k) = k * (a - 1) := by
    rw [Nat.mul_sub_one k a]
    have : k ≤ k * a := Nat.le_mul_of_pos_right k (by omega)
    omega
  have hle : k * (k - 1) / 2 + k ≤ n := by
    have : k ≤ k * a := Nat.le_mul_of_pos_right k (by omega)
    omega
  rw [if_pos ⟨hle, ⟨a - 1, e⟩⟩, e, Nat.mul_div_cancel_left _ (by omega)]
  omega

end OMA.P211343

open OMA.P211343 OMA.S_oeis_a211343 in
theorem OMA.solution : type_of% @OMA.S_oeis_a211343.main := by
  refine ⟨?_, ?_⟩
  · intro n k _ hk _ hpos
    rw [sum_consec]
    exact T_pos n k hk hpos
  · intro n hn
    set P := fun k => ∃ a < n + 1, 1 ≤ a ∧ ∑ i ∈ Finset.range k, (a + i) = n with hP
    have hP1 : P 1 := ⟨n, by omega, hn, by simp⟩
    have hK1 : 1 ≤ A109814 n := Nat.le_findGreatest hn hP1
    have hKspec : P (A109814 n) := Nat.findGreatest_spec (P := P) hn hP1
    obtain ⟨a, -, ha1, hsum⟩ := hKspec
    rw [sum_consec] at hsum
    generalize hKdef : A109814 n = K at *
    have hTK := T_of n K a hK1 ha1 hsum
    refine ⟨hK1, ?_, by omega, ?_⟩
    · rw [tri K hK1]
      have : K ≤ K * a := Nat.le_mul_of_pos_right K (by omega)
      omega
    · intro k hk hkn
      by_contra hne
      have hpos : 0 < T n k := Nat.pos_of_ne_zero hne
      have hk1 : 1 ≤ k := by omega
      have e := T_pos n k hk1 hpos
      have hkle : k ≤ n := by
        have := tri k hk1
        have : k ≤ k * (k + 1) / 2 := by omega
        omega
      have hPk : P k := by
        refine ⟨T n k, ?_, hpos, by rw [sum_consec]; exact e⟩
        have : T n k ≤ k * T n k := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h2 : k ≤ A109814 n := Nat.le_findGreatest hkle hPk
      rw [hKdef] at h2
      omega
