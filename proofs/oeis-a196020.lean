import OMAStatements.S_oeis_a196020

namespace OMA.P196020
open OMA.S_oeis_a196020

lemma sum_consec (a k : ℕ) : ∑ i ∈ Finset.range k, (a + i) = k * a + k * (k - 1) / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id]

lemma cnt (m k : ℕ) (hk : 1 ≤ k) :
    consecParts m k = if k * (k - 1) / 2 < m ∧ k ∣ m - k * (k - 1) / 2 then 1 else 0 := by
  unfold consecParts
  set c := k * (k - 1) / 2
  simp only [sum_consec]
  split_ifs with h
  · obtain ⟨hlt, q, hq⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨q, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨-, ha⟩
      have : k * a = k * q := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · intro ha
      rw [ha]
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0] at hq; omega
        · exact h0
      have : q ≤ k * q := Nat.le_mul_of_pos_left q (by omega)
      refine ⟨⟨hq1, by omega⟩, by omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hsum
    rw [Finset.mem_Icc] at ha
    apply h
    have : k ≤ k * a := Nat.le_mul_of_pos_right k (by omega)
    refine ⟨by omega, ⟨a, by omega⟩⟩

lemma P_eq (k : ℕ) (hk : 1 ≤ k) : ∀ n, P n k = (n - k * (k - 1) / 2) / k := by
  intro n
  induction n with
  | zero => simp [P]
  | succ n ih =>
    unfold P at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), ih, cnt _ _ hk]
    set c := k * (k - 1) / 2
    by_cases hc : c < n + 1
    · rw [show n + 1 - c = (n - c) + 1 by omega, Nat.succ_div]
      by_cases hd : k ∣ n - c + 1
      · rw [if_pos ⟨hc, hd⟩, if_pos hd]
      · rw [if_neg (fun h => hd h.2), if_neg hd]
    · rw [if_neg (fun h => hc h.1), show n + 1 - c = 0 by omega, show n - c = 0 by omega]
      simp

lemma tri (k : ℕ) (hk : 1 ≤ k) : k * (k + 1) / 2 = k * (k - 1) / 2 + k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega,
    show (j + 1) * (j + 1 + 1) = (j + 1) * j + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num), mul_comm (j + 1) j]

end OMA.P196020

open OMA.P196020 OMA.S_oeis_a196020 in
theorem OMA.solution : type_of% @OMA.S_oeis_a196020.main := by
  intro n k hn hk hkn
  rw [P_eq k hk n, P_eq k hk (n - 1)]
  have ht := tri k hk
  set c := k * (k - 1) / 2
  unfold T
  rw [ht]
  obtain ⟨x, hx⟩ : ∃ x, n - c = x + 1 := ⟨n - c - 1, by omega⟩
  rw [show n - 1 - c = x by omega, hx, Nat.succ_div]
  by_cases hd : k ∣ x + 1
  · obtain ⟨q, hq⟩ := hd
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hq; omega
      · exact h0
    have e : n - (c + k) = k * (q - 1) := by
      rw [Nat.mul_sub, mul_one]; omega
    have hdk : k ∣ x + 1 := ⟨q, hq⟩
    have hxq : x / k = q - 1 := by
      have := (Nat.succ_div : (x + 1) / k = _)
      rw [if_pos hdk, hq, Nat.mul_div_cancel_left _ (by omega)] at this
      omega
    rw [if_pos ⟨by omega, ⟨q - 1, e⟩⟩, if_pos hdk, e, Nat.mul_div_cancel_left _ (by omega), hxq]
    push_cast [hq1]
    ring
  · have hnd : ¬ (c + k ≤ n ∧ k ∣ n - (c + k)) := by
      rintro ⟨-, h⟩
      apply hd
      have : x + 1 = (n - (c + k)) + k := by omega
      rw [this]
      exact dvd_add h dvd_rfl
    rw [if_neg hnd, if_neg hd]
    simp
