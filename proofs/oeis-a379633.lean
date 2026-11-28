import OMAStatements.S_oeis_a379633

namespace OMA.P379633
open OMA.S_oeis_a379633

lemma T_succ (r : ℕ) : T (r + 1) = T r + (r + 1) := by
  unfold T
  rw [show (r + 1) * (r + 1 + 1) = r * (r + 1) + (r + 1) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]

lemma T_add (k j : ℕ) : T (k + j) = T k + ∑ i ∈ Finset.range j, (k + 1 + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, T_succ, ih, Finset.sum_range_succ]; ring

lemma S_ge (j a : ℕ) (hj : 1 ≤ j) (ha : 1 ≤ a) : j ≤ ∑ i ∈ Finset.range j, (a + i) := by
  calc j = ∑ _i ∈ Finset.range j, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range j, (a + i) := Finset.sum_le_sum (fun i _ => by omega)

lemma S_ge_a (j a : ℕ) (hj : 1 ≤ j) : a ≤ ∑ i ∈ Finset.range j, (a + i) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Finset.sum_range_succ']; omega

lemma S_inj (j a b : ℕ) (hj : 1 ≤ j) (h : ∑ i ∈ Finset.range j, (a + i) = ∑ i ∈ Finset.range j, (b + i)) :
    a = b := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, smul_eq_mul, smul_eq_mul] at h
  have : j * a = j * b := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

/-- validity of j -/
def V (n j : ℕ) : Prop := 1 ≤ j ∧ ∃ a, 1 ≤ a ∧ ∑ i ∈ Finset.range j, (a + i) = n

instance (n j : ℕ) : Decidable (V n j) := by
  unfold V
  exact decidable_of_iff (1 ≤ j ∧ ∃ a < n + 1, 1 ≤ a ∧ ∑ i ∈ Finset.range j, (a + i) = n) (by
    constructor
    · rintro ⟨h1, a, -, ha⟩; exact ⟨h1, a, ha⟩
    · rintro ⟨h1, a, ha1, ha⟩
      refine ⟨h1, a, ?_, ha1, ha⟩
      have := S_ge_a j a h1; omega)

def g (n j : ℕ) : List ℕ := (List.range (n + 1)).filterMap (fun a =>
    if 1 ≤ j ∧ 1 ≤ a ∧ ∑ i ∈ Finset.range j, (a + i) = n then some (a + j - 1) else none)

lemma g_nil (n j : ℕ) (h : ¬ V n j) : g n j = [] := by
  unfold g
  rw [List.filterMap_eq_nil_iff]
  intro a _
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  exact h ⟨h1, a, h2, h3⟩

lemma g_last (n j a : ℕ) (hj : 1 ≤ j) (ha : 1 ≤ a) (hs : ∑ i ∈ Finset.range j, (a + i) = n) :
    (g n j).getLast? = some (a + j - 1) := by
  have hmem : ∀ x ∈ g n j, x = a + j - 1 := by
    intro x hx
    unfold g at hx
    rw [List.mem_filterMap] at hx
    obtain ⟨b, -, hb⟩ := hx
    split_ifs at hb with hc
    · obtain ⟨-, -, hc3⟩ := hc
      have := S_inj j b a hj (hc3.trans hs.symm)
      subst this
      exact (Option.some.inj hb).symm
  have hne : g n j ≠ [] := by
    intro hnil
    have : a + j - 1 ∈ g n j := by
      unfold g
      rw [List.mem_filterMap]
      refine ⟨a, ?_, ?_⟩
      · rw [List.mem_range]; have := S_ge_a j a hj; omega
      · rw [if_pos ⟨hj, ha, hs⟩]
    rw [hnil] at this
    simp at this
  rw [List.getLast?_eq_getLast hne]
  congr 1
  exact hmem _ (List.getLast_mem hne)

lemma row_eq (n : ℕ) : row n = (List.range (n + 1)).flatMap (g n) := rfl

lemma flat_last (n J v : ℕ) (hJ : (g n J).getLast? = some v) (hgt : ∀ j, J < j → g n j = []) :
    ∀ m, J + 1 ≤ m → ((List.range m).flatMap (g n)).getLast? = some v := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [List.range_succ, List.flatMap_append, List.getLast?_append]
    simp [hJ]
  | succ m hm ih =>
    rw [List.range_succ, List.flatMap_append, List.getLast?_append]
    simp [hgt m (by omega), ih]

end OMA.P379633

open OMA.P379633 OMA.S_oeis_a379633 in
theorem OMA.solution : type_of% @OMA.S_oeis_a379633.main := by
  intro n hn
  have hV1 : V n 1 := ⟨le_rfl, n, hn, by simp⟩
  set J := Nat.findGreatest (V n) n with hJdef
  have hJ1 : 1 ≤ J := Nat.le_findGreatest hn hV1
  have hVJ : V n J := Nat.findGreatest_spec (P := V n) hn hV1
  obtain ⟨-, a, ha1, hsa⟩ := hVJ
  have hgt : ∀ j, J < j → g n j = [] := by
    intro j hj
    apply g_nil
    intro hv
    have hjn : j ≤ n := by
      obtain ⟨hj1, b, hb1, hb⟩ := hv
      have := S_ge j b hj1 hb1; omega
    have := Nat.le_findGreatest hjn hv
    omega
  have hJn : J ≤ n := Nat.findGreatest_le n
  rw [row_eq, flat_last n J (a + J - 1) (g_last n J a hJ1 ha1 hsa) hgt (n + 1) (by omega)]
  congr 1
  -- a + J - 1 = A212652 n
  have hTv : n = T (a + J - 1) - T (a - 1) := by
    have := T_add (a - 1) J
    rw [show a - 1 + J = a + J - 1 by omega] at this
    rw [this, ← hsa]
    have e : ∑ i ∈ Finset.range J, (a - 1 + 1 + i) = ∑ i ∈ Finset.range J, (a + i) :=
      Finset.sum_congr rfl (fun i _ => by omega)
    omega
  unfold A212652
  have hmem : a + J - 1 ∈ {M : ℕ | 1 ≤ M ∧ ∃ k, k ≤ M ∧ n = T M - T k} :=
    ⟨by omega, a - 1, by omega, hTv⟩
  apply le_antisymm
  · apply le_csInf ⟨_, hmem⟩
    rintro M ⟨hM1, k, hkM, hM⟩
    by_contra hlt
    push Not at hlt
    set j' := M - k with hj'
    have hTM := T_add k j'
    rw [show k + j' = M by omega] at hTM
    have hn' : n = ∑ i ∈ Finset.range j', (k + 1 + i) := by omega
    have hj'1 : 1 ≤ j' := by
      by_contra h0
      have : j' = 0 := by omega
      rw [this] at hn'; simp at hn'; omega
    have hVj' : V n j' := ⟨hj'1, k + 1, by omega, hn'.symm⟩
    have hj'n : j' ≤ n := by have := S_ge j' (k + 1) hj'1 (by omega); omega
    have hj'J : j' ≤ J := Nat.le_findGreatest hj'n hVj'
    rcases Nat.lt_or_ge j' J with hlt' | hge
    · -- top-parts argument
      have h1 : ∑ i ∈ Finset.range j', (k + 1 + i) <
          ∑ i ∈ Finset.range j', (a + (J - j') + i) := by
        apply Finset.sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩
        intro i _; omega
      have h2 : ∑ i ∈ Finset.range J, (a + i) =
          ∑ i ∈ Finset.range (J - j'), (a + i) + ∑ i ∈ Finset.range j', (a + (J - j') + i) := by
        have := Finset.sum_range_add (fun i => a + i) (J - j') j'
        rw [show J - j' + j' = J by omega] at this
        rw [this]
        congr 1
        apply Finset.sum_congr rfl
        intro i _; ring
      omega
    · have hjJ : j' = J := le_antisymm hj'J hge
      have e1 : ∑ i ∈ Finset.range J, (k + 1 + i) = n := by rw [← hjJ]; exact hn'.symm
      have := S_inj J (k + 1) a hJ1 (e1.trans hsa.symm)
      omega
  · exact Nat.sInf_le hmem
