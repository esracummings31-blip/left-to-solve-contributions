import OMAStatements.S_oeis_a340426

namespace OMA.P340426
open OMA.S_oeis_a340426

/-- A000041 -/
def P (j : ℕ) : ℕ := Fintype.card (Nat.Partition j)

lemma count_le (n d : ℕ) (hd : 1 ≤ d) (p : Nat.Partition n) : p.parts.count d ≤ n := by
  have hle : Multiset.replicate (p.parts.count d) d ≤ p.parts :=
    Multiset.le_count_iff_replicate_le.1 le_rfl
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hle
  have hs := p.parts_sum
  rw [hu, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  have : p.parts.count d ≤ p.parts.count d * d := Nat.le_mul_of_pos_right _ hd
  omega

/-- partitions of n with at least j copies of d correspond to partitions of n - j*d -/
lemma card_atleast (n d j : ℕ) (hd : 1 ≤ d) (hj : j * d ≤ n) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => j ≤ p.parts.count d)).card =
      P (n - j * d) := by
  unfold P
  rw [← Finset.card_univ]
  refine Finset.card_bij' (fun p hp => ⟨p.parts - Multiset.replicate j d, ?_, ?_⟩)
    (fun q _ => ⟨q.parts + Multiset.replicate j d, ?_, ?_⟩) ?_ ?_ ?_ ?_
  · intro i hi
    exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
  · have hle : Multiset.replicate j d ≤ p.parts := by
      rw [Finset.mem_filter] at hp
      exact Multiset.le_count_iff_replicate_le.1 hp.2
    have e := tsub_add_cancel_of_le hle
    have hs := p.parts_sum
    rw [← e, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
    omega
  · intro i hi
    rcases Multiset.mem_add.1 hi with h | h
    · exact q.parts_pos h
    · rw [Multiset.eq_of_mem_replicate h]; omega
  · rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul]; omega
  · intro p hp; simp
  · intro q _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp
  · intro p hp
    have hle : Multiset.replicate j d ≤ p.parts := by
      rw [Finset.mem_filter] at hp
      exact Multiset.le_count_iff_replicate_le.1 hp.2
    apply Nat.Partition.ext
    exact tsub_add_cancel_of_le hle
  · intro q _
    apply Nat.Partition.ext
    simp

lemma card_atleast_zero (n d j : ℕ) (hd : 1 ≤ d) (hj : n < j * d) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => j ≤ p.parts.count d)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  have hle : Multiset.replicate j d ≤ p.parts := Multiset.le_count_iff_replicate_le.1 h
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hle
  have hs := p.parts_sum
  rw [hu, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  omega

lemma parts_side (n d : ℕ) (hd : 1 ≤ d) :
    ∑ p : Nat.Partition n, p.parts.count d =
      ∑ j ∈ Finset.Icc 1 n, (if j * d ≤ n then P (n - j * d) else 0) := by
  have h1 : ∀ p : Nat.Partition n, p.parts.count d =
      ∑ j ∈ Finset.Icc 1 n, (if j ≤ p.parts.count d then 1 else 0) := by
    intro p
    rw [Finset.sum_boole]
    have : (Finset.Icc 1 n).filter (fun j => j ≤ p.parts.count d) = Finset.Icc 1 (p.parts.count d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := count_le n d hd p
      omega
    rw [this, Nat.card_Icc]; simp
  rw [Finset.sum_congr rfl (fun p _ => h1 p), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_boole]
  split_ifs with hj
  · simpa using card_atleast n d j hd hj
  · simpa using card_atleast_zero n d j hd (by omega)

lemma div_side (n d : ℕ) (hd : 1 ≤ d) :
    ∑ i ∈ Finset.range n, P (n - (i + 1)) * (if d ∣ i + 1 then 1 else 0) =
      ∑ j ∈ Finset.Icc 1 n, (if j * d ≤ n then P (n - j * d) else 0) := by
  symm
  apply Finset.sum_bij_ne_zero (fun j _ _ => j * d - 1)
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    split_ifs at hne with h
    · have : 1 ≤ j * d := Nat.mul_pos (by omega) (by omega)
      omega
    · exact absurd rfl hne
  · intro j1 hj1 hne1 j2 hj2 hne2 heq
    rw [Finset.mem_Icc] at hj1 hj2
    have a1 : 1 ≤ j1 * d := Nat.mul_pos (by omega) (by omega)
    have a2 : 1 ≤ j2 * d := Nat.mul_pos (by omega) (by omega)
    have : j1 * d = j2 * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  · intro i hi hne
    rw [Finset.mem_range] at hi
    split_ifs at hne with h
    · obtain ⟨q, hq⟩ := h
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0] at hq; omega
        · exact h0
      have hqd : q ≤ d * q := Nat.le_mul_of_pos_left q (by omega)
      refine ⟨q, Finset.mem_Icc.2 ⟨hq1, by omega⟩, ?_, ?_⟩
      · rw [if_pos (by rw [mul_comm]; omega)]
        rw [show n - q * d = n - (i + 1) by rw [mul_comm]; omega]
        simpa using hne
      · rw [mul_comm]; omega
    · simp at hne
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    split_ifs at hne ⊢ with h h2
    · have a1 : 1 ≤ j * d := Nat.mul_pos (by omega) (by omega)
      rw [show j * d - 1 + 1 = j * d by omega, mul_one]
    · exfalso; apply h2; rw [show j * d - 1 + 1 = j * d by
        have a1 : 1 ≤ j * d := Nat.mul_pos (by omega) (by omega); omega]
      exact Dvd.intro_left j rfl
    · exact absurd rfl hne
    · exact absurd rfl hne


lemma p_zero : P 0 = 1 := by
  unfold P; decide

lemma a2865_zero : A002865 0 = 1 := by
  unfold A002865
  rw [Finset.filter_true_of_mem, Finset.card_univ]
  · exact p_zero
  · intro p _ h
    have := Multiset.le_sum_of_mem h
    rw [p.parts_sum] at this; omega

lemma a2865_succ (j : ℕ) : A002865 (j + 1) + P j = P (j + 1) := by
  have h := card_atleast (j + 1) 1 1 le_rfl (by omega)
  simp only [Nat.add_sub_cancel, one_mul] at h
  rw [← h, A002865, add_comm]; unfold P; rw [← Finset.card_univ]
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun p : Nat.Partition (j+1) => 1 ≤ p.parts.count 1)]
  congr 2
  ext p; simp [Multiset.one_le_count_iff_mem]

lemma cum (m : ℕ) : ∑ j ∈ Finset.range (m + 1), A002865 j = P m := by
  induction m with
  | zero => simp [a2865_zero, p_zero]
  | succ m ih => rw [Finset.sum_range_succ, ih, add_comm, a2865_succ]

lemma total (n : ℕ) :
    A066186 n = ∑ i ∈ Finset.range n, P (n - (i + 1)) * A000203 (i + 1) := by
  have h1 : ∀ p : Nat.Partition n, p.parts.sum = ∑ d ∈ Finset.Icc 1 n, p.parts.count d * d := by
    intro p
    rw [Finset.sum_multiset_count_of_subset p.parts (Finset.Icc 1 n)]
    · simp
    · intro a ha
      rw [Multiset.mem_toFinset] at ha
      have := Multiset.le_sum_of_mem ha
      have h1 := p.parts_pos ha
      rw [p.parts_sum] at this
      simp; omega
  unfold A066186
  rw [Finset.sum_congr rfl (fun p _ => h1 p), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun d hd' => by
    rw [← Finset.sum_mul, parts_side n d (Finset.mem_Icc.1 hd').1,
      ← div_side n d (Finset.mem_Icc.1 hd').1])]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  unfold A000203
  rw [Finset.mul_sum]
  simp_rw [mul_assoc, ite_mul, one_mul, zero_mul]
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, _⟩
    have := Nat.le_of_dvd (by omega) h
    have := Nat.pos_of_dvd_of_pos h (by omega)
    exact ⟨⟨by omega, by omega⟩, h⟩

lemma icc_range (g : ℕ → ℕ) (m : ℕ) : ∑ i ∈ Finset.Icc 1 m, g i = ∑ i ∈ Finset.range m, g (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]


lemma step (m : ℕ) : A066186 (m + 1) =
    (∑ i ∈ Finset.range (m + 1), A002865 (m - i) * A000203 (i + 1)) + A066186 m := by
  rw [total, total, Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, Nat.sub_self,
    a2865_zero, p_zero, add_assoc, add_comm (1 * _), ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show m + 1 - (i + 1) = (m - (i + 1)) + 1 by omega, ← a2865_succ,
    show m - (i + 1) + 1 = m - i by omega]
  ring

end OMA.P340426

open OMA.P340426 OMA.S_oeis_a340426 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340426.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold A138879
  rw [step, Nat.add_sub_cancel]
  have : ∑ k ∈ Finset.Icc 1 (m + 1), T (m + 1) k =
      ∑ i ∈ Finset.range (m + 1), A002865 (m - i) * A000203 (i + 1) := by
    unfold T
    rw [icc_range, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show m + 1 - (m + 1 - 1 - i + 1) + 1 = i + 1 by omega,
      show m + 1 - 1 - i + 1 - 1 = m - i by omega, mul_comm]
  rw [this]; push_cast; ring
