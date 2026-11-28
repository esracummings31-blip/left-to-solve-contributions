import OMAStatements.S_oeis_a340061

namespace OMA.P340061
open OMA.S_oeis_a340061

lemma list_sum_range (m : ℕ) (f : ℕ → ℕ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma fm (m : ℕ) (g : ℕ → List ℕ) (h : ℕ → ℕ) :
    (((List.range m).flatMap g).map h).sum = ∑ i ∈ Finset.range m, ((g i).map h).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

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
      A000041 (n - j * d) := by
  unfold A000041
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
      ∑ j ∈ Finset.Icc 1 n, (if j * d ≤ n then A000041 (n - j * d) else 0) := by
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
    ∑ i ∈ Finset.range n, A000041 (n - (i + 1)) * (if d ∣ i + 1 then 1 else 0) =
      ∑ j ∈ Finset.Icc 1 n, (if j * d ≤ n then A000041 (n - j * d) else 0) := by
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

end OMA.P340061

open OMA.P340061 OMA.S_oeis_a340061 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340061.main := by
  intro n hn
  ext d
  rw [Multiset.count_bind, Multiset.count_bind]
  have hR : ((Finset.univ : Finset (Nat.Partition n)).val.map (fun p => Multiset.count d p.parts)).sum =
      ∑ p : Nat.Partition n, p.parts.count d := rfl
  rw [hR]
  have hL : ((row n : Multiset ℕ).map (fun t => Multiset.count d (Nat.divisors t).val)).sum =
      ∑ i ∈ Finset.range n, A000041 (n - (i + 1)) * (if d ∣ i + 1 then 1 else 0) := by
    rw [Multiset.map_coe, Multiset.sum_coe, row, fm]
    apply Finset.sum_congr rfl
    intro i _
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul,
      Multiset.count_eq_of_nodup (Nat.divisors (i + 1)).nodup]
    congr 1
    simp [Nat.mem_divisors]
  rw [hL]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : ∀ p : Nat.Partition n, p.parts.count 0 = 0 := by
      intro p
      rw [Multiset.count_eq_zero]
      intro h
      exact absurd (p.parts_pos h) (lt_irrefl 0)
    simp [this]
  · rw [div_side n d hd, parts_side n d hd]
