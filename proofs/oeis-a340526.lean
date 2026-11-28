import OMAStatements.S_oeis_a340526

namespace OMA.P340526
open OMA.S_oeis_a340526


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


lemma p_zero : A000041 0 = 1 := by
  unfold A000041; decide

lemma total (n : ℕ) :
    A006128 n = ∑ i ∈ Finset.range n, A000041 (n - (i + 1)) * (Nat.divisors (i + 1)).card := by
  have h1 : ∀ p : Nat.Partition n, Multiset.card p.parts = ∑ d ∈ Finset.Icc 1 n, p.parts.count d := by
    intro p
    rw [Multiset.sum_count_eq_card]
    intro a ha
    have := Multiset.le_sum_of_mem ha
    have h1 := p.parts_pos ha
    rw [p.parts_sum] at this
    simp; omega
  unfold A006128
  rw [Finset.sum_congr rfl (fun p _ => h1 p), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun d hd' => by
    rw [parts_side n d (Finset.mem_Icc.1 hd').1, ← div_side n d (Finset.mem_Icc.1 hd').1])]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, Finset.sum_boole]
  congr 1
  push_cast
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  rw [Finset.mem_range] at hi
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


lemma conj1 (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    T n k = ∑ m ∈ Finset.Icc k n, ((block m k).map (fun t => (Nat.divisors t).card)).sum := by
  unfold T block A006218
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [mul_comm _ (A000041 (k - 1))]
  rw [← Finset.mul_sum]
  congr 1
  apply Finset.sum_nbij' (fun i => i + k - 1) (fun m => m - k + 1)
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc] at hi ⊢; omega
  · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc] at hi; omega
  · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi; congr 2; omega

lemma a6218_succ (m : ℕ) : A006218 (m + 1) = A006218 m + (Nat.divisors (m + 1)).card := by
  unfold A006218; rw [Finset.sum_Icc_succ_top (by omega)]

lemma conj2 (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, T n k = A284870 n := by
  induction n with
  | zero => simp [A284870]
  | succ n ih =>
    have hL : ∑ k ∈ Finset.Icc 1 (n + 1), T (n + 1) k =
        ∑ k ∈ Finset.Icc 1 n, T n k + A006128 (n + 1) := by
      unfold T
      rw [icc_range, icc_range, total, Finset.sum_range_succ]
      have e1 : ∀ x ∈ Finset.range n, A006218 (n + 1 - (x + 1) + 1) * A000041 (x + 1 - 1) =
          A006218 (n - (x + 1) + 1) * A000041 (x + 1 - 1) +
            (Nat.divisors (n - x + 1)).card * A000041 x := by
        intro x hx
        rw [Finset.mem_range] at hx
        rw [show n + 1 - (x + 1) + 1 = (n - (x + 1) + 1) + 1 by omega, a6218_succ,
          show n - (x + 1) + 1 + 1 = n - x + 1 by omega, Nat.add_sub_cancel]
        ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
      have e2 : ∑ i ∈ Finset.range (n + 1), A000041 (n + 1 - (i + 1)) * (Nat.divisors (i + 1)).card =
          ∑ x ∈ Finset.range (n + 1), (Nat.divisors (n - x + 1)).card * A000041 x := by
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_range] at hx
        rw [show n + 1 - (n + 1 - 1 - x + 1) = x by omega, show n + 1 - 1 - x + 1 = n - x + 1 by omega,
          mul_comm]
      rw [e2, Finset.sum_range_succ (fun x => (Nat.divisors (n - x + 1)).card * A000041 x)]
      have h1 : A006218 (n + 1 - (n + 1) + 1) = 1 := by simp [A006218]
      rw [h1, Nat.sub_self]
      simp
      ring
    rw [hL, ih, A284870, A284870, Finset.sum_Icc_succ_top (by omega)]

end OMA.P340526

open OMA.P340526 OMA.S_oeis_a340526 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340526.main :=
  ⟨conj1, fun n _ => conj2 n⟩
