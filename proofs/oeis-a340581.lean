import OMAStatements.S_oeis_a340581

namespace OMA.P340581
open OMA.S_oeis_a340581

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


lemma A70_succ (x : ℕ) : A000070 (x + 1) = A000070 x + A000041 (x + 1) := by
  unfold A000070; rw [Finset.sum_range_succ]

lemma A70_zero : A000070 0 = A000041 0 := by unfold A000070; simp

lemma L_succ (r : ℕ) : L (r + 1) = L r + A000070 r := by
  unfold L
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [A014153]
  · rw [if_neg (by omega), if_neg (by omega), show r + 1 - 1 = r by omega]
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    unfold A014153
    rw [Finset.sum_range_succ (n := r' + 1)]
    simp

lemma L_mono : Monotone L := monotone_nat_of_le_succ (fun r => by rw [L_succ]; omega)

lemma start_eq (N k : ℕ) (h1 : L N < k) (h2 : k ≤ L (N + 1)) : start k = N + 1 := by
  unfold start
  apply le_antisymm
  · exact Nat.sInf_le h2
  · apply le_csInf ⟨N + 1, h2⟩
    intro r hr
    simp only [Set.mem_setOf_eq] at hr
    by_contra hlt
    have := L_mono (show r ≤ N by omega)
    omega

lemma block (g : ℕ → ℕ) : ∀ N, ∑ k ∈ Finset.Icc 1 (L N), g (start k) =
    ∑ r ∈ Finset.range N, A000070 r * g (r + 1) := by
  intro N
  induction N with
  | zero => simp [L]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    rw [show Finset.Icc 1 (L (N + 1)) = Finset.Ioc 0 (L (N + 1)) from Finset.Icc_add_one_left_eq_Ioc 0 _,
      show Finset.Icc 1 (L N) = Finset.Ioc 0 (L N) from Finset.Icc_add_one_left_eq_Ioc 0 _]
    have hle : L N ≤ L (N + 1) := L_mono (by omega)
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle]
    congr 1
    have hc : ∀ k ∈ Finset.Ioc (L N) (L (N + 1)), g (start k) = g (N + 1) := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      rw [start_eq N k hk.1 hk.2]
    rw [Finset.sum_congr rfl hc]
    rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul, L_succ]
    congr 1; omega

lemma final (d : ℕ) : ∀ n, ∑ m ∈ Finset.range n, A000070 (n - 1 - m) * (if d ∣ m + 1 then 1 else 0) =
    ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range j, A000041 (j - (i + 1)) * (if d ∣ i + 1 then 1 else 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, Finset.sum_range_succ, Finset.sum_range_succ (n := n)]
    have : ∀ m ∈ Finset.range n, A000070 (n + 1 - 1 - m) * (if d ∣ m + 1 then 1 else 0) =
        A000070 (n - 1 - m) * (if d ∣ m + 1 then 1 else 0) + A000041 (n + 1 - (m + 1)) * (if d ∣ m + 1 then 1 else 0) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [show n + 1 - 1 - m = (n - 1 - m) + 1 by omega, A70_succ, add_mul,
        show n - 1 - m + 1 = n + 1 - (m + 1) by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib,
      show n + 1 - 1 - n = 0 by omega, show n + 1 - (n + 1) = 0 by omega, A70_zero]
    ring

end OMA.P340581

open OMA.P340581 OMA.S_oeis_a340581 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340581.main := by
  intro n hn
  ext d
  rw [Multiset.count_bind, Multiset.count_sum']
  unfold row
  rw [Multiset.map_map]
  have hL : ((Finset.Icc 1 (L n)).val.map ((fun t => Multiset.count d (Nat.divisors t).val) ∘ T n)).sum =
      ∑ k ∈ Finset.Icc 1 (L n), (fun s => if d ∣ n - s + 1 then 1 else 0) (start k) := by
    rw [Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro k _
    simp only [Function.comp, T]
    rw [Multiset.count_eq_of_nodup (Nat.divisors _).nodup]
    simp [Nat.mem_divisors]
  rw [hL, block (fun s => if d ∣ n - s + 1 then 1 else 0) n]
  have hR : ∀ j ∈ Finset.Icc 1 n, Multiset.count d ((Finset.univ : Finset (Nat.Partition j)).val.bind (fun p => p.parts)) =
      ∑ p : Nat.Partition j, p.parts.count d := by
    intro j _; rw [Multiset.count_bind]; rfl
  rw [Finset.sum_congr rfl hR]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : ∀ j (p : Nat.Partition j), p.parts.count 0 = 0 := by
      intro j p
      rw [Multiset.count_eq_zero]
      intro h
      exact absurd (p.parts_pos h) (lt_irrefl 0)
    simp [this]
  · rw [Finset.sum_congr rfl (fun j _ => (parts_side j d hd).trans (div_side j d hd).symm), ← final d n]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    rw [show n - 1 - m + 1 = n - m by omega, show n - (n - m) + 1 = m + 1 by omega]
