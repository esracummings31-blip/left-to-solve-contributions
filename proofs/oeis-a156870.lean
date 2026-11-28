import OMAStatements.S_oeis_a156870

namespace OMA.P156870
open OMA.S_oeis_a156870

def S' (k : ℕ) (q : ℚ) : Set (Multiset ℕ) :=
  {s | Multiset.card s = k ∧ (∀ x ∈ s, 0 < x) ∧ (s.map (fun x : ℕ => (1 : ℚ) / x)).sum = q}

lemma sum_cons_erase (s : Multiset ℕ) (x : ℕ) (hx : x ∈ s) :
    (s.map (fun y : ℕ => (1 : ℚ) / y)).sum =
      1 / x + ((s.erase x).map (fun y : ℕ => (1 : ℚ) / y)).sum := by
  conv_lhs => rw [← Multiset.cons_erase hx]
  rw [Multiset.map_cons, Multiset.sum_cons]

lemma sum_nonneg' (s : Multiset ℕ) : 0 ≤ (s.map (fun y : ℕ => (1 : ℚ) / y)).sum := by
  apply Multiset.sum_nonneg
  intro y hy
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
  positivity

lemma fin : ∀ k : ℕ, ∀ q : ℚ, (S' k q).Finite := by
  intro k
  induction k with
  | zero =>
    intro q
    apply (Set.finite_singleton (0 : Multiset ℕ)).subset
    intro s hs
    exact Multiset.card_eq_zero.1 hs.1
  | succ k ih =>
    intro q
    apply Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (Finset.Icc 1 ⌊((k + 1 : ℚ) / q)⌋₊))
      (fun x _ => (ih (q - 1 / x)).image (fun t => x ::ₘ t)))
    rintro s ⟨hc, hpos, hsum⟩
    have hne : s.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]
      intro h; rw [h] at hc; simp at hc
    set x := s.toFinset.min' hne with hxdef
    have hx : x ∈ s := Multiset.mem_toFinset.1 (Finset.min'_mem _ _)
    have hxmin : ∀ y ∈ s, x ≤ y := fun y hy => Finset.min'_le _ _ (Multiset.mem_toFinset.2 hy)
    have hx0 : 0 < x := hpos x hx
    have hxq : (0 : ℚ) < x := by exact_mod_cast hx0
    have hdecomp := sum_cons_erase s x hx
    have hq : 1 / (x : ℚ) ≤ q := by
      rw [← hsum, hdecomp]; linarith [sum_nonneg' (s.erase x)]
    have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hq
    have hub : q ≤ (k + 1 : ℚ) * (1 / x) := by
      rw [← hsum]
      have := Multiset.sum_le_card_nsmul (s.map (fun y : ℕ => (1 : ℚ) / y)) (1 / (x : ℚ)) (by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
        apply one_div_le_one_div_of_le hxq
        exact_mod_cast hxmin z hz)
      rw [Multiset.card_map, hc, nsmul_eq_mul] at this
      push_cast at this
      exact this
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_Icc, Set.mem_Icc]
    refine ⟨x, ⟨hx0, ?_⟩, s.erase x, ⟨?_, ?_, ?_⟩, Multiset.cons_erase hx⟩
    · apply Nat.le_floor
      rw [le_div_iff₀ hqpos]
      have : q * x ≤ k + 1 := by
        have h2 := mul_le_mul_of_nonneg_right hub hxq.le
        rw [mul_assoc, one_div_mul_cancel hxq.ne', mul_one] at h2
        exact h2
      linarith
    · rw [Multiset.card_erase_of_mem hx, hc]; rfl
    · intro y hy; exact hpos y (Multiset.mem_of_mem_erase hy)
    · rw [hdecomp] at hsum; linarith

lemma seqs_eq (n k : ℕ) : seqs n k = S' n k := rfl

/-- adding m ones -/
lemma add_ones_mem (n k m : ℕ) (t : Multiset ℕ) (ht : t ∈ seqs n k) :
    t + Multiset.replicate m 1 ∈ seqs (n + m) (k + m) := by
  obtain ⟨hc, hpos, hsum⟩ := ht
  refine ⟨by rw [Multiset.card_add, hc, Multiset.card_replicate], ?_, ?_⟩
  · intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    · exact hpos x h
    · rw [Multiset.eq_of_mem_replicate h]; norm_num
  · rw [Multiset.map_add, Multiset.sum_add, hsum, Multiset.map_replicate, Multiset.sum_replicate]
    push_cast; ring

lemma ones (n m : ℕ) (s : Multiset ℕ) (hs : s ∈ seqs (2 * n + m) (n + m)) :
    m ≤ s.count 1 := by
  obtain ⟨hc, hpos, hsum⟩ := hs
  set f := fun y : ℕ => (1 : ℚ) / y
  have hsplit := Multiset.filter_add_not (fun y => y = 1) s
  have h1 : s.filter (fun y => y = 1) = Multiset.replicate (s.count 1) 1 := Multiset.filter_eq' s 1
  set t := s.filter (fun y => ¬ y = 1)
  have hcard : Multiset.card t + s.count 1 = 2 * n + m := by
    have e := congrArg Multiset.card hsplit
    rw [Multiset.card_add, h1, Multiset.card_replicate] at e
    omega
  have hbound : (t.map f).sum ≤ Multiset.card t * (1 / 2 : ℚ) := by
    have := Multiset.sum_le_card_nsmul (t.map f) (1 / 2 : ℚ) (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      have hz1 := (Multiset.mem_filter.1 hz)
      have hz2 : 2 ≤ z := by have := hpos z hz1.1; have := hz1.2; omega
      show 1 / (z : ℚ) ≤ 1 / 2
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hz2)
    rwa [Multiset.card_map, nsmul_eq_mul] at this
  have hsum' : (s.map f).sum = s.count 1 + (t.map f).sum := by
    have e := congrArg (fun u : Multiset ℕ => (u.map f).sum) hsplit
    rw [Multiset.map_add, Multiset.sum_add, h1, Multiset.map_replicate,
      Multiset.sum_replicate] at e
    rw [← e]
    simp [f]
  rw [hsum] at hsum'
  have hcardq : (Multiset.card t : ℚ) + s.count 1 = 2 * n + m := by exact_mod_cast hcard
  have : (m : ℚ) ≤ s.count 1 := by push_cast at hsum'; nlinarith
  exact_mod_cast this

theorem part_eq (n m : ℕ) : A156869 (2 * n + m) (n + m) = a n := by
  unfold A156869 a
  have hinj : Function.Injective (fun t : Multiset ℕ => t + Multiset.replicate m 1) :=
    fun a b h => add_right_cancel h
  have himg : (fun t : Multiset ℕ => t + Multiset.replicate m 1) '' seqs (2 * n) n =
      seqs (2 * n + m) (n + m) := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact add_ones_mem _ _ _ t ht
    · intro hs
      have hle : Multiset.replicate m 1 ≤ s := Multiset.le_count_iff_replicate_le.1 (ones n m s hs)
      refine ⟨s - Multiset.replicate m 1, ?_, tsub_add_cancel_of_le hle⟩
      obtain ⟨hc, hpos, hsum⟩ := hs
      have hs' : s = (s - Multiset.replicate m 1) + Multiset.replicate m 1 :=
        (tsub_add_cancel_of_le hle).symm
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg Multiset.card hs'
        rw [Multiset.card_add, Multiset.card_replicate, hc] at this
        omega
      · intro x hx; exact hpos x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
      · have := congrArg (fun u : Multiset ℕ => (u.map (fun y : ℕ => (1 : ℚ) / y)).sum) hs'
        rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
          hsum] at this
        rw [nsmul_eq_mul] at this
        push_cast at this ⊢
        linarith
  rw [← himg, Set.ncard_image_of_injective _ hinj]

theorem part_ne (n r : ℕ) (hr : 1 ≤ r) (hrn : r < n) : A156869 (2 * n - r) (n - r) ≠ a n := by
  unfold A156869 a
  have hinj : Function.Injective (fun t : Multiset ℕ => t + Multiset.replicate r 1) :=
    fun a b h => add_right_cancel h
  have hsub : (fun t : Multiset ℕ => t + Multiset.replicate r 1) '' seqs (2 * n - r) (n - r) ⊂
      seqs (2 * n) n := by
    constructor
    · rintro _ ⟨t, ht, rfl⟩
      have := add_ones_mem _ _ r t ht
      rwa [show 2 * n - r + r = 2 * n by omega, show n - r + r = n by omega] at this
    · intro hcon
      have hmem : Multiset.replicate (2 * n) 2 ∈ seqs (2 * n) n := by
        refine ⟨Multiset.card_replicate _ _, fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; norm_num, ?_⟩
        rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
        push_cast; ring
      obtain ⟨t, -, ht⟩ := hcon hmem
      have h1 : (1 : ℕ) ∈ t + Multiset.replicate r 1 :=
        Multiset.mem_add.2 (Or.inr (Multiset.mem_replicate.2 ⟨by omega, rfl⟩))
      simp only at ht
      rw [ht] at h1
      have := Multiset.eq_of_mem_replicate h1
      omega
  have hfin : (seqs (2 * n) n).Finite := fin _ _
  have := Set.ncard_lt_ncard hsub hfin
  rw [Set.ncard_image_of_injective _ hinj] at this
  omega

end OMA.P156870

theorem OMA.solution : type_of% @OMA.S_oeis_a156870.main := by
  intro n _
  exact ⟨fun m => OMA.P156870.part_eq n m, fun r hr hrn => OMA.P156870.part_ne n r hr hrn⟩
