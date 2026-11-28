import OMAStatements.S_oeis_a391629

namespace OMA.S_oeis_a391629.Pf
open OMA.S_oeis_a391629

lemma fs_cons2 (x y : ℕ) (r : List ℕ) :
    firstSums (x :: y :: r) = (x + y) :: firstSums (y :: r) := by
  simp [firstSums]

lemma fs_nil : firstSums [] = [] := by simp [firstSums]
lemma fs_one (x : ℕ) : firstSums [x] = [] := by simp [firstSums]

lemma mem_fs : ∀ (l : List ℕ) (w : ℕ), w ∈ firstSums l → ∃ a ∈ l, ∃ b ∈ l.tail, w = a + b
  | [], w, h => by simp [fs_nil] at h
  | [x], w, h => by simp [fs_one] at h
  | x :: y :: r, w, h => by
      rw [fs_cons2, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨x, by simp, y, by simp, rfl⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_fs (y :: r) w h
        exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, rfl⟩

lemma fs_anti : ∀ p : List ℕ, p.Pairwise (· ≥ ·) → (firstSums p).Pairwise (· ≥ ·)
  | [], _ => by simp [fs_nil]
  | [x], _ => by simp [fs_one]
  | x :: y :: r, h => by
      rw [fs_cons2, List.pairwise_cons]
      have h' := List.pairwise_cons.1 h
      refine ⟨?_, fs_anti (y :: r) h'.2⟩
      intro w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_fs (y :: r) w hw
      have h1 : a ≤ x := h'.1 a ha
      have h2 : b ≤ y := (List.pairwise_cons.1 h'.2).1 b hb
      omega

lemma fs_rep (x : ℕ) : ∀ k : ℕ, firstSums (List.replicate (k + 1) x) = List.replicate k (x + x)
  | 0 => by simp [fs_one]
  | k + 1 => by
      rw [List.replicate_succ, List.replicate_succ, fs_cons2, ← List.replicate_succ, fs_rep x k,
        List.replicate_succ]

lemma coe_partsAsc {n : ℕ} (q : Nat.Partition n) : ((partsAsc q : List ℕ) : Multiset ℕ) = q.parts :=
  Multiset.sort_eq _ _

lemma rep_imp {n : ℕ} (hn : 1 ≤ n) (q : Nat.Partition n) (h : IsFirstSumsOfPartition q) :
    ∃ c, q.parts = Multiset.replicate (Multiset.card q.parts) c ∧
      ((Multiset.card q.parts = 1 ∧ 2 ≤ c) ∨ (2 ≤ Multiset.card q.parts ∧ Even c)) := by
  obtain ⟨p, hpos, hdec, hfs⟩ := h
  have hL : (partsAsc q).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hcoe := coe_partsAsc q
  have hcard : Multiset.card q.parts = (partsAsc q).length := by
    rw [← hcoe, Multiset.coe_card]
  have hA := fs_anti p hdec
  rw [hfs] at hA
  -- the list is constant
  have hconst : ∀ L : List ℕ, L.Pairwise (· ≤ ·) → L.Pairwise (· ≥ ·) → ∀ c, L.head? = some c →
      L = List.replicate L.length c := by
    intro L h1 h2 c hc
    cases L with
    | nil => simp at hc
    | cons d L =>
      simp at hc; subst hc
      rw [List.eq_replicate_iff]
      refine ⟨rfl, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · rfl
      · exact le_antisymm ((List.pairwise_cons.1 h2).1 w hw) ((List.pairwise_cons.1 h1).1 w hw)
  have hne : q.parts ≠ 0 := by
    intro h0; have := q.parts_sum; rw [h0] at this; simp at this; omega
  match p, hpos, hdec, hfs with
  | [], _, _, hfs => rw [fs_nil] at hfs; exact absurd (by rw [← hcoe, ← hfs]; rfl) hne
  | [x], _, _, hfs => rw [fs_one] at hfs; exact absurd (by rw [← hcoe, ← hfs]; rfl) hne
  | [x, y], hpos, _, hfs =>
      have e : partsAsc q = [x + y] := by rw [← hfs]; simp [firstSums]
      refine ⟨x + y, ?_, Or.inl ⟨?_, ?_⟩⟩
      · rw [hcard, e, ← hcoe, e]; simp
      · rw [hcard, e]; simp
      · have := hpos x (by simp); have := hpos y (by simp); omega
  | x :: y :: z :: r, hpos, hdec, hfs =>
      have e : partsAsc q = (x + y) :: (y + z) :: firstSums (z :: r) := by
        rw [← hfs, fs_cons2, fs_cons2]
      have hxy : y ≤ x := (List.pairwise_cons.1 hdec).1 y (by simp)
      have hyz : z ≤ y := (List.pairwise_cons.1 (List.pairwise_cons.1 hdec).2).1 z (by simp)
      have hle : x + y ≤ y + z := by
        have := hL; rw [e] at this; exact (List.pairwise_cons.1 this).1 _ (by simp)
      have hk := hconst (partsAsc q) hL hA (x + y) (by rw [e]; rfl)
      refine ⟨x + y, ?_, Or.inr ⟨?_, ⟨x, by omega⟩⟩⟩
      · rw [hcard]; conv_lhs => rw [← hcoe, hk]
        exact Multiset.coe_replicate _ _
      · rw [hcard, e]; simp

lemma rep_of {n : ℕ} (q : Nat.Partition n) (s c : ℕ) (hq : q.parts = Multiset.replicate s c)
    (h : (s = 1 ∧ 2 ≤ c) ∨ (2 ≤ s ∧ Even c)) : IsFirstSumsOfPartition q := by
  have hL : partsAsc q = List.replicate s c := by
    have : ((partsAsc q : List ℕ) : Multiset ℕ) = ((List.replicate s c : List ℕ) : Multiset ℕ) := by
      rw [coe_partsAsc, hq, Multiset.coe_replicate]
    exact List.perm_replicate.1 (Multiset.coe_eq_coe.1 this)
  rcases h with ⟨rfl, hc⟩ | ⟨hs, x, rfl⟩
  · refine ⟨[c - 1, 1], ?_, ?_, ?_⟩
    · intro w hw; simp at hw; omega
    · simp; omega
    · rw [hL]; simp [firstSums]; omega
  · have hx : 0 < x := by
      have hm : x + x ∈ q.parts := by rw [hq]; exact Multiset.mem_replicate.2 ⟨by omega, rfl⟩
      have := q.parts_pos hm; omega
    refine ⟨List.replicate (s + 1) x, ?_, ?_, ?_⟩
    · intro w hw; rw [(List.mem_replicate.1 hw).2]; exact hx
    · exact List.pairwise_replicate.2 (Or.inr le_rfl)
    · rw [fs_rep, hL]

end OMA.S_oeis_a391629.Pf

open OMA.S_oeis_a391629 OMA.S_oeis_a391629.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a391629.main := by
  classical
  intro n hn
  have hR : (Finset.univ.filter (fun q : Nat.Partition n => IsFirstSumsOfPartition q)).card
      = A368684 n := by
    unfold A368684
    refine Finset.card_bij (fun q _ => Multiset.card q.parts) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨c, hc, hcase⟩ := rep_imp hn q hq
      have hsum : Multiset.card q.parts * c = n := by
        have := q.parts_sum; rw [hc, Multiset.sum_replicate, smul_eq_mul] at this; exact this
      simp only [Finset.mem_filter, Finset.mem_Icc]
      generalize Multiset.card q.parts = s at hsum hcase
      rcases hcase with ⟨rfl, hc2⟩ | ⟨hs, x, rfl⟩
      · refine ⟨⟨le_rfl, by omega⟩, one_dvd _, one_dvd _⟩
      · have hx : 0 < x := by
          rcases Nat.eq_zero_or_pos x with h0 | h0
          · subst h0; simp at hsum; omega
          · exact h0
        have e : n / 2 = s * x := by rw [← hsum]; rw [show s * (x + x) = 2 * (s * x) by ring]; omega
        refine ⟨⟨by omega, ?_⟩, ⟨x + x, hsum.symm⟩, ⟨x, e⟩⟩
        rw [e]; exact Nat.le_mul_of_pos_right s hx
    · intro q1 h1 q2 h2 he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨c1, hc1, hk1⟩ := rep_imp hn q1 h1
      obtain ⟨c2, hc2, hk2⟩ := rep_imp hn q2 h2
      have s1 : Multiset.card q1.parts * c1 = n := by
        have := q1.parts_sum; rw [hc1, Multiset.sum_replicate, smul_eq_mul] at this; exact this
      have s2 : Multiset.card q2.parts * c2 = n := by
        have := q2.parts_sum; rw [hc2, Multiset.sum_replicate, smul_eq_mul] at this; exact this
      have hpos : 0 < Multiset.card q1.parts := by omega
      rw [he] at s1 hpos
      have : c1 = c2 := Nat.eq_of_mul_eq_mul_left hpos (s1.trans s2.symm)
      apply Nat.Partition.ext
      rw [hc1, hc2, he, this]
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      obtain ⟨⟨hs1, hs2⟩, hdn, hdh⟩ := hs
      have hsn : s ≤ n := by omega
      let q : Nat.Partition n :=
        { parts := Multiset.replicate s (n / s)
          parts_pos := by
            intro i hi
            rw [(Multiset.mem_replicate.1 hi).2]
            exact Nat.div_pos hsn (by omega)
          parts_sum := by
            rw [Multiset.sum_replicate, smul_eq_mul]; exact Nat.mul_div_cancel' hdn }
      refine ⟨q, ?_, by simp [q]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply rep_of q s (n / s) rfl
      rcases Nat.lt_or_ge s 2 with h | h
      · left
        refine ⟨by omega, ?_⟩
        have : s = 1 := by omega
        subst this; simp; omega
      · right
        refine ⟨h, ?_⟩
        obtain ⟨k, hk⟩ := hdh
        have hev : n = s * (2 * k) := by
          rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
          · have : n / 2 = m := by omega
            rw [this] at hk; rw [hm, hk]; ring
          · exfalso
            have : n / 2 = m := by omega
            rw [this] at hk
            have h1 : s ∣ 2 * (s * k) + 1 := by rw [← hk, ← hm]; exact hdn
            have h2 : s ∣ 1 := (Nat.dvd_add_right ⟨2 * k, by ring⟩).1 h1
            have := Nat.le_of_dvd one_pos h2
            omega
        rw [hev, Nat.mul_div_cancel_left _ (by omega)]
        exact ⟨k, by ring⟩
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Nat.Partition n)))
    (fun q : Nat.Partition n => IsFirstSumsOfPartition q)
  unfold a A000041
  rw [Finset.card_univ] at htot
  rw [hR] at htot
  convert (by omega : (Finset.univ.filter fun q : Nat.Partition n => ¬ IsFirstSumsOfPartition q).card
    = Fintype.card (Nat.Partition n) - A368684 n)
