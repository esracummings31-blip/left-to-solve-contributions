import OMAStatements.S_oeis_a239455

namespace OMA.P239455
open OMA.S_oeis_a239455

/-- multiset of a block list: block (v, len) contributes len copies of v -/
def flat (B : List (ℕ × ℕ)) : Multiset ℕ := (B.map fun b => Multiset.replicate b.2 b.1).sum

def Good (B : List (ℕ × ℕ)) : Prop := (∀ b ∈ B, 0 < b.2) ∧ (B.map Prod.snd).Nodup

lemma flat_cons (b : ℕ × ℕ) (B : List (ℕ × ℕ)) :
    flat (b :: B) = Multiset.replicate b.2 b.1 + flat B := by
  simp [flat]

lemma flat_perm {B C : List (ℕ × ℕ)} (h : B.Perm C) : flat B = flat C := by
  unfold flat; exact (h.map _).sum_eq

lemma countP_disj (B : List (ℕ × ℕ)) (u w : ℕ) (h : u ≠ w) :
    B.countP (fun b => b.1 = u) + B.countP (fun b => b.1 = w) ≤ B.length := by
  induction B with
  | nil => simp
  | cons b B ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases h1 : b.1 = u <;> by_cases h2 : b.1 = w <;> simp_all <;> omega

lemma countP_erase_self (B : List (ℕ × ℕ)) (b : ℕ × ℕ) (hb : b ∈ B) (w : ℕ) :
    (B.erase b).countP (fun c => c.1 = w) + (if b.1 = w then 1 else 0) =
      B.countP (fun c => c.1 = w) := by
  have hp := List.perm_cons_erase hb
  have := hp.countP_eq (fun c => decide (c.1 = w))
  rw [this, List.countP_cons]
  simp only [decide_eq_true_eq]

/-- greedy arrangement: no two adjacent blocks with the same value -/
lemma arrange : ∀ (n : ℕ) (B : List (ℕ × ℕ)) (f : ℕ), B.length = n →
    (∀ v, 2 * B.countP (fun b => b.1 = v) ≤ B.length + 1) →
    2 * B.countP (fun b => b.1 = f) ≤ B.length →
    ∃ C : List (ℕ × ℕ), C.Perm B ∧ C.IsChain (fun a b => a.1 ≠ b.1) ∧
      ∀ h ∈ C.head?, h.1 ≠ f := by
  intro n
  induction n with
  | zero =>
    intro B f hB _ _
    rw [List.length_eq_zero_iff] at hB
    subst hB
    exact ⟨[], List.Perm.refl _, List.isChain_nil, by simp⟩
  | succ n ih =>
    intro B f hB hall hf
    -- a block whose value is not f
    have hex : ∃ b ∈ B, b.1 ≠ f := by
      by_contra hcon
      push Not at hcon
      have : B.countP (fun b => b.1 = f) = B.length := by
        rw [List.countP_eq_length]; intro a ha; simpa using hcon a ha
      omega
    let S : Finset ℕ := ((B.filter (fun b => b.1 ≠ f)).map Prod.fst).toFinset
    have hS : S.Nonempty := by
      obtain ⟨b, hb, hbf⟩ := hex
      exact ⟨b.1, by simp [S]; exact ⟨⟨b.2, hb⟩, hbf⟩⟩
    obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S (fun v => B.countP (fun b => b.1 = v)) hS
    have huS' := huS
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter] at huS'
    obtain ⟨b, ⟨hb, hbf⟩, rfl⟩ := huS'
    simp only [decide_eq_true_eq] at hbf
    have hlen : (B.erase b).length = n := by
      rw [List.length_erase_of_mem hb]; omega
    have hcu : 1 ≤ B.countP (fun c => c.1 = b.1) := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, List.countP_eq_zero]; push Not
      exact ⟨b, hb, by simp⟩
    obtain ⟨C, hC, hCc, hCh⟩ := ih (B.erase b) b.1 hlen (by
        intro w
        have e := countP_erase_self B b hb w
        have hu := hall b.1
        by_cases hw : b.1 = w
        · subst hw; simp at e; omega
        · simp [hw] at e
          rw [hlen, e]
          by_cases hwf : w = f
          · subst hwf; omega
          · by_cases h0 : B.countP (fun c => c.1 = w) = 0
            · omega
            · have hwS : w ∈ S := by
                rw [List.countP_eq_zero] at h0; push Not at h0
                obtain ⟨c, hc, hcw⟩ := h0
                simp only [decide_eq_true_eq] at hcw
                simp [S]; exact ⟨⟨c.2, by rw [← hcw]; simpa using hc⟩, hwf⟩
              have := humax w hwS
              have := countP_disj B b.1 w hw
              omega)
      (by
        have e := countP_erase_self B b hb b.1
        simp at e
        have hu := hall b.1
        rw [hlen]; omega)
    refine ⟨b :: C, ?_, ?_, ?_⟩
    · exact (List.Perm.cons b hC).trans (List.perm_cons_erase hb).symm
    · exact List.IsChain.cons hCc (fun y hy => (hCh y hy).symm)
    · simpa using hbf


lemma coe_flatten_blocks (C : List (ℕ × ℕ)) :
    ((C.map fun b => List.replicate b.2 b.1).flatten : Multiset ℕ) = flat C := by
  induction C with
  | nil => simp [flat]
  | cons b C ih =>
    rw [List.map_cons, List.flatten_cons, ← Multiset.coe_add, ih, flat_cons, Multiset.coe_replicate]

lemma runs_blocks (C : List (ℕ × ℕ)) (hpos : ∀ b ∈ C, 0 < b.2)
    (hc : C.IsChain (fun a b => a.1 ≠ b.1)) :
    runLengths (C.map fun b => List.replicate b.2 b.1).flatten = C.map Prod.snd := by
  unfold runLengths
  rw [List.splitBy_flatten]
  · simp [Function.comp_def]
  · simp only [List.mem_map, not_exists, not_and]
    intro b hb h
    have := hpos b hb
    rw [List.replicate_eq_nil_iff] at h; omega
  · intro m hm
    simp only [List.mem_map] at hm
    obtain ⟨b, _, rfl⟩ := hm
    exact List.isChain_replicate_of_rel _ (by simp)
  · rw [List.isChain_map]
    refine List.IsChain.imp_of_mem_imp ?_ hc
    intro a b ha hb hab
    have ha' := hpos a ha
    have hb' := hpos b hb
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    simp [hab]

/-- runs of a list give a good block decomposition -/
lemma good_of_runs (l : List ℕ) (h : (runLengths l).Nodup) :
    ∃ B : List (ℕ × ℕ), Good B ∧ flat B = (l : Multiset ℕ) := by
  refine ⟨(l.splitBy (· == ·)).map (fun r => (r.headD 0, r.length)), ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    simp only [List.mem_map] at hb
    obtain ⟨r, hr, rfl⟩ := hb
    exact List.length_pos_iff.2 (List.ne_nil_of_mem_splitBy hr)
  · simpa [List.map_map, Function.comp_def, runLengths] using h
  · have key : ∀ r ∈ l.splitBy (· == ·), r = List.replicate r.length (r.headD 0) := by
      intro r hr
      have hne := List.ne_nil_of_mem_splitBy hr
      have hch := List.isChain_of_mem_splitBy hr
      obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [List.eq_replicate_iff]
      refine ⟨rfl, ?_⟩
      simp only [List.headD_cons]
      have : ∀ y ∈ x :: t, y = x := by
        clear hr hne
        induction t generalizing x with
        | nil => simp
        | cons z t ih2 =>
          rw [List.isChain_cons_cons] at hch
          have hxz : x = z := by simpa using hch.1
          subst hxz
          intro y hy
          rcases List.mem_cons.1 hy with h | h
          · exact h
          · exact ih2 x hch.2 y h
      exact this
    conv_rhs => rw [← List.flatten_splitBy (· == ·) l]
    have : (l.splitBy (· == ·)) = ((l.splitBy (· == ·)).map (fun r => (r.headD 0, r.length))).map
        (fun b => List.replicate b.2 b.1) := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id (l.splitBy (· == ·))]
      apply List.map_congr_left
      intro r hr
      exact key r hr
    conv_rhs => rw [this]
    rw [coe_flatten_blocks]


lemma mem_flat {B : List (ℕ × ℕ)} {b : ℕ × ℕ} (hb : b ∈ B) (h : 0 < b.2) : b.1 ∈ flat B := by
  rw [flat_perm (List.perm_cons_erase hb), flat_cons]
  exact Multiset.mem_add.2 (Or.inl (Multiset.mem_replicate.2 ⟨by omega, rfl⟩))

/-- the partition p with LS p = flat B: block (v, len) gives v copies of len -/
def pOf (B : List (ℕ × ℕ)) : Multiset ℕ := (B.map fun b => Multiset.replicate b.1 b.2).sum

lemma pOf_cons (b : ℕ × ℕ) (B : List (ℕ × ℕ)) :
    pOf (b :: B) = Multiset.replicate b.1 b.2 + pOf B := by simp [pOf]

lemma mem_pOf {B : List (ℕ × ℕ)} {v : ℕ} (h : v ∈ pOf B) : ∃ b ∈ B, b.2 = v := by
  induction B with
  | nil => simp [pOf] at h
  | cons b B ih =>
    rw [pOf_cons, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨b, by simp, (Multiset.eq_of_mem_replicate h).symm⟩
    · obtain ⟨c, hc, e⟩ := ih h; exact ⟨c, by simp [hc], e⟩

lemma count_pOf_notin (B : List (ℕ × ℕ)) (v : ℕ) (h : v ∉ B.map Prod.snd) :
    (pOf B).count v = 0 := by
  rw [Multiset.count_eq_zero]
  intro hv
  obtain ⟨b, hb, rfl⟩ := mem_pOf hv
  exact h (List.mem_map.2 ⟨b, hb, rfl⟩)

lemma count_pOf (B : List (ℕ × ℕ)) (hB : (B.map Prod.snd).Nodup) (b : ℕ × ℕ) (hb : b ∈ B) :
    (pOf B).count b.2 = b.1 := by
  induction B with
  | nil => simp at hb
  | cons c B ih =>
    rw [List.map_cons, List.nodup_cons] at hB
    rw [pOf_cons, Multiset.count_add, Multiset.count_replicate]
    rcases List.mem_cons.1 hb with rfl | hb
    · simp [count_pOf_notin B b.2 hB.1]
    · have hne : c.2 ≠ b.2 := by
        intro e; exact hB.1 (e ▸ List.mem_map.2 ⟨b, hb, rfl⟩)
      rw [if_neg hne, ih hB.2 hb, zero_add]

lemma sum_pOf (B : List (ℕ × ℕ)) : (pOf B).sum = (flat B).sum := by
  induction B with
  | nil => simp [pOf, flat]
  | cons b B ih =>
    rw [pOf_cons, flat_cons, Multiset.sum_add, Multiset.sum_add, ih,
      Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul, mul_comm]

lemma LS_pOf (B : List (ℕ × ℕ)) (hB : (B.map Prod.snd).Nodup) (hv : ∀ b ∈ B, 0 < b.1) :
    LS (pOf B) = flat B := by
  unfold LS
  have hfin : (pOf B).toFinset = (B.map Prod.snd).toFinset := by
    ext v
    rw [Multiset.mem_toFinset, List.mem_toFinset]
    constructor
    · intro h
      obtain ⟨b, hb, rfl⟩ := mem_pOf h
      exact List.mem_map.2 ⟨b, hb, rfl⟩
    · intro h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      rw [← Multiset.count_pos, count_pOf B hB b hb]
      exact hv b hb
  rw [hfin, List.sum_toFinset _ hB, List.map_map, flat]
  congr 1
  apply List.map_congr_left
  intro b hb
  simp only [Function.comp_apply]
  rw [count_pOf B hB b hb]

lemma las_of_good {n : ℕ} (y : Nat.Partition n) (B : List (ℕ × ℕ)) (hG : Good B)
    (hf : flat B = y.parts) : IsLookAndSay y := by
  refine ⟨⟨pOf B, ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_pOf hv
    exact hG.1 b hb
  · rw [sum_pOf, hf, y.parts_sum]
  · show LS (pOf B) = y.parts
    have hv : ∀ b ∈ B, 0 < b.1 := by
      intro b hb
      have := mem_flat hb (hG.1 b hb)
      rw [hf] at this
      exact y.parts_pos this
    rw [LS_pOf B hG.2 hv, hf]

lemma good_of_las {n : ℕ} (y : Nat.Partition n) (h : IsLookAndSay y) :
    ∃ B : List (ℕ × ℕ), Good B ∧ flat B = y.parts := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.parts.toFinset.toList.map (fun v => (p.parts.count v, v)), ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    simp only [List.mem_map, Finset.mem_toList, Multiset.mem_toFinset] at hb
    obtain ⟨v, hv, rfl⟩ := hb
    exact p.parts_pos hv
  · simp only [List.map_map, Function.comp_def, List.map_id']
    exact Finset.nodup_toList _
  · rw [← hp, flat, List.map_map]
    unfold LS
    rw [← Finset.sum_map_toList]
    rfl


lemma min_balanced (B : List (ℕ × ℕ)) (hG : Good B)
    (hmin : ∀ C : List (ℕ × ℕ), Good C → flat C = flat B → B.length ≤ C.length) (v : ℕ) :
    2 * B.countP (fun b => b.1 = v) ≤ B.length + 1 := by
  classical
  set Bv := B.filter (fun b => b.1 = v) with hBv
  set Bo := B.filter (fun b => ¬ b.1 = v) with hBo
  have hk : B.countP (fun b => b.1 = v) = Bv.length := List.countP_eq_length_filter
  have hsum : B.length = Bv.length + Bo.length := by
    have := List.length_eq_length_filter_add (l := B) (fun b => decide (b.1 = v))
    simpa [hBv, hBo] using this
  have hnd := hG.2
  have hndv : (Bv.map Prod.snd).Nodup := (List.filter_sublist.map _).nodup hnd
  have hndo : (Bo.map Prod.snd).Nodup := (List.filter_sublist.map _).nodup hnd
  set Sv := (Bv.map Prod.snd).toFinset
  set So := (Bo.map Prod.snd).toFinset
  have hcv : Sv.card = Bv.length := by
    rw [List.card_toFinset, List.dedup_eq_self.2 hndv, List.length_map]
  have hco : So.card = Bo.length := by
    rw [List.card_toFinset, List.dedup_eq_self.2 hndo, List.length_map]
  rcases Nat.eq_zero_or_pos Bv.length with h0 | hpos
  · omega
  have hne : Sv.Nonempty := by
    rw [← Finset.card_pos]; omega
  set a := Sv.max' hne
  have haS : a ∈ Sv := Finset.max'_mem _ _
  have memSv : ∀ c ∈ Sv, (v, c) ∈ B := by
    intro c hc
    simp only [Sv, List.mem_toFinset, List.mem_map, hBv, List.mem_filter,
      decide_eq_true_eq] at hc
    obtain ⟨b, ⟨hb, hbv⟩, rfl⟩ := hc
    rw [← hbv]; exact hb
  have hbpos : ∀ b ∈ B, 0 < b.2 := hG.1
  have key : ∀ c ∈ Sv.erase a, a + c ∈ So := by
    intro c hc
    rw [Finset.mem_erase] at hc
    obtain ⟨hca, hcS⟩ := hc
    by_contra hnot
    have hβ := memSv a haS
    have hγ := memSv c hcS
    have hγ' : (v, c) ∈ B.erase (v, a) :=
      (List.mem_erase_of_ne (by intro e; exact hca (Prod.ext_iff.1 e).2)).2 hγ
    set rest := (B.erase (v, a)).erase (v, c)
    have hperm : B.Perm ((v, a) :: (v, c) :: rest) :=
      (List.perm_cons_erase hβ).trans (List.Perm.cons _ (List.perm_cons_erase hγ'))
    have hrestB : ∀ x ∈ rest, x ∈ B := fun x hx =>
      List.mem_of_mem_erase (List.mem_of_mem_erase hx)
    have hnd2 := (hperm.map Prod.snd).nodup_iff.1 hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd2
    have hapos := hbpos _ hβ
    have hcpos := hbpos _ hγ
    have hGC : Good ((v, a + c) :: rest) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp; omega
        · exact hbpos x (hrestB x hx)
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd2.2.2⟩
        intro hm
        obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
        have hxB := hrestB x hx
        by_cases hxv : x.1 = v
        · have : x.2 ∈ Sv := by
            simp only [Sv, List.mem_toFinset, List.mem_map, hBv, List.mem_filter, decide_eq_true_eq]
            exact ⟨x, ⟨hxB, hxv⟩, rfl⟩
          have := Finset.le_max' Sv x.2 this
          simp only at hx2
          omega
        · apply hnot
          simp only [So, List.mem_toFinset, List.mem_map, hBo, List.mem_filter, decide_eq_true_eq]
          exact ⟨x, ⟨hxB, hxv⟩, hx2⟩
    have hfC : flat ((v, a + c) :: rest) = flat B := by
      rw [flat_perm hperm, flat_cons, flat_cons, flat_cons, ← add_assoc, ← Multiset.replicate_add]
    have := hmin _ hGC hfC
    have hl := hperm.length_eq
    simp only [List.length_cons] at this hl
    omega
  have himg : ((Sv.erase a).image (fun c => a + c)) ⊆ So := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact key c hc
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ (add_right_injective a), Finset.card_erase_of_mem haS] at hcard
  omega


lemma run_of_good {n : ℕ} (y : Nat.Partition n) (B : List (ℕ × ℕ)) (hG : Good B)
    (hf : flat B = y.parts) : HasDistinctRunPerm y := by
  classical
  have hex : ∃ m, ∃ C : List (ℕ × ℕ), Good C ∧ flat C = y.parts ∧ C.length = m :=
    ⟨B.length, B, hG, hf, rfl⟩
  obtain ⟨Bm, hGm, hfm, hlm⟩ := Nat.find_spec hex
  have hmin : ∀ C : List (ℕ × ℕ), Good C → flat C = flat Bm → Bm.length ≤ C.length := by
    intro C hC hfC
    rw [hlm]
    exact Nat.find_min' hex ⟨C, hC, hfC.trans hfm, rfl⟩
  have hvpos : ∀ b ∈ Bm, 0 < b.1 := by
    intro b hb
    have := mem_flat hb (hGm.1 b hb)
    rw [hfm] at this
    exact y.parts_pos this
  obtain ⟨C, hC, hCc, -⟩ := arrange Bm.length Bm 0 rfl (min_balanced Bm hGm hmin) (by
    have : Bm.countP (fun b => b.1 = 0) = 0 := by
      rw [List.countP_eq_zero]
      intro b hb
      have := hvpos b hb
      simp; omega
    rw [this]; omega)
  have hCpos : ∀ b ∈ C, 0 < b.2 := fun b hb => hGm.1 b (hC.subset hb)
  refine ⟨(C.map fun b => List.replicate b.2 b.1).flatten, ?_, ?_⟩
  · rw [coe_flatten_blocks, flat_perm hC, hfm]
  · rw [runs_blocks C hCpos hCc]
    exact ((hC.map Prod.snd).nodup_iff).2 hGm.2

end OMA.P239455

open OMA.P239455 OMA.S_oeis_a239455 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239455.main := by
  intro n y
  constructor
  · intro h
    obtain ⟨B, hG, hf⟩ := good_of_las y h
    exact run_of_good y B hG hf
  · rintro ⟨l, hl, hnd⟩
    obtain ⟨B, hG, hf⟩ := good_of_runs l hnd
    exact las_of_good y B hG (hf.trans hl)
