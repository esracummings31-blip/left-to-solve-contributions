import OMAStatements.S_oeis_a386575

namespace OMA.P386575
open OMA.S_oeis_a386575

lemma split_blocks (C : List (ℕ × ℕ)) (hpos : ∀ b ∈ C, 0 < b.2)
    (hc : C.IsChain (fun a b => a.1 ≠ b.1)) :
    (C.map fun b => List.replicate b.2 b.1).flatten.splitBy (· == ·) =
      C.map fun b => List.replicate b.2 b.1 := by
  rw [List.splitBy_flatten]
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

lemma run_rep (l : List ℕ) : ∀ r ∈ l.splitBy (· == ·), r = List.replicate r.length (r.headD 0) := by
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

lemma count_blocks (C : List (ℕ × ℕ)) (q : ℕ) :
    ((C.map fun b => List.replicate b.2 b.1).flatten).count q =
      (C.map fun b => if b.1 = q then b.2 else 0).sum := by
  rw [List.count_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  simp [List.count_replicate]

lemma count_runs (R : List (List ℕ)) (hR : ∀ r ∈ R, r = List.replicate r.length (r.headD 0))
    (p : ℕ) : (R.map (List.count p)).sum = ((R.filter (fun r => r.headD 0 = p)).map List.length).sum := by
  induction R with
  | nil => simp
  | cons r R ih =>
    rw [List.map_cons, List.sum_cons, ih (fun r' hr' => hR r' (by simp [hr']))]
    have hr := hR r (by simp)
    rw [List.filter_cons]
    conv_lhs => rw [hr]
    rw [List.count_replicate]
    by_cases h : r.head?.getD 0 = p <;> simp [h]


lemma family_of_perm (n : ℕ) (h : HasDistinctRunPerm n) : HasSeparableFamily n := by
  classical
  obtain ⟨l, hl, hnd⟩ := h
  set R := l.splitBy (· == ·) with hRdef
  have hrep := run_rep l
  have hinj : ∀ r ∈ R, ∀ r' ∈ R, r.length = r'.length → r = r' :=
    fun r hr r' hr' e => List.inj_on_of_nodup_map hnd hr hr' e
  have hpos : ∀ r ∈ R, 0 < r.length := fun r hr => List.length_pos_iff.2 (List.ne_nil_of_mem_splitBy hr)
  let S : ℕ → Finset ℕ := fun p => ((R.filter (fun r => r.headD 0 = p)).map List.length).toFinset
  have memS : ∀ p x, x ∈ S p ↔ ∃ r ∈ R, r.headD 0 = p ∧ r.length = x := by
    intro p x
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨r, ⟨hr, hp⟩, rfl⟩; exact ⟨r, hr, hp, rfl⟩
    · rintro ⟨r, hr, hp, rfl⟩; exact ⟨r, ⟨hr, hp⟩, rfl⟩
  refine ⟨S, ?_, ?_, ?_, R.map List.length, hnd, ?_, ?_⟩
  · intro p h0
    obtain ⟨r, hr, _, e⟩ := (memS p 0).1 h0
    have := hpos r hr; omega
  · intro p
    have hndp : ((R.filter (fun r => r.headD 0 = p)).map List.length).Nodup :=
      ((List.filter_sublist).map _).nodup hnd
    rw [show S p = ((R.filter (fun r => r.headD 0 = p)).map List.length).toFinset from rfl,
      List.sum_toFinset _ hndp, List.map_id', ← count_runs R hrep p, ← List.count_flatten,
      hRdef, List.flatten_splitBy, ← Nat.primeFactorsList_count_eq, ← Multiset.coe_count,
      ← Multiset.coe_count, hl]
  · intro p q hpq
    rw [Finset.disjoint_left]
    intro x hxp hxq
    obtain ⟨r, hr, hrp, rfl⟩ := (memS p _).1 hxp
    obtain ⟨r', hr', hrq, e⟩ := (memS q _).1 hxq
    have := hinj r' hr' r hr e
    subst this
    exact hpq (hrp.symm.trans hrq)
  · intro x
    simp only [List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r.headD 0, (memS _ _).2 ⟨r, hr, rfl, rfl⟩⟩
    · rintro ⟨p, hx⟩
      obtain ⟨r, hr, _, e⟩ := (memS p x).1 hx
      exact ⟨r, hr, e⟩
  · rw [List.isChain_map]
    have hc := List.isChain_getLast_head_splitBy (· == ·) l
    rw [← hRdef] at hc
    refine List.IsChain.imp_of_mem_imp ?_ hc
    intro a b ha hb hab p hap hbp
    obtain ⟨ha1, hb1, hne⟩ := hab
    obtain ⟨r, hr, hrp, e⟩ := (memS p _).1 hap
    obtain ⟨r', hr', hrp', e'⟩ := (memS p _).1 hbp
    have := hinj r hr a ha e
    subst this
    have := hinj r' hr' b hb e'
    subst this
    -- last of r equals head of r (constant run)
    have hall : ∀ x ∈ r, x = r.headD 0 := by
      intro x hx
      have h1 := hrep r hr
      rw [h1] at hx
      exact List.eq_of_mem_replicate hx
    have hlast : r.getLast ha1 = r.headD 0 := hall _ (List.getLast_mem ha1)
    have hhead : r'.head hb1 = r'.headD 0 := by
      obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hb1
      rfl
    rw [hlast, hhead, hrp, hrp'] at hne
    simp at hne


lemma perm_of_family (n : ℕ) (h : HasSeparableFamily n) : HasDistinctRunPerm n := by
  classical
  obtain ⟨S, h0, hsum, hdisj, w, hwnd, hwmem, hwc⟩ := h
  let owner : ℕ → ℕ := fun x => if hx : ∃ p, x ∈ S p then hx.choose else 0
  have own_mem : ∀ x p, x ∈ S p → x ∈ S (owner x) := by
    intro x p hx
    have hx' : ∃ p, x ∈ S p := ⟨p, hx⟩
    simp only [owner, dif_pos hx']
    exact hx'.choose_spec
  have own_eq : ∀ x p, x ∈ S p → owner x = p := by
    intro x p hx
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ _ hne) (own_mem x p hx) hx
  let C : List (ℕ × ℕ) := w.map fun x => (owner x, x)
  have hCpos : ∀ b ∈ C, 0 < b.2 := by
    intro b hb
    simp only [C, List.mem_map] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    obtain ⟨p, hp⟩ := (hwmem x).1 hx
    have : x ≠ 0 := fun e => h0 p (e ▸ hp)
    simp; omega
  have hCc : C.IsChain (fun a b => a.1 ≠ b.1) := by
    simp only [C]
    rw [List.isChain_map]
    refine List.IsChain.imp_of_mem_imp ?_ hwc
    intro x y hx hy hxy e
    obtain ⟨p, hp⟩ := (hwmem x).1 hx
    obtain ⟨q, hq⟩ := (hwmem y).1 hy
    have ex := own_eq x p hp
    have ey := own_eq y q hq
    simp only at e
    rw [ex, ey] at e
    subst e
    exact hxy p hp hq
  refine ⟨(C.map fun b => List.replicate b.2 b.1).flatten, ?_, ?_⟩
  · ext q
    rw [Multiset.coe_count, Multiset.coe_count, count_blocks, Nat.primeFactorsList_count_eq,
      ← hsum q]
    simp only [C, List.map_map]
    have hsub : S q ⊆ w.toFinset := fun x hx => List.mem_toFinset.2 ((hwmem x).2 ⟨q, hx⟩)
    rw [← Finset.inter_eq_right.2 hsub, ← Finset.sum_ite_mem, List.sum_toFinset _ hwnd]
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨p, hp⟩ := (hwmem x).1 hx
    simp only [Function.comp_apply, own_eq x p hp]
    by_cases hpq : p = q
    · subst hpq; simp [hp]
    · have : x ∉ S q := fun h => hpq (by rw [← own_eq x p hp, own_eq x q h])
      simp [hpq, this]
  · rw [split_blocks C hCpos hCc, List.map_map]
    have : (List.length ∘ fun b : ℕ × ℕ => List.replicate b.2 b.1) = Prod.snd := by
      funext b; simp
    rw [this]
    simp only [C, List.map_map]
    have e : (Prod.snd ∘ fun x => (owner x, x)) = id := rfl
    rw [e, List.map_id]
    exact hwnd

end OMA.P386575

open OMA.P386575 OMA.S_oeis_a386575 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386575.main :=
  fun n _ => ⟨perm_of_family n, family_of_perm n⟩
