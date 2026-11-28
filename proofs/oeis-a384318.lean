import OMAStatements.S_oeis_a384318

namespace OMA.S_oeis_a384318.Pf
open OMA.S_oeis_a384318

lemma part_lt {S : Finset ℕ} {h : ℕ → Finset ℕ} (hf : IsFamily S h) {x : ℕ} (hx : x ∈ S)
    (hne : h x ≠ {x}) : ∀ y ∈ h x, y < x := by
  obtain ⟨hpos, hsum⟩ := hf.1 x hx
  intro y hy
  have hle : y ≤ x := by
    rw [← hsum]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
  rcases Nat.lt_or_ge y x with hlt | hge
  · exact hlt
  · exfalso
    have hyx : y = x := le_antisymm hle hge
    subst hyx
    have e := Finset.sum_erase_add (h y) (f := id) hy
    rw [hsum] at e
    have hz : ((h y).erase y).sum id = 0 := by simp at e ⊢; omega
    rw [Finset.sum_eq_zero_iff] at hz
    have hemp : (h y).erase y = ∅ := by
      ext z; simp only [Finset.notMem_empty, iff_false]
      intro hz'
      have := hz z hz'; have := hpos z (Finset.mem_of_mem_erase hz'); simp at *; omega
    rcases Finset.erase_eq_empty_iff _ _ |>.1 hemp with h0 | h0
    · rw [h0] at hy; simp at hy
    · exact hne h0

lemma of_family {S : Finset ℕ} {h : ℕ → Finset ℕ} (hf : IsFamily S h)
    (hex : ∃ x, x ∈ S ∧ h x ≠ {x}) : NotMaximallyRefined S := by
  classical
  let x := Nat.find hex
  have hx : x ∈ S ∧ h x ≠ {x} := Nat.find_spec hex
  refine ⟨x, hx.1, h x, ?_, (hf.1 x hx.1).2⟩
  intro t ht
  refine ⟨(hf.1 x hx.1).1 t ht, ?_⟩
  intro htS
  have hlt : t < x := part_lt hf hx.1 hx.2 t ht
  have hdis := hf.2 x hx.1 t htS (by omega)
  have htt : h t ≠ {t} := by
    intro e
    rw [e] at hdis
    exact (Finset.disjoint_singleton_right.1 hdis) ht
  exact Nat.find_min hex hlt ⟨htS, htt⟩

lemma iff_of_pos (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s) :
    NotMaximallyRefined S ↔ MoreThanOneWay S := by
  classical
  have hg : IsFamily S (fun x => {x}) := by
    refine ⟨fun s hs => ⟨?_, by simp⟩, ?_⟩
    · intro x hx; simp at hx; subst hx; exact hS _ hs
    · intro s _ t _ hst; simpa using hst
  constructor
  · rintro ⟨s, hs, T, hT, hsum⟩
    have hsT : s ∉ T := fun h => (hT s h).2 hs
    refine ⟨fun x => if x = s then T else {x}, fun x => {x}, ?_, hg, s, hs, ?_⟩
    · refine ⟨fun x hx => ?_, ?_⟩
      · by_cases hxs : x = s
        · subst hxs; beta_reduce; rw [if_pos rfl]; exact ⟨fun y hy => (hT y hy).1, hsum⟩
        · simp only [if_neg hxs]; exact (hg.1 x hx)
      · intro x hx y hy hxy
        by_cases hxs : x = s
        · subst hxs
          beta_reduce; rw [if_pos rfl, if_neg (Ne.symm hxy)]
          exact Finset.disjoint_singleton_right.2 (fun h => (hT y h).2 hy)
        · by_cases hys : y = s
          · subst hys
            beta_reduce; rw [if_pos rfl, if_neg hxs]
            exact Finset.disjoint_singleton_left.2 (fun h => (hT x h).2 hx)
          · simp only [if_neg hxs, if_neg hys]; simpa using hxy
    · intro e
      simp only [if_true] at e
      rw [e] at hsT; simp at hsT
  · rintro ⟨f, g, hf, hg', s, hs, hne⟩
    by_cases hfs : f s = {s}
    · exact of_family hg' ⟨s, hs, fun e => hne (hfs.trans e.symm)⟩
    · exact of_family hf ⟨s, hs, hfs⟩

end OMA.S_oeis_a384318.Pf

open OMA.S_oeis_a384318 OMA.S_oeis_a384318.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a384318.main := by
  classical
  intro n
  unfold a
  congr 1
  apply Finset.filter_congr
  intro S hS
  unfold strictPartitions at hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact iff_of_pos S (fun s hs => (Finset.mem_Icc.1 (hS.1 hs)).1)
