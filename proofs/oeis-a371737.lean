import OMAStatements.S_oeis_a371737

namespace OMA.S_oeis_a371737.Pf
open OMA.S_oeis_a371737

lemma gauss (T : Finset ℕ) (L : ℕ) (h : ∀ x ∈ T, x ≤ L) : 2 * T.sum id ≤ L * (L + 1) := by
  have hsub : T ⊆ Finset.range (L + 1) := fun x hx => Finset.mem_range.2 (by have := h x hx; omega)
  have h1 : T.sum id ≤ (Finset.range (L + 1)).sum id := Finset.sum_le_sum_of_subset hsub
  have h2 := Finset.sum_range_id_mul_two (L + 1)
  simp only [Nat.add_sub_cancel] at h2
  have h3 : (Finset.range (L + 1)).sum id = ∑ i ∈ Finset.range (L + 1), i := rfl
  rw [h3] at h1
  nlinarith

def Q (n : ℕ) : Prop := ∃ d m, n = m * d ∧ 2 ≤ m ∧ 2 * m ≤ d + 1

def pair (d k : ℕ) : Finset ℕ := {k, d - k}

lemma construct (d m : ℕ) (hm : 2 ≤ m) (hdm : 2 * m ≤ d + 1) :
    ∃ y : Finset ℕ, y.sum id = m * d ∧ Quanimous y ∧ d ∈ y ∧ 1 ∈ y ∧ d ≠ 1 ∧
      (∀ x ∈ y, 0 < x ∧ x ≤ d) := by
  classical
  let B : Finset (Finset ℕ) := insert {d} ((Finset.Icc 1 (m - 1)).image (pair d))
  have memB : ∀ b, b ∈ B ↔ b = {d} ∨ ∃ k, (1 ≤ k ∧ k ≤ m - 1) ∧ pair d k = b := by
    intro b; simp [B, Finset.mem_Icc]
  have hpair_mem : ∀ k x, x ∈ pair d k ↔ x = k ∨ x = d - k := by
    intro k x; simp [pair]
  have hdisj : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Disjoint b c := by
    intro b hb c hc hbc
    rw [memB] at hb hc
    rw [Finset.disjoint_left]
    intro x hxb hxc
    rcases hb with rfl | ⟨k, hk, rfl⟩ <;> rcases hc with rfl | ⟨j, hj, rfl⟩
    · exact hbc rfl
    · simp at hxb; rw [hpair_mem] at hxc; omega
    · simp at hxc; rw [hpair_mem] at hxb; omega
    · rw [hpair_mem] at hxb hxc
      have hkj : k ≠ j := by rintro rfl; exact hbc rfl
      omega
  have hsumB : ∀ b ∈ B, b.sum id = d := by
    intro b hb
    rw [memB] at hb
    rcases hb with rfl | ⟨k, hk, rfl⟩
    · simp
    · unfold pair; rw [Finset.sum_pair (by omega)]; simp; omega
  have hinj : Set.InjOn (pair d) (Finset.Icc 1 (m - 1) : Set ℕ) := by
    intro k hk j hj e
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk hj
    have : k ∈ pair d j := by rw [← e]; simp [pair]
    rw [hpair_mem] at this; omega
  have hnot : ({d} : Finset ℕ) ∉ (Finset.Icc 1 (m - 1)).image (pair d) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨k, hk, e⟩ := h
    rw [Finset.mem_Icc] at hk
    have : k ∈ ({d} : Finset ℕ) := by rw [← e]; simp [pair]
    simp at this; omega
  have hcard : B.card = m := by
    simp only [B]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hpd : (B : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro b hb c hc hbc; exact hdisj b hb c hc hbc
  refine ⟨B.biUnion id, ?_, ⟨B, by omega, ?_, hdisj, rfl, d, hsumB⟩, ?_, ?_, by omega, ?_⟩
  · rw [Finset.sum_biUnion hpd, Finset.sum_congr rfl (fun b hb => (hsumB b hb : (id b).sum id = d)),
      Finset.sum_const, hcard, smul_eq_mul]
  · intro b hb
    rw [memB] at hb
    rcases hb with rfl | ⟨k, hk, rfl⟩
    · simp
    · exact ⟨k, by simp [pair]⟩
  · rw [Finset.mem_biUnion]; exact ⟨{d}, by simp [B], by simp⟩
  · rw [Finset.mem_biUnion]; exact ⟨pair d 1, (memB _).2 (Or.inr ⟨1, by omega, rfl⟩), by simp [pair]⟩
  · intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨b, hb, hxb⟩ := hx
    rw [memB] at hb
    rcases hb with rfl | ⟨k, hk, rfl⟩
    · simp at hxb; omega
    · simp only [id] at hxb; rw [hpair_mem] at hxb; omega

lemma nec1 (n : ℕ) (hn : 1 ≤ n) (y : Finset ℕ) (hy : y ∈ strictPartitions n) (hq : Quanimous y) :
    Q n := by
  classical
  unfold strictPartitions at hy
  rw [Finset.mem_filter, Finset.mem_powerset] at hy
  obtain ⟨B, hB2, _, hdisj, hU, s, hs⟩ := hq
  have hpd : (B : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro b hb c hc hbc; exact hdisj b hb c hc hbc
  have hsum : n = B.card * s := by
    rw [← hy.2, ← hU, Finset.sum_biUnion hpd,
      Finset.sum_congr rfl (fun b hb => (hs b hb : (id b).sum id = s)), Finset.sum_const,
      smul_eq_mul]
  have hle : ∀ x ∈ y, x ≤ s := by
    intro x hx
    rw [← hU, Finset.mem_biUnion] at hx
    obtain ⟨b, hb, hxb⟩ := hx
    rw [← hs b hb]
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxb
  have hg := gauss y s hle
  rw [hy.2] at hg
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at hsum; omega
    · exact h
  refine ⟨s, B.card, hsum, hB2, ?_⟩
  have : s * (2 * B.card) ≤ s * (s + 1) := by
    calc s * (2 * B.card) = 2 * n := by rw [hsum]; ring
      _ ≤ s * (s + 1) := hg
  exact Nat.le_of_mul_le_mul_left this hs0

lemma nec2 (n : ℕ) (T : Finset ℕ) (h2 : 2 ≤ T.card) (hpos : ∀ x ∈ T, 0 < x) (hsum : T.sum id = n)
    (L : ℕ) (hL : L ∈ T) (hmax : ∀ x ∈ T, x ≤ L) (hdvd : L ∣ n) : Q n := by
  classical
  obtain ⟨x, hx, hxL⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) L
  have hsub : ({x, L} : Finset ℕ) ⊆ T := by
    intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have h1 := Finset.sum_le_sum_of_subset (f := id) hsub
  rw [Finset.sum_pair hxL, hsum] at h1
  have hx0 := hpos x hx
  have hL0 := hpos L hL
  have hg := gauss T L hmax
  rw [hsum] at hg
  obtain ⟨m, hm⟩ := hdvd
  have hm2 : 2 ≤ m := by
    by_contra hc
    have : m ≤ 1 := by omega
    have : L * m ≤ L * 1 := Nat.mul_le_mul_left L this
    simp only [id] at h1
    omega
  refine ⟨L, m, by rw [hm]; ring, hm2, ?_⟩
  have : L * (2 * m) ≤ L * (L + 1) := by
    calc L * (2 * m) = 2 * n := by rw [hm]; ring
      _ ≤ L * (L + 1) := hg
  exact Nat.le_of_mul_le_mul_left this hL0

end OMA.S_oeis_a371737.Pf

open OMA.S_oeis_a371737 OMA.S_oeis_a371737.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a371737.main := by
  classical
  intro n hn
  have hA : a n = 0 ↔ ¬ Q n := by
    unfold a
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · rintro h ⟨d, m, hnm, hm, hdm⟩
      obtain ⟨y, hys, hyq, _, _, _, hyb⟩ := construct d m hm hdm
      apply h (x := y) _ hyq
      unfold strictPartitions
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx => ?_, by rw [hys, hnm]⟩
      have := hyb x hx
      have : d ≤ n := by rw [hnm]; exact Nat.le_mul_of_pos_left d (by omega)
      rw [Finset.mem_Icc]; omega
    · intro hQ y hy hq
      exact hQ (nec1 n hn y hy hq)
  have hB : InA327782 n ↔ ¬ Q n := by
    constructor
    · rintro ⟨_, h⟩ ⟨d, m, hnm, hm, hdm⟩
      obtain ⟨y, hys, _, hd, h1, hd1, hyb⟩ := construct d m hm hdm
      apply h
      refine ⟨y, ?_, fun x hx => (hyb x hx).1, by rw [hys, hnm], d, hd,
        fun x hx => (hyb x hx).2, ⟨m, by rw [hnm]; ring⟩⟩
      exact Finset.one_lt_card.2 ⟨d, hd, 1, h1, hd1⟩
    · intro hQ
      refine ⟨hn, ?_⟩
      rintro ⟨T, h2, hpos, hsum, L, hL, hmax, hdvd⟩
      exact hQ (nec2 n T h2 hpos hsum L hL hmax hdvd)
  rw [hA, hB]
