import OMAStatements.S_oeis_a124197

namespace OMA.A124197
open Finset OMA.S_oeis_a124197

def G (m : ℕ) : Finset (Finset ℕ) := (Icc 1 m).powerset.filter Good
def Bs (m : ℕ) : Finset (Finset ℕ) := (G m).filter (fun S => m ∈ S)
def Cs (m : ℕ) : Finset (Finset ℕ) := (G m).filter (fun S => 1 ∈ S ∧ m ∈ S)

lemma a_succ (m : ℕ) : a (m + 1) = a m + (Bs (m + 1)).card := by
  have h := card_filter_add_card_filter_not (s := G (m + 1)) (p := fun S => m + 1 ∈ S)
  have e : (G (m + 1)).filter (fun S => ¬ m + 1 ∈ S) = G m := by
    ext S
    simp only [G, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hS, hg⟩, hn⟩
      refine ⟨fun x hx => ?_, hg⟩
      have := hS hx; simp only [mem_Icc] at this ⊢
      refine ⟨this.1, ?_⟩
      rcases Nat.lt_or_ge x (m + 1) with h1 | h1
      · omega
      · exact absurd (show x = m + 1 by omega ▸ hx) hn
    · rintro ⟨hS, hg⟩
      refine ⟨⟨fun x hx => ?_, hg⟩, fun hn => ?_⟩
      · have := hS hx; simp only [mem_Icc] at this ⊢; omega
      · have := hS hn; simp at this
  unfold a; rw [← G, ← G, ← h, e, Bs]; ring

lemma good_shift_up {S : Finset ℕ} (h : Good S) : Good (S.image (· + 1)) := by
  intro x hx y hy hxy he
  simp only [mem_image] at hx hy ⊢
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  have he' : Even (x' + y') := by
    rw [Nat.even_iff] at he ⊢; omega
  refine ⟨(x' + y') / 2, h x' hx' y' hy' (by omega) he', ?_⟩
  omega

lemma good_shift_down {S : Finset ℕ} (h : Good S) (h2 : ∀ x ∈ S, 2 ≤ x) :
    Good (S.image (· - 1)) := by
  intro x hx y hy hxy he
  simp only [mem_image] at hx hy ⊢
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  have h1 := h2 x' hx'; have h3 := h2 y' hy'
  have he' : Even (x' + y') := by
    rw [Nat.even_iff] at he ⊢; omega
  refine ⟨(x' + y') / 2, h x' hx' y' hy' (by omega) he', ?_⟩
  omega

lemma B_succ (k : ℕ) : (Bs (k + 1)).card = (Bs k).card + (Cs (k + 1)).card := by
  have h := card_filter_add_card_filter_not (s := Bs (k + 1)) (p := fun S => 1 ∈ S)
  have e1 : (Bs (k + 1)).filter (fun S => 1 ∈ S) = Cs (k + 1) := by
    ext S; simp only [Bs, Cs, mem_filter]; tauto
  have e2 : ((Bs (k + 1)).filter (fun S => ¬ 1 ∈ S)).card = (Bs k).card := by
    symm
    refine card_nbij' (fun S => S.image (· + 1)) (fun S => S.image (· - 1)) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Bs, G, mem_filter, mem_powerset, coe_filter, Set.mem_setOf_eq] at hS ⊢
      obtain ⟨⟨hsub, hg⟩, hk⟩ := hS
      refine ⟨⟨⟨fun x hx => ?_, good_shift_up hg⟩, ?_⟩, ?_⟩
      · simp only [mem_image] at hx
        obtain ⟨x', hx', rfl⟩ := hx
        have := hsub hx'; simp only [mem_Icc] at this ⊢; omega
      · exact mem_image.mpr ⟨k, hk, rfl⟩
      · intro h1
        obtain ⟨x', hx', h⟩ := mem_image.mp h1
        have := hsub hx'; simp only [mem_Icc] at this; omega
    · intro S hS
      simp only [Bs, G, mem_filter, mem_powerset, coe_filter, Set.mem_setOf_eq] at hS ⊢
      obtain ⟨⟨⟨hsub, hg⟩, hk⟩, h1⟩ := hS
      have h2 : ∀ x ∈ S, 2 ≤ x := by
        intro x hx
        have := hsub hx; simp only [mem_Icc] at this
        have : x ≠ 1 := fun h => h1 (h ▸ hx)
        omega
      refine ⟨⟨fun x hx => ?_, good_shift_down hg h2⟩, ?_⟩
      · simp only [mem_image] at hx
        obtain ⟨x', hx', rfl⟩ := hx
        have := hsub hx'; have := h2 x' hx'; simp only [mem_Icc] at *; omega
      · exact mem_image.mpr ⟨k + 1, hk, rfl⟩
    · intro S _
      simp only [Finset.image_image]
      rw [show ((· - 1) ∘ (· + 1) : ℕ → ℕ) = id by funext x; simp, image_id]
    · intro S hS
      simp only [Bs, G, mem_filter, mem_powerset, coe_filter, Set.mem_setOf_eq] at hS
      obtain ⟨⟨⟨hsub, -⟩, -⟩, h1⟩ := hS
      simp only [Finset.image_image]
      conv_rhs => rw [← image_id (s := S)]
      apply image_congr
      intro x hx
      have := hsub hx; simp only [mem_Icc] at this
      have : x ≠ 1 := fun h => h1 (h ▸ hx)
      simp only [Function.comp, id]; omega
  rw [← h, e1, e2]; ring


/-- The arithmetic progression 1, 1 + d, ..., 1 + (m/d) d. -/
def AP (m d : ℕ) : Finset ℕ := (range (m / d + 1)).image (fun i => 1 + i * d)

lemma even_iff' (n : ℕ) : Even n ↔ n % 2 = 0 := Nat.even_iff

/-- Structure: a good set containing 1 and m+1 inside [1, m+1] is an AP with odd difference. -/
lemma structure_good {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hsub : S ⊆ Icc 1 (m + 1))
    (hg : Good S) (h1 : 1 ∈ S) (hm1 : m + 1 ∈ S) :
    ∃ d, d ∣ m ∧ Odd d ∧ S = AP m d := by
  have hge : ∀ x ∈ S, 1 ≤ x ∧ x ≤ m + 1 := fun x hx => by
    have := hsub hx; simpa only [mem_Icc] using this
  have hne : (S.erase 1).Nonempty := ⟨m + 1, mem_erase.mpr ⟨by omega, hm1⟩⟩
  set s2 := (S.erase 1).min' hne with hs2
  have hs2mem : s2 ∈ S.erase 1 := min'_mem _ _
  have hs2S : s2 ∈ S := (mem_erase.mp hs2mem).2
  have hs2ne : s2 ≠ 1 := (mem_erase.mp hs2mem).1
  have hs2ge := (hge s2 hs2S).1
  have hs2min : ∀ y ∈ S, 1 < y → s2 ≤ y := fun y hy hy1 =>
    min'_le _ _ (mem_erase.mpr ⟨by omega, hy⟩)
  set d := s2 - 1 with hd
  have hd1 : 1 ≤ d := by omega
  -- d is odd
  have hdodd : d % 2 = 1 := by
    by_contra hc
    have he : Even (1 + s2) := by rw [even_iff']; omega
    have := hg 1 h1 s2 hs2S (by omega) he
    have := hs2min _ this (by omega)
    omega
  -- the inductive "next element" lemma
  have key : ∀ k : ℕ, (∃ z ∈ S, 1 + k * d < z) →
      1 + k * d ∈ S ∧ 1 + (k + 1) * d ∈ S ∧ ∀ y ∈ S, 1 + k * d < y → 1 + (k + 1) * d ≤ y := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [zero_mul, add_zero, zero_add, one_mul]
      refine ⟨h1, by rw [show 1 + d = s2 by omega]; exact hs2S, fun y hy hy1 => ?_⟩
      have := hs2min y hy hy1; omega
    | succ k ih =>
      rintro ⟨z, hz, hzk⟩
      have hexp : (k + 1 + 1) * d = (k + 1) * d + d := by ring
      have hexp2 : (k + 1) * d = k * d + d := by ring
      obtain ⟨ha, hb, hab⟩ := ih ⟨z, hz, by rw [hexp2] at hzk; omega⟩
      refine ⟨hb, ?_⟩
      -- c' = min of elements above b
      have hne2 : (S.filter (fun y => 1 + (k + 1) * d < y)).Nonempty := ⟨z, mem_filter.mpr ⟨hz, hzk⟩⟩
      set c := (S.filter (fun y => 1 + (k + 1) * d < y)).min' hne2 with hc
      have hcmem := mem_filter.mp (min'_mem _ hne2)
      have hcmin : ∀ y ∈ S, 1 + (k + 1) * d < y → c ≤ y := fun y hy hyb =>
        min'_le _ _ (mem_filter.mpr ⟨hy, hyb⟩)
      rw [← hc] at hcmem
      obtain ⟨hcS, hcb⟩ := hcmem
      rw [hexp2] at hab hcb hcmin hb ⊢
      rw [hexp]; rw [hexp2]
      generalize k * d = t at *
      -- b + c is odd
      have hbc : (1 + t + d + c) % 2 = 1 := by
        by_contra hcon
        have he : Even (1 + (t + d) + c) := by rw [even_iff']; omega
        have hmid := hg _ hb c hcS hcb he
        have h1' := hcmin _ hmid
        omega
      -- a + c is even, so its average is b
      have he : Even (1 + t + c) := by rw [even_iff']; omega
      have hmid := hg _ ha c hcS (by omega) he
      have hw : (1 + t + c) / 2 = 1 + t + d := by
        by_contra hne3
        rcases Nat.lt_or_gt_of_ne hne3 with hl | hl
        · have := hab _ hmid (by omega); omega
        · have := hcmin _ hmid (by omega); omega
      have hceq : c = 1 + t + d + d := by omega
      refine ⟨by rw [show 1 + (t + d + d) = c by omega]; exact hcS, fun y hy hyb => ?_⟩
      have := hcmin y hy hyb; omega
  -- every element is 1 + i d
  have hA : ∀ y ∈ S, ∃ i, y = 1 + i * d := by
    intro y hy
    have hy1 := (hge y hy).1
    refine ⟨(y - 1) / d, ?_⟩
    have hdm := Nat.div_add_mod (y - 1) d
    have hml := Nat.mod_lt (y - 1) (show 0 < d by omega)
    have hcomm : (y - 1) / d * d = d * ((y - 1) / d) := mul_comm _ _
    by_contra hne4
    have hlt : 1 + (y - 1) / d * d < y := by omega
    obtain ⟨-, -, hnext⟩ := key ((y - 1) / d) ⟨y, hy, hlt⟩
    have := hnext y hy hlt
    have hexp : ((y - 1) / d + 1) * d = (y - 1) / d * d + d := by ring
    rw [hexp] at this
    omega
  obtain ⟨K, hK⟩ := hA (m + 1) hm1
  have hKm : m = K * d := by omega
  have hdvd : d ∣ m := ⟨K, by rw [hKm, mul_comm]⟩
  have hdiv : m / d = K := by rw [hKm, Nat.mul_div_cancel _ (by omega)]
  refine ⟨d, hdvd, Nat.odd_iff.mpr hdodd, ?_⟩
  ext y
  simp only [AP, mem_image, mem_range, hdiv]
  constructor
  · intro hy
    obtain ⟨i, rfl⟩ := hA y hy
    refine ⟨i, ?_, rfl⟩
    have := (hge _ hy).2
    have : i * d ≤ K * d := by omega
    have := Nat.le_of_mul_le_mul_right this (by omega : 0 < d)
    omega
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_or_ge i K with hiK | hiK
    · have hlt : 1 + i * d < m + 1 := by
        have : i * d < K * d := Nat.mul_lt_mul_of_pos_right hiK (by omega)
        omega
      exact (key i ⟨m + 1, hm1, hlt⟩).1
    · have : i = K := by omega
      subst this; rw [show 1 + i * d = m + 1 by omega]; exact hm1


lemma AP_mem_Cs {m d : ℕ} (hm : 1 ≤ m) (hdvd : d ∣ m) (hodd : Odd d) :
    AP m d ∈ Cs (m + 1) := by
  have hd0 : 0 < d := hodd.pos
  obtain ⟨K, hK⟩ := hdvd
  have hdiv : m / d = K := by rw [hK, Nat.mul_div_cancel_left _ hd0]
  have hdo : d % 2 = 1 := Nat.odd_iff.mp hodd
  simp only [Cs, G, mem_filter, mem_powerset, AP, hdiv]
  refine ⟨⟨fun x hx => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    have : i * d ≤ K * d := Nat.mul_le_mul_right _ (by omega)
    rw [mem_Icc]; constructor
    · omega
    · rw [hK]; nlinarith
  · intro x hx y hy hxy he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    rw [mem_range] at hi hj
    have hij : i < j := by
      by_contra h; push_neg at h
      have : j * d ≤ i * d := Nat.mul_le_mul_right _ h
      omega
    have hsum : 1 + i * d + (1 + j * d) = 2 + (i + j) * d := by ring
    rw [hsum] at he ⊢
    have heven : Even (i + j) := by
      have h2 : Even ((i + j) * d) := by
        rw [even_iff'] at he ⊢; omega
      rcases Nat.even_mul.mp h2 with h | h
      · exact h
      · exact absurd (Nat.odd_iff.mpr hdo) (Nat.not_odd_iff_even.mpr h)
    obtain ⟨t, ht⟩ := heven
    rw [mem_image]
    refine ⟨t, by rw [mem_range]; omega, ?_⟩
    rw [ht, show 2 + (t + t) * d = 2 * (1 + t * d) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  · exact mem_image.mpr ⟨0, by simp, by simp⟩
  · refine mem_image.mpr ⟨K, by simp, ?_⟩
    rw [hK, mul_comm]; ring

lemma AP_inj {m : ℕ} (hm : 1 ≤ m) {d d' : ℕ} (hd : d ∣ m) (hd' : d' ∣ m) (h0 : 0 < d) (h0' : 0 < d')
    (h : AP m d = AP m d') : d = d' := by
  have mem1 : ∀ {e e' : ℕ}, e ∣ m → 0 < e → 0 < e' → AP m e = AP m e' → ∃ i, e = i * e' := by
    intro e e' he he0 he0' hee
    have : 1 + 1 * e ∈ AP m e := by
      simp only [AP, mem_image, mem_range]
      refine ⟨1, ?_, rfl⟩
      have := Nat.div_pos (Nat.le_of_dvd (by omega) he) he0
      omega
    rw [hee] at this
    simp only [AP, mem_image, mem_range] at this
    obtain ⟨i, -, hi⟩ := this
    exact ⟨i, by omega⟩
  obtain ⟨i, hi⟩ := mem1 hd h0 h0' h
  obtain ⟨j, hj⟩ := mem1 hd' h0' h0 h.symm
  have : d = (i * j) * d := by rw [mul_assoc, ← hj, ← hi]
  have hij : i * j = 1 := by
    have := Nat.eq_of_mul_eq_mul_right h0 (show 1 * d = (i * j) * d by omega)
    omega
  have : j = 1 := Nat.eq_one_of_mul_eq_one_left hij
  subst this; omega

lemma Cs_card {m : ℕ} (hm : 1 ≤ m) : (Cs (m + 1)).card = a001227 m := by
  have e : Cs (m + 1) = (m.divisors.filter Odd).image (AP m) := by
    ext S
    rw [mem_image]
    constructor
    · intro hS
      simp only [Cs, G, mem_filter, mem_powerset] at hS
      obtain ⟨⟨hsub, hg⟩, h1, hm1⟩ := hS
      obtain ⟨d, hdvd, hodd, rfl⟩ := structure_good hm hsub hg h1 hm1
      exact ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hodd⟩, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨hd1, hodd⟩ := mem_filter.mp hd
      exact AP_mem_Cs hm (Nat.dvd_of_mem_divisors hd1) hodd
  rw [e, card_image_of_injOn, a001227]
  intro d hd d' hd' h
  obtain ⟨hd1, hodd⟩ := mem_filter.mp hd
  obtain ⟨hd1', hodd'⟩ := mem_filter.mp hd'
  exact AP_inj hm (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd1') hodd.pos hodd'.pos h

theorem sol : type_of% @OMA.S_oeis_a124197.main := by
  intro n
  have h1 := a_succ (n + 1)
  have h2 := a_succ n
  have h3 := B_succ (n + 1)
  have h4 := Cs_card (m := n + 1) (by omega)
  rw [h1, h2, h3, h4]
  push_cast
  ring

end OMA.A124197

theorem OMA.solution : type_of% @OMA.S_oeis_a124197.main := OMA.A124197.sol
