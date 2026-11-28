import OMAStatements.S_oeis_a174905

namespace OMA.P174905
open OMA.S_oeis_a174905

/-! ## splitBy counting -/

lemma sb_merge (r : ℕ → ℕ → Bool) (a : ℕ) (l G : List ℕ) (T : List (List ℕ))
    (hGT : l.splitBy r = G :: T) (b : ℕ) (hb : l.head? = some b) (hr : r a b = true) :
    (a :: l).splitBy r = (a :: G) :: T := by
  have hl : l ≠ [] := by rintro rfl; simp at hb
  have hGmem : G ∈ l.splitBy r := by rw [hGT]; simp
  have hGne : G ≠ [] := List.ne_nil_of_mem_splitBy hGmem
  have hGhead : G.head hGne = b := by
    have := List.head_head_splitBy r hl
    simp only [hGT, List.head_cons] at this
    rw [this]
    cases l with
    | nil => exact absurd rfl hl
    | cons x l => simpa using hb
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := List.flatten_splitBy r l
    rw [hGT] at this
    simp [← this]
  · have := List.nil_notMem_splitBy r l
    rw [hGT] at this
    simp only [List.mem_cons, not_or] at this ⊢
    exact ⟨by simp, this.2⟩
  · intro m hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · have hc := List.isChain_of_mem_splitBy hGmem
      cases G with
      | nil => exact absurd rfl hGne
      | cons g G' =>
        simp only [List.head_cons] at hGhead
        subst hGhead
        exact List.IsChain.cons hc (by simpa using hr)
    · exact List.isChain_of_mem_splitBy (by rw [hGT]; simp [hm])
  · have hc := List.isChain_getLast_head_splitBy r l
    rw [hGT] at hc
    cases T with
    | nil => simp
    | cons T1 T' =>
      rw [List.isChain_cons_cons] at hc ⊢
      refine ⟨?_, hc.2⟩
      obtain ⟨_, hb, h⟩ := hc.1
      refine ⟨by simp, hb, ?_⟩
      rwa [List.getLast_cons hGne]

def brk (r : ℕ → ℕ → Bool) : List ℕ → ℕ
  | a :: b :: l => (if r a b then 0 else 1) + brk r (b :: l)
  | _ => 0

lemma sb_len (r : ℕ → ℕ → Bool) (l : List ℕ) (a : ℕ) :
    ((a :: l).splitBy r).length = brk r (a :: l) + 1 := by
  induction l generalizing a with
  | nil => simp [List.splitBy, List.splitBy.loop, brk]
  | cons b l ih =>
    have hS : (b :: l).splitBy r ≠ [] := by simp
    obtain ⟨G, T, hGT⟩ : ∃ G T, (b :: l).splitBy r = G :: T := by
      cases h : (b :: l).splitBy r with
      | nil => exact absurd h hS
      | cons G T => exact ⟨G, T, rfl⟩
    have ih' := ih b
    rw [hGT] at ih'
    by_cases hr : r a b = true
    · rw [sb_merge r a (b :: l) G T hGT b rfl hr]
      simp only [brk, hr, if_true, zero_add]
      simpa using ih'
    · have : (a :: b :: l).splitBy r = [a].splitBy r ++ (b :: l).splitBy r :=
        List.splitBy_append_cons (l := [a]) (a := b) l (by simpa using hr)
      rw [this, hGT]
      simp only [brk, hr, if_false, Bool.false_eq_true]
      have h1 : [a].splitBy r = [[a]] := List.splitBy_of_isChain (by simp) (by simp)
      rw [h1]; simp at ih' ⊢; omega

/-- Breaks of a strictly increasing list, as a count of elements. -/
def Q (L : List ℕ) (x : ℕ) : Prop := (∃ y ∈ L, x < y) ∧ ∀ z ∈ L, x < z → 2 * x < z

instance (L : List ℕ) (x : ℕ) : Decidable (Q L x) := by unfold Q; infer_instance

lemma brk_eq (L : List ℕ) (hL : L.Pairwise (· < ·)) :
    brk (fun d e => decide (e ≤ 2 * d)) L = L.countP (fun x => decide (Q L x)) := by
  induction L with
  | nil => simp [brk]
  | cons a l ih =>
    have hl := (List.pairwise_cons.1 hL).2
    have ha := (List.pairwise_cons.1 hL).1
    have ih' := ih hl
    rw [List.countP_cons]
    have hc : l.countP (fun x => decide (Q (a :: l) x)) = l.countP (fun x => decide (Q l x)) := by
      apply List.countP_congr
      intro x hx
      have hax := ha x hx
      rw [decide_eq_true_iff, decide_eq_true_iff]
      simp only [Q, List.mem_cons, exists_eq_or_imp, forall_eq_or_imp]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1.resolve_left (by omega), h2.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, fun h => absurd h (by omega), h2⟩
    rw [hc, ← ih']
    cases l with
    | nil => simp [brk, Q]
    | cons b l' =>
      simp only [brk]
      have hab := ha b (by simp)
      have hb2 : ∀ z ∈ l', b < z := (List.pairwise_cons.1 hl).1
      have hQa : Q (a :: b :: l') a ↔ 2 * a < b := by
        simp only [Q, List.mem_cons]
        constructor
        · rintro ⟨_, h⟩; exact h b (Or.inr (Or.inl rfl)) hab
        · intro h
          refine ⟨⟨b, Or.inr (Or.inl rfl), hab⟩, ?_⟩
          rintro z (rfl | rfl | hz) hz'
          · omega
          · exact h
          · have := hb2 z hz; omega
      by_cases h : 2 * a < b
      · have : ¬ b ≤ 2 * a := by omega
        simp [this, hQa.2 h]; ring
      · have : b ≤ 2 * a := by omega
        have hq : ¬ Q (a :: b :: l') a := fun hq => h (hQa.1 hq)
        simp [this, hq]


/-! ## Divisors -/

def QD (m x : ℕ) : Prop := (∃ y ∈ m.divisors, x < y) ∧ ∀ z ∈ m.divisors, x < z → 2 * x < z

instance (m x : ℕ) : Decidable (QD m x) := by unfold QD; infer_instance

def Gp (m : ℕ) : Finset ℕ := m.divisors.filter (QD m)

lemma tdc (m : ℕ) (hm : 1 ≤ m) : twoDenseCount m = (Gp m).card + 1 := by
  unfold twoDenseCount
  set L := m.divisors.sort (· ≤ ·) with hLdef
  have hmem : ∀ x, x ∈ L ↔ x ∈ m.divisors := fun x => Finset.mem_sort _
  have hpw : L.Pairwise (· < ·) := by
    have := Finset.sortedLT_sort m.divisors
    exact this.pairwise
  have h1 : 1 ∈ L := (hmem 1).2 (by simp; omega)
  obtain ⟨a, l, hal⟩ : ∃ a l, L = a :: l := by
    cases h : L with
    | nil => rw [h] at h1; simp at h1
    | cons a l => exact ⟨a, l, rfl⟩
  rw [hal, sb_len, ← hal, brk_eq L hpw]
  congr 1
  have hc : L.countP (fun x => decide (Q L x)) = L.countP (fun x => decide (QD m x)) := by
    apply List.countP_congr
    intro x _
    rw [decide_eq_true_iff, decide_eq_true_iff]
    simp only [Q, QD, hmem]
  rw [hc, ← Multiset.coe_countP, hLdef, Finset.sort_eq, Multiset.countP_eq_card_filter]
  rfl

def F (m : ℕ) : Finset ℕ := m.divisors.filter (fun x => ¬ 2 * x ∣ m)

lemma F_card (m : ℕ) (hm : 1 ≤ m) : (F m).card = oddDivisorCount m := by
  unfold F oddDivisorCount
  apply Finset.card_nbij' (fun x => m / x) (fun u => m / u)
  · intro x hx
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨⟨hxm, _⟩, h2⟩ := hx
    refine ⟨⟨Nat.div_dvd_of_dvd hxm, by omega⟩, ?_⟩
    rw [Nat.odd_iff]
    by_contra hne
    have hev : 2 ∣ m / x := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨c, hc⟩ := hev
    apply h2
    refine ⟨c, ?_⟩
    have := Nat.div_mul_cancel hxm
    rw [hc] at this
    linarith
  · intro u hu
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hu ⊢
    obtain ⟨⟨hum, _⟩, hodd⟩ := hu
    refine ⟨⟨Nat.div_dvd_of_dvd hum, by omega⟩, ?_⟩
    rintro ⟨c, hc⟩
    have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hum (by omega)
    have h1 := Nat.div_mul_cancel hum
    have hq : 0 < m / u := Nat.div_pos (Nat.le_of_dvd (by omega) hum) hu0
    have : u = 2 * c := by
      have e : m / u * u = m / u * (2 * c) := by rw [h1]; nlinarith [hc]
      exact Nat.eq_of_mul_eq_mul_left hq e
    rw [this] at hodd
    exact (Nat.not_even_iff_odd.2 hodd) (even_two_mul c)
  · intro x hx
    simp only [Finset.coe_filter, Nat.mem_divisors] at hx
    exact Nat.div_div_self hx.1.1 (by omega)
  · intro u hu
    simp only [Finset.coe_filter, Nat.mem_divisors] at hu
    exact Nat.div_div_self hu.1.1 (by omega)

lemma Gp_sub (m : ℕ) (hm : 1 ≤ m) : Gp m ⊆ (F m).erase m := by
  intro x hx
  simp only [Gp, Finset.mem_filter, QD] at hx
  obtain ⟨hxd, ⟨y, hy, hxy⟩, h⟩ := hx
  have hym := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hy)
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hxd
  refine Finset.mem_erase.2 ⟨by omega, Finset.mem_filter.2 ⟨hxd, fun h2 => ?_⟩⟩
  have := h (2 * x) (by simp [h2]; omega) (by omega)
  omega

lemma m_mem_F (m : ℕ) (hm : 1 ≤ m) : m ∈ F m := by
  refine Finset.mem_filter.2 ⟨by simp; omega, fun h => ?_⟩
  have := Nat.le_of_dvd (by omega) h; omega

lemma noPair_sup (m : ℕ) (hm : 1 ≤ m) (hn : NoPair m) : (F m).erase m ⊆ Gp m := by
  intro x hx
  simp only [Finset.mem_erase, F, Finset.mem_filter] at hx
  obtain ⟨hxm, hxd, h2⟩ := hx
  have hxle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hxd)
  refine Finset.mem_filter.2 ⟨hxd, ⟨m, by simp; omega, by omega⟩, fun z hz hxz => ?_⟩
  by_contra hlt
  rcases Nat.lt_or_ge z (2 * x) with h | h
  · exact hn ⟨x, z, Nat.dvd_of_mem_divisors hxd, Nat.dvd_of_mem_divisors hz, hxz, h⟩
  · have : z = 2 * x := by omega
    subst this; exact h2 (Nat.dvd_of_mem_divisors hz)

lemma pair_bad (m : ℕ) (hm : 1 ≤ m) (hG : (F m).erase m ⊆ Gp m) :
    ∀ k x y, m - x = k → x ∣ m → y ∣ m → x < y → y < 2 * x → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x y hk hx hy hxy hy2
  have hym := Nat.le_of_dvd (by omega) hy
  -- a "non-doubling" smaller element gives a contradiction
  have key : ∀ u v, u ∣ m → v ∣ m → u < v → v ≤ 2 * u → ¬ 2 * u ∣ m → False := by
    intro u v hu hv huv hv2 h2
    have hvm := Nat.le_of_dvd (by omega) hv
    have : u ∈ (F m).erase m :=
      Finset.mem_erase.2 ⟨by omega, Finset.mem_filter.2 ⟨by simp [hu]; omega, h2⟩⟩
    have := hG this
    simp only [Gp, Finset.mem_filter, QD] at this
    have := this.2.2 v (by simp [hv]; omega) huv
    omega
  by_cases h2x : 2 * x ∣ m
  · by_cases h2y : 2 * y ∣ m
    · have h2xm := Nat.le_of_dvd (by omega) h2x
      have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx (by omega)
      exact ih (m - 2 * x) (by omega) (2 * x) (2 * y) rfl h2x h2y (by omega) (by omega)
    · exact key y (2 * x) hy h2x (by omega) (by omega) h2y
  · exact key x y hx hy hxy (by omega) h2x

theorem final (m : ℕ) (hm : 1 ≤ m) : NoPair m ↔ oddDivisorCount m = twoDenseCount m := by
  rw [tdc m hm, ← F_card m hm]
  have hcard := Finset.card_erase_add_one (m_mem_F m hm)
  have hsub := Gp_sub m hm
  constructor
  · intro hn
    have := Finset.Subset.antisymm hsub (noPair_sup m hm hn)
    rw [← hcard, this]
  · intro heq
    have hcl : (Gp m).card = ((F m).erase m).card := by omega
    have hEq : Gp m = (F m).erase m := Finset.eq_of_subset_of_card_le hsub (by omega)
    rintro ⟨d, e, hd, he, hde, he2⟩
    exact pair_bad m hm (by rw [hEq]) (m - d) d e rfl hd he hde he2

end OMA.P174905

open OMA.P174905 OMA.S_oeis_a174905 in
theorem OMA.solution : type_of% @OMA.S_oeis_a174905.main := fun m hm => final m hm
