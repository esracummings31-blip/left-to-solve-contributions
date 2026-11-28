import OMAStatements.S_oeis_a239657

namespace OMA.P239657
open OMA.S_oeis_a239657

abbrev r2 : ℕ → ℕ → Bool := fun d e => decide (e ≤ 2 * d)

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


lemma sb_break (r : ℕ → ℕ → Bool) (a b : ℕ) (l : List ℕ) (hr : r a b = false) :
    (a :: b :: l).splitBy r = [a] :: (b :: l).splitBy r := by
  have : (a :: b :: l).splitBy r = [a].splitBy r ++ (b :: l).splitBy r :=
    List.splitBy_append_cons (l := [a]) (a := b) l (by simpa using hr)
  rw [this]
  have h1 : [a].splitBy r = [[a]] := List.splitBy_of_isChain (by simp) (by simp)
  rw [h1]; rfl

lemma same_block (L : List ℕ) (hL : L.Pairwise (· < ·)) :
    ∀ B ∈ L.splitBy r2, ∀ x ∈ B, ∀ y ∈ L, x ≤ 2 * y → y ≤ 2 * x → y ∈ B := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have hl := (List.pairwise_cons.1 hL).2
    have ha := (List.pairwise_cons.1 hL).1
    have ih' := ih hl
    cases l with
    | nil =>
      intro B hB x hx y hy _ _
      have : [a].splitBy r2 = [[a]] := List.splitBy_of_isChain (by simp) (by simp)
      rw [this] at hB; simp at hB hy; subst hB; simp at hx; simp [hx, hy]
    | cons b l' =>
      have hab := ha b (by simp)
      have hbl : ∀ z ∈ b :: l', b ≤ z := by
        intro z hz; simp at hz; rcases hz with rfl | hz
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.1 hl).1 z hz)
      have hnd : (b :: l').Nodup := hl.imp (fun h => ne_of_lt h)
      have hS : (b :: l').splitBy r2 ≠ [] := by simp
      obtain ⟨G, T, hGT⟩ : ∃ G T, (b :: l').splitBy r2 = G :: T := by
        cases h : (b :: l').splitBy r2 with
        | nil => exact absurd h hS
        | cons G T => exact ⟨G, T, rfl⟩
      have hbG : b ∈ G := by
        have hne : (b :: l') ≠ [] := by simp
        have := List.head_head_splitBy r2 hne
        simp only [hGT, List.head_cons] at this
        have hGne : G ≠ [] := List.ne_nil_of_mem_splitBy (by rw [hGT]; simp)
        rw [← this]; exact List.head_mem hGne
      have hdisj : ∀ B ∈ T, ∀ z ∈ B, z ∉ G := by
        intro B hB z hzB hzG
        have hfl := List.flatten_splitBy r2 (b :: l')
        rw [hGT] at hfl
        have hnd2 : (G :: T).flatten.Nodup := by rw [hfl]; exact hnd
        rw [List.flatten_cons, List.nodup_append] at hnd2
        exact hnd2.2.2 z hzG z (List.mem_flatten.2 ⟨B, hB, hzB⟩) rfl
      by_cases hr : r2 a b = true
      · rw [sb_merge r2 a (b :: l') G T hGT b rfl hr]
        intro B hB x hx y hy h1 h2
        simp only [List.mem_cons] at hB
        rcases hB with rfl | hB
        · rw [List.mem_cons] at hx hy ⊢
          rcases hx with rfl | hx
          · rcases hy with rfl | hy
            · left; rfl
            · right
              have hyl : y ∈ b :: l' := hy
              have := hbl y hyl
              exact ih' G (by rw [hGT]; simp) b hbG y hyl (by omega) (by omega)
          · rcases hy with rfl | hy
            · left; rfl
            · right; exact ih' G (by rw [hGT]; simp) x hx y hy h1 h2
        · have hxl : x ∈ b :: l' := by
            rw [← List.flatten_splitBy r2 (b :: l'), hGT]
            exact List.mem_flatten.2 ⟨B, by simp [hB], hx⟩
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exfalso
            have hbx := hbl x hxl
            have hb2 : b ≤ 2 * y := by
              simp [r2] at hr; omega
            have := ih' G (by rw [hGT]; simp) b hbG x hxl (by omega) (by omega)
            exact hdisj B hB x hx this
          · exact ih' B (by rw [hGT]; simp [hB]) x hx y hy h1 h2
      · have hr' : r2 a b = false := by simpa using hr
        rw [sb_break r2 a b l' hr']
        have hgap : 2 * a < b := by simp [r2] at hr'; omega
        intro B hB x hx y hy h1 h2
        simp only [List.mem_cons] at hB
        rcases hB with rfl | hB
        · simp at hx; subst hx
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · simp
          · have := hbl y hy; omega
        · have hxl : x ∈ b :: l' := by
            rw [← List.flatten_splitBy r2 (b :: l')]; exact List.mem_flatten.2 ⟨B, hB, hx⟩
          rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · have := hbl x hxl; omega
          · exact ih' B hB x hx y hy h1 h2



lemma pred_in (e : ℕ) : ∀ (h : ℕ) (t : List ℕ), (h :: t).IsChain (fun x y => r2 x y = true) →
    (h :: t).Pairwise (· < ·) → e ∈ t → ∃ p ∈ h :: t, p < e ∧ e ≤ 2 * p := by
  intro h t
  induction t generalizing h with
  | nil => simp
  | cons b t ih =>
    intro hc hp he
    rw [List.isChain_cons_cons] at hc
    have hhb : h < b := (List.pairwise_cons.1 hp).1 b (by simp)
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨h, by simp, hhb, by simpa [r2] using hc.1⟩
    · obtain ⟨p, hp', h1, h2⟩ := ih b hc.2 (List.pairwise_cons.1 hp).2 he
      exact ⟨p, List.mem_cons_of_mem _ hp', h1, h2⟩

theorem blocks_len (n : ℕ) (hn : 1 ≤ n) :
    (blocks n).length =
      (n.divisors.filter (fun e => Odd e ∧ ¬ ∃ j ∈ n.divisors, j < e ∧ e < 2 * j)).card := by
  set L := n.divisors.sort (· ≤ ·) with hLdef
  have hbl : blocks n = L.splitBy r2 := rfl
  have hpw : L.Pairwise (· < ·) := (Finset.sortedLT_sort n.divisors).pairwise
  have hmemL : ∀ x, x ∈ L ↔ x ∈ n.divisors := fun x => Finset.mem_sort _
  have hfl : (L.splitBy r2).flatten = L := List.flatten_splitBy r2 L
  have hpf : (L.splitBy r2).flatten.Pairwise (· < ·) := by rw [hfl]; exact hpw
  rw [List.pairwise_flatten] at hpf
  obtain ⟨hpB, hpBB⟩ := hpf
  have hBL : ∀ B ∈ L.splitBy r2, ∀ x ∈ B, x ∈ L := fun B hB x hx => by
    rw [← hfl]; exact List.mem_flatten.2 ⟨B, hB, hx⟩
  have close : ∀ B ∈ L.splitBy r2, ∀ x ∈ B, ∀ y, y ∣ n → x ≤ 2 * y → y ≤ 2 * x → y ∈ B :=
    fun B hB x hx y hy h1 h2 =>
      same_block L hpw B hB x hx y ((hmemL y).2 (by simp [hy]; omega)) h1 h2
  set H := (L.splitBy r2).map (fun B => B.headD 0) with hH
  have hHpw : H.Pairwise (· < ·) := by
    rw [hH, List.pairwise_map]
    refine hpBB.imp_of_mem (fun {B1 B2} h1 h2 h => ?_)
    have n1 := List.ne_nil_of_mem_splitBy h1
    have n2 := List.ne_nil_of_mem_splitBy h2
    obtain ⟨a1, t1, rfl⟩ := List.exists_cons_of_ne_nil n1
    obtain ⟨a2, t2, rfl⟩ := List.exists_cons_of_ne_nil n2
    simpa using h a1 (by simp) a2 (by simp)
  set row := (n.divisors.filter (fun e => Odd e ∧ ¬ ∃ j ∈ n.divisors, j < e ∧ e < 2 * j)).sort
    (· ≤ ·) with hrowdef
  have hrow : row.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hmemrow : ∀ x, x ∈ row ↔
      x ∈ n.divisors ∧ Odd x ∧ ¬ ∃ j ∈ n.divisors, j < x ∧ x < 2 * j := by
    intro x; simp only [row, Finset.mem_sort, Finset.mem_filter]
  have hHrow : H = row := by
    apply List.Subset.antisymm_of_pairwise hHpw hrow
    · intro x hx
      rw [hH, List.mem_map] at hx
      obtain ⟨B, hB, rfl⟩ := hx
      obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hB)
      have hmin : ∀ y ∈ h :: t, h ≤ y := by
        intro y hy; rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.1 (hpB _ hB)).1 y hy)
      have hhL := (hmemL h).1 (hBL _ hB h (by simp))
      have hhn := Nat.dvd_of_mem_divisors hhL
      have hh0 : 0 < h := Nat.pos_of_mem_divisors hhL
      simp only [List.headD_cons]
      refine (hmemrow h).2 ⟨hhL, ?_, ?_⟩
      · by_contra hodd
        rw [Nat.not_odd_iff_even] at hodd
        obtain ⟨c, hc⟩ := hodd
        have hcn : c ∣ n := (Dvd.intro_left 2 (by omega : 2 * c = h)).trans hhn
        have := close _ hB h (by simp) c hcn (by omega) (by omega)
        have := hmin c this; omega
      · rintro ⟨j, hj, h1, h2⟩
        have := close _ hB h (by simp) j (Nat.dvd_of_mem_divisors hj) (by omega) (by omega)
        have := hmin j this; omega
    · intro e he
      obtain ⟨heL, hodd, hno⟩ := (hmemrow e).1 he
      have : e ∈ (L.splitBy r2).flatten := by rw [hfl]; exact (hmemL e).2 heL
      obtain ⟨B, hB, heB⟩ := List.mem_flatten.1 this
      obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hB)
      rw [List.mem_cons] at heB
      rcases heB with rfl | het
      · exact List.mem_map.2 ⟨_, hB, by simp⟩
      · exfalso
        obtain ⟨p, hp, h1, h2⟩ := pred_in e h t (List.isChain_of_mem_splitBy hB) (hpB _ hB) het
        have hpL := (hmemL p).1 (hBL _ hB p hp)
        have hne : e ≠ 2 * p := by
          rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) (even_two_mul p)
        exact hno ⟨p, hpL, h1, by omega⟩
  have : (blocks n).length = H.length := by rw [hH, List.length_map, hbl]
  rw [this, hHrow, hrowdef, Finset.length_sort]

lemma sumS (a k : ℕ) : 2 * (∑ i ∈ Finset.range k, (a + i)) + k = k * (2 * a + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith [ih]

lemma keyEq (a k : ℕ) : 2 * (∑ i ∈ Finset.range k, (a + i)) = k * (2 * a + k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := sumS a k
  obtain ⟨M, hM⟩ : ∃ M, 2 * a + k = M + 1 := ⟨2 * a + k - 1, by omega⟩
  rw [hM] at h; rw [show 2 * a + k - 1 = M by omega]; nlinarith [h]

lemma memC (n a k : ℕ) : (a, k) ∈ consecParts n ↔
    1 ≤ a ∧ a ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧ k * (2 * a + k - 1) = 2 * n := by
  simp only [consecParts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have := keyEq a k
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, by omega⟩

lemma oddFacts (n m : ℕ) (hn : 1 ≤ n) (hm : m ∈ n.divisors.filter Odd) :
    ∃ e, 2 * n / m = e ∧ m * e = 2 * n ∧ m % 2 = 1 ∧ e % 2 = 0 ∧ 1 ≤ m ∧ 1 ≤ e := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hm
  obtain ⟨⟨hmd, -⟩, hodd⟩ := hm
  have h2n : m ∣ 2 * n := hmd.mul_left 2
  have hme : m * (2 * n / m) = 2 * n := Nat.mul_div_cancel' h2n
  have hm1 : m % 2 = 1 := Nat.odd_iff.1 hodd
  refine ⟨_, rfl, hme, hm1, ?_, Nat.pos_of_dvd_of_pos hmd (by omega), ?_⟩
  · have : Even (m * (2 * n / m)) := ⟨n, by omega⟩
    rcases Nat.even_mul.1 this with h | h
    · exact absurd hodd (Nat.not_odd_iff_even.2 h)
    · exact Nat.even_iff.1 h
  · exact Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hme; omega)

theorem consec_card (n : ℕ) (hn : 1 ≤ n) :
    (consecParts n).card = (n.divisors.filter Odd).card := by
  refine Finset.card_bij' (fun p _ => if p.2 % 2 = 1 then p.2 else 2 * p.1 + p.2 - 1)
    (fun m _ => if m < 2 * n / m then ((2 * n / m - m + 1) / 2, m)
      else ((m - 2 * n / m + 1) / 2, 2 * n / m)) ?_ ?_ ?_ ?_
  · rintro ⟨a, k⟩ hp
    obtain ⟨h1, h2, h3, h4, hkM⟩ := (memC n a k).1 hp
    simp only [Finset.mem_filter, Nat.mem_divisors]
    split_ifs with hk
    · refine ⟨⟨?_, by omega⟩, Nat.odd_iff.2 hk⟩
      exact (Nat.coprime_two_left.2 (Nat.odd_iff.2 hk)).symm.dvd_of_dvd_mul_right
        (Dvd.intro (2 * a + k - 1) (by rw [hkM]; ring))
    · have hM : (2 * a + k - 1) % 2 = 1 := by omega
      refine ⟨⟨?_, by omega⟩, Nat.odd_iff.2 hM⟩
      exact (Nat.coprime_two_left.2 (Nat.odd_iff.2 hM)).symm.dvd_of_dvd_mul_right
        (Dvd.intro_left k (by rw [hkM]; ring))
  · intro m hm
    obtain ⟨e, he, hme, hm1, he2, hm0, he0⟩ := oddFacts n m hn hm
    simp only [he]
    split_ifs with hlt
    · rw [memC]
      have : e ≤ 2 * n := by nlinarith
      have : m * 2 ≤ m * e := Nat.mul_le_mul_left m (by omega)
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [show 2 * ((e - m + 1) / 2) + m - 1 = e by omega]; exact hme
    · rw [memC]
      have : m ≤ 2 * n := by nlinarith
      have : 2 * e ≤ m * e := Nat.mul_le_mul_right e (by omega)
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [show 2 * ((m - e + 1) / 2) + e - 1 = m by omega, mul_comm]; exact hme
  · rintro ⟨a, k⟩ hp
    obtain ⟨h1, h2, h3, h4, hkM⟩ := (memC n a k).1 hp
    dsimp only
    by_cases hk : k % 2 = 1
    · rw [if_pos hk]
      have hd : 2 * n / k = 2 * a + k - 1 :=
        Nat.div_eq_of_eq_mul_left (by omega) (by rw [← hkM]; ring)
      rw [hd, if_pos (by omega), Prod.mk.injEq]; constructor <;> omega
    · rw [if_neg hk]
      have hd : 2 * n / (2 * a + k - 1) = k := Nat.div_eq_of_eq_mul_left (by omega) hkM.symm
      rw [hd, if_neg (by omega), Prod.mk.injEq]; constructor <;> omega
  · intro m hm
    obtain ⟨e, he, hme, hm1, he2, hm0, he0⟩ := oddFacts n m hn hm
    simp only [he]
    by_cases hlt : m < e
    · rw [if_pos hlt]; dsimp only; rw [if_pos hm1]
    · rw [if_neg hlt]; dsimp only; rw [if_neg (by omega)]; omega

theorem final (n : ℕ) (hn : 1 ≤ n) :
    A239657 n = (consecParts n).card - (blocks n).length := by
  rw [consec_card n hn, blocks_len n hn, A239657]
  have h := Finset.card_filter_add_card_filter_not
    (s := n.divisors.filter Odd) (fun m => ∃ d ∈ n.divisors, d < m ∧ m < 2 * d)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  omega

end OMA.P239657

open OMA.P239657 OMA.S_oeis_a239657 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239657.main := fun n hn => final n hn
