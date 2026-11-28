import OMAStatements.S_oeis_a401249

namespace OMA.P401249
open OMA.S_oeis_a401249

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

section Div
variable (n : ℕ) (hn : 1 ≤ n) (B : List ℕ) (hB : B ∈ blocks n)
include hn hB

lemma B_sub : ∀ x ∈ B, x ∣ n := by
  intro x hx
  have : x ∈ n.divisors.sort (· ≤ ·) := by
    rw [← List.flatten_splitBy (fun d e => decide (e ≤ 2 * d)) (n.divisors.sort (· ≤ ·))]
    exact List.mem_flatten.2 ⟨B, hB, hx⟩
  exact Nat.dvd_of_mem_divisors ((Finset.mem_sort _).1 this)

lemma B_nodup : B.Nodup := by
  have hnd : (n.divisors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  rw [← List.flatten_splitBy (fun d e => decide (e ≤ 2 * d)) (n.divisors.sort (· ≤ ·))] at hnd
  exact (List.nodup_flatten.1 hnd).1 B hB

lemma B_close (x y : ℕ) (hx : x ∈ B) (hy : y ∣ n) (h1 : x ≤ 2 * y) (h2 : y ≤ 2 * x) : y ∈ B := by
  have hpw : (n.divisors.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort n.divisors).pairwise
  exact same_block _ hpw B hB x hx y ((Finset.mem_sort _).2 (by simp [hy]; omega)) h1 h2

lemma B_len : B.length = (B.countP (fun d => decide (Odd d))) * (n.factorization 2 + 1) := by
  have hnd := B_nodup n hn B hB
  set a := n.factorization 2
  set S := B.toFinset
  have hlen : B.length = S.card := (List.toFinset_card_of_nodup hnd).symm
  have hcnt : B.countP (fun d => decide (Odd d)) = (S.filter Odd).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext x; simp [S]
  rw [hlen, hcnt, ← Finset.card_range (a + 1), ← Finset.card_product]
  symm
  have h2a : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hmemS : ∀ x, x ∈ S ↔ x ∈ B := fun x => List.mem_toFinset
  have up : ∀ u, u ∈ B → Odd u → ∀ k ≤ a, 2 ^ k * u ∈ B := by
    intro u hu hodd k
    induction k with
    | zero => intro _; simpa using hu
    | succ k ih =>
      intro hk
      have hcop : Nat.Coprime (2 ^ a) u :=
        Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 hodd)
      have hdiv : 2 ^ a * u ∣ n := hcop.mul_dvd_of_dvd_of_dvd h2a (B_sub n hn B hB u hu)
      have hd : 2 ^ (k + 1) * u ∣ n :=
        (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hk) u).trans hdiv
      exact B_close n hn B hB (2 ^ k * u) _ (ih (by omega)) hd
        (by rw [show 2 ^ (k + 1) * u = 2 * (2 ^ k * u) by ring] <;> omega)
        (by rw [show 2 ^ (k + 1) * u = 2 * (2 ^ k * u) by ring] <;> omega)
  have down : ∀ u, u ∣ n → ∀ j, 2 ^ j * u ∈ B → u ∈ B := by
    intro u hun j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      apply ih
      have hd : 2 ^ (j + 1) * u ∣ n := B_sub n hn B hB _ h
      exact B_close n hn B hB _ _ h ((Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) u).trans hd)
        (by rw [show 2 ^ (j + 1) * u = 2 * (2 ^ j * u) by ring] <;> omega)
        (by rw [show 2 ^ (j + 1) * u = 2 * (2 ^ j * u) by ring] <;> omega)
  have v2 : ∀ k u, Odd u → (2 ^ k * u).factorization 2 = k := by
    intro k u hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    rw [Nat.factorization_mul (by positivity) hu0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])]
    simp
  apply Finset.card_bij (fun p _ => 2 ^ p.2 * p.1)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    exact (hmemS _).2 (up p.1 ((hmemS _).1 hp.1.1) hp.1.2 p.2 (by omega))
  · intro p hp q hq he
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp hq
    have hk : p.2 = q.2 := by
      have := congrArg (fun x => x.factorization 2) he
      rwa [v2 _ _ hp.1.2, v2 _ _ hq.1.2] at this
    have hu : p.1 = q.1 := by
      rw [hk] at he; exact Nat.eq_of_mul_eq_mul_left (by positivity) he
    exact Prod.ext hu hk
  · intro x hx
    have hxB := (hmemS x).1 hx
    have hxn := B_sub n hn B hB x hxB
    have hx0 : x ≠ 0 := by rintro rfl; simp at hxn; omega
    obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx0
    have hk : k ≤ a := by
      have : 2 ^ k ∣ n := (Dvd.intro _ rfl).trans hxn
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 this
    refine ⟨(u, k), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨(hmemS _).2 (down u ((Dvd.intro_left _ rfl).trans hxn) k hxB), hu⟩, by omega⟩

end Div
theorem final (n : ℕ) (hn : 1 ≤ n) : A401249 n = A384225 n 1 := by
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
  have h1L : 1 ∈ L := (hmemL 1).2 (by simp; omega)
  have hSne : L.splitBy r2 ≠ [] := by
    intro h
    have := hfl
    rw [h] at this
    rw [← this] at h1L; simp at h1L
  obtain ⟨F, R, hFR⟩ := List.exists_cons_of_ne_nil hSne
  have hFS : F ∈ L.splitBy r2 := by rw [hFR]; simp
  have hlt : ∀ B ∈ R, ∀ a ∈ F, ∀ b ∈ B, a < b := by
    have := hpBB; rw [hFR] at this; exact (List.pairwise_cons.1 this).1
  have hmemSplit : ∀ q ∈ L, q ∈ F ∨ ∃ B ∈ R, q ∈ B := by
    intro q hq
    rw [← hfl, hFR, List.flatten_cons, List.mem_append, List.mem_flatten] at hq; exact hq
  have hFpre : ∀ x ∈ F, ∀ q ∈ L, q < x → q ∈ F := by
    intro x hx q hq hqx
    rcases hmemSplit q hq with h | ⟨B, hB, hqB⟩
    · exact h
    · have := hlt B hB x hx q hqB; omega
  obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hFS)
  have hFp := hpB _ hFS
  have hh1 : h = 1 := by
    have hhL := (hmemL h).1 (hBL _ hFS h (by simp))
    have hh0 := Nat.pos_of_mem_divisors hhL
    by_contra hne
    have : 1 ∈ h :: t := hFpre h (by simp) 1 h1L (by omega)
    rw [List.mem_cons] at this
    rcases this with h' | h'
    · omega
    · have := (List.pairwise_cons.1 hFp).1 1 h'; omega
  have hFdvd : ∀ x ∈ h :: t, x ∣ n := fun x hx =>
    Nat.dvd_of_mem_divisors ((hmemL x).1 (hBL _ hFS x hx))
  have hpred : ∀ x ∈ h :: t, 2 ≤ x → ∃ p ∈ h :: t, p < x ∧ x ≤ 2 * p := by
    intro x hx h2
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact pred_in x h t (List.isChain_of_mem_splitBy hFS) hFp hx
  have G : ∀ c, c ∣ n → (∀ e, e ∣ n → c < e → 2 * c < e) → ∀ x, x ∈ h :: t → x ∣ c := by
    intro c hc hgap x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
    intro hx
    by_contra hxc
    have hxn := hFdvd x hx
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hxn (by omega)
    have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc (by omega)
    have hg0 : 0 < Nat.gcd x c := Nat.gcd_pos_of_pos_left c hx0
    have hgc : Nat.gcd x c ∣ c := Nat.gcd_dvd_right x c
    have hl := Nat.gcd_mul_lcm x c
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left x c
    generalize hg : Nat.gcd x c = g at hk hg0 hgc hl
    have hk1 : k ≠ 1 := by rintro rfl; apply hxc; rw [hk, mul_one]; exact hgc
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hlcm : Nat.lcm x c = c * k := by
      apply Nat.eq_of_mul_eq_mul_left hg0
      rw [hl, hk]; ring
    have hcq : c * k ∣ n := hlcm ▸ Nat.lcm_dvd hxn hc
    have hq : k.minFac.Prime := Nat.minFac_prime hk1
    have hqk : k.minFac ∣ k := Nat.minFac_dvd k
    have hqx : k.minFac ∣ x := hqk.trans (Dvd.intro_left g hk.symm)
    have hqle : k.minFac ≤ x := Nat.le_of_dvd hx0 hqx
    have hqF : k.minFac ∈ h :: t := by
      rcases Nat.lt_or_ge k.minFac x with hl' | hl'
      · exact hFpre x hx _ ((hmemL _).2 (Nat.mem_divisors.2 ⟨hqx.trans hxn, by omega⟩)) hl'
      · rw [show k.minFac = x by omega]; exact hx
    obtain ⟨d, hdF, hdq, hqd⟩ := hpred _ hqF hq.two_le
    obtain ⟨u, hu⟩ := ih d (by omega) hdF
    have hed : u * k.minFac ∣ n := by
      have : u * k.minFac ∣ c * k := by
        rw [hu]; exact Nat.mul_dvd_mul (Dvd.intro_left d rfl) hqk
      exact this.trans hcq
    have hu0 : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · rw [h0] at hu; omega
      · exact h0
    have h1 : c < u * k.minFac := by rw [hu]; nlinarith
    have h2 : u * k.minFac ≤ 2 * c := by rw [hu]; nlinarith
    have := hgap _ hed h1; omega
  have hge : ∀ B ∈ L.splitBy r2, (h :: t).length ≤ B.length := by
    intro B hB
    obtain ⟨b, tb, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hB)
    have hbL := (hmemL b).1 (hBL _ hB b (by simp))
    have hbn := Nat.dvd_of_mem_divisors hbL
    have hb0 : 0 < b := Nat.pos_of_mem_divisors hbL
    have hmin : ∀ y ∈ b :: tb, b ≤ y := by
      intro y hy; rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.1 (hpB _ hB)).1 y hy)
    have hbc : b * (n / b) = n := Nat.mul_div_cancel' hbn
    have hc0 : 0 < n / b := by
      rcases Nat.eq_zero_or_pos (n / b) with h0 | h0
      · rw [h0] at hbc; omega
      · exact h0
    have hgap : ∀ e, e ∣ n → n / b < e → 2 * (n / b) < e := by
      intro e he hce
      by_contra hle
      push Not at hle
      obtain ⟨d', hd'⟩ := he
      have hd'n : d' ∣ n := Dvd.intro_left e hd'.symm
      have h3 : d' < b := by nlinarith
      have h4 : b ≤ 2 * d' := by nlinarith
      have hd'B := close _ hB b (by simp) d' hd'n (by omega) (by omega)
      have := hmin d' hd'B; omega
    have hFc := G (n / b) (Dvd.intro_left b hbc) hgap
    have hin : ∀ x, x ∈ h :: t → b * x ∈ b :: tb := by
      intro x
      induction x using Nat.strong_induction_on with
      | _ x ih =>
      intro hx
      have hxn : b * x ∣ n := by
        rw [← hbc]; exact Nat.mul_dvd_mul_left b (hFc x hx)
      have hx0 : 0 < x := Nat.pos_of_dvd_of_pos (hFdvd x hx) (by omega)
      by_cases hx1 : x = 1
      · subst hx1; simp
      · obtain ⟨p, hpF, hpx, hxp⟩ := hpred x hx (by omega)
        have := ih p hpx hpF
        exact close _ hB (b * p) this (b * x) hxn (by nlinarith) (by nlinarith)
    have hsub : (h :: t).map (b * ·) ⊆ b :: tb := by
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hin x hx
    have hnd : ((h :: t).map (b * ·)).Nodup := by
      apply List.Nodup.map (fun x y hxy => Nat.eq_of_mul_eq_mul_left hb0 hxy)
      exact hFp.imp (fun h => ne_of_lt h)
    have := hnd.length_le_of_subset hsub
    rwa [List.length_map] at this
  have hge' : ∀ B ∈ L.splitBy r2, (h :: t).countP (fun d => decide (Odd d)) ≤
      B.countP (fun d => decide (Odd d)) := by
    intro B hB
    have e1 := B_len n hn B hB
    have e2 := B_len n hn (h :: t) hFS
    have := hge B hB
    rw [e1, e2] at this
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hmin? : (((h :: t) :: R).map (fun B => B.countP (fun d => decide (Odd d)))).min? =
      some ((h :: t).countP (fun d => decide (Odd d))) := by
    rw [List.min?_eq_some_iff]
    refine ⟨by simp, ?_⟩
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨B, hB, rfl⟩ := hb
    exact hge' B (by rw [hFR]; exact hB)
  rw [A401249, A384225, hbl, hFR, hmin?]
  rfl

end OMA.P401249

open OMA.P401249 OMA.S_oeis_a401249 in
theorem OMA.solution : type_of% @OMA.S_oeis_a401249.main := fun n hn => final n hn
