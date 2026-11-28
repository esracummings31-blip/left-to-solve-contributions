import OMAStatements.S_oeis_a114976

namespace OMA.P114976
open Finset

lemma mean_iff (S : Finset ℕ) (hS : S.Nonempty) (m : ℕ) :
    (S.card ∣ ∑ x ∈ S, x ∧ (∑ x ∈ S, x) / S.card = m) ↔ ∑ x ∈ S, x = m * S.card := by
  have hc : 0 < S.card := hS.card_pos
  constructor
  · rintro ⟨h1, h2⟩; rw [← h2, Nat.div_mul_cancel h1]
  · intro h; rw [h]; exact ⟨dvd_mul_left _ _, Nat.mul_div_cancel _ hc⟩

def N (n m : ℕ) : ℕ :=
  ((Icc 1 n).powerset.filter (fun S => S.Nonempty ∧ ∑ x ∈ S, x = m * S.card)).card

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : OMA.S_oeis_a114976.a n = ∑ d ∈ n.divisors, N n d := by
  unfold OMA.S_oeis_a114976.a
  rw [card_eq_sum_card_fiberwise (f := fun S : Finset ℕ => (∑ x ∈ S, x) / S.card) (t := n.divisors)]
  · apply sum_congr rfl
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    unfold N
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro S _
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h4⟩
      exact ⟨h1, (mean_iff S h1 d).1 ⟨h2, h4⟩⟩
    · rintro ⟨h1, h2⟩
      have := (mean_iff S h1 d).2 h2
      exact ⟨⟨h1, this.1, this.2 ▸ hdn⟩, this.2⟩
  · intro S hS
    rw [mem_coe, mem_filter] at hS
    rw [mem_coe]
    exact Nat.mem_divisors.2 ⟨hS.2.2.2, by omega⟩

/-- the toggle argument: `N n m = 2 K + 1` -/
lemma N_odd (n m : ℕ) (hm : m ∈ Icc 1 n) :
    ∃ K, N n m = 2 * K + 1 := by
  set s := (Icc 1 n).erase m with hs
  have hms : m ∉ s := by simp [hs]
  have hI : Icc 1 n = insert m s := by rw [hs, insert_erase hm]
  let Q : Finset ℕ → Prop := fun t => ∑ x ∈ t, x = m * t.card
  let f : Finset ℕ → ℕ := fun t => if t.Nonempty ∧ Q t then 1 else 0
  refine ⟨∑ t ∈ s.powerset, f t, ?_⟩
  unfold N
  rw [card_filter, hI, sum_powerset_insert hms]
  have h2 : ∑ t ∈ s.powerset, (if (insert m t).Nonempty ∧ ∑ x ∈ insert m t, x = m * (insert m t).card
      then 1 else 0) = ∑ t ∈ s.powerset, (f t + if t = ∅ then 1 else 0) := by
    apply sum_congr rfl
    intro t ht
    have hmt : m ∉ t := fun h => hms (mem_powerset.1 ht h)
    rw [sum_insert hmt, card_insert_of_notMem hmt]
    have hq : (m + ∑ x ∈ t, x = m * (t.card + 1)) ↔ Q t := by
      simp only [Q]; constructor <;> intro h <;> linarith [mul_add m t.card 1]
    by_cases he : t = ∅
    · subst he; simp [f, Q]
    · have hne : t.Nonempty := nonempty_iff_ne_empty.2 he
      simp only [f, hne, true_and, he, if_false, add_zero, insert_nonempty]
      exact if_congr hq rfl rfl
  rw [h2, sum_add_distrib, sum_ite_eq' s.powerset ∅ (fun _ => 1)]
  simp only [empty_mem_powerset, if_true]
  ring

lemma divisors_card_odd (n : ℕ) (hn : 1 ≤ n) : Odd n.divisors.card ↔ IsSquare n := by
  set D := n.divisors
  set L := D.filter (fun d => d * d < n)
  set E := D.filter (fun d => d * d = n)
  set U := D.filter (fun d => ¬ d * d < n ∧ ¬ d * d = n)
  have hsplit : D.card = L.card + E.card + U.card := by
    have h1 := card_filter_add_card_filter_not (s := D) (p := fun d => d * d < n)
    have h2 := card_filter_add_card_filter_not (s := D.filter (fun d => ¬ d * d < n))
      (p := fun d => d * d = n)
    rw [filter_filter, filter_filter] at h2
    have e1 : D.filter (fun d => ¬ d * d < n ∧ d * d = n) = E := by
      apply filter_congr; intro d _; constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    rw [e1, show D.filter (fun d => ¬ d * d < n ∧ ¬ d * d = n) = U from rfl] at h2
    have h3 : L.card + (E.card + U.card) = D.card := by rw [h2]; exact h1
    omega
  have hLU : L.card = U.card := by
    apply card_nbij' (fun d => n / d) (fun d => n / d)
    · intro d hd
      simp only [L, U, D, coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, hn0⟩, hlt⟩ := hd
      obtain ⟨e, rfl⟩ := hdn
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
      rw [Nat.mul_div_cancel_left _ hd0]
      have hde : d < e := by nlinarith
      refine ⟨⟨dvd_mul_left _ _, hn0⟩, by nlinarith, by nlinarith⟩
    · intro d hd
      simp only [L, U, D, coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, hn0⟩, hlt1, hlt2⟩ := hd
      obtain ⟨e, rfl⟩ := hdn
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
      rw [Nat.mul_div_cancel_left _ hd0]
      have hde : e < d := by
        by_contra h; push Not at h
        rcases h.lt_or_eq with h | h
        · exact hlt1 (by nlinarith)
        · exact hlt2 (by rw [h])
      exact ⟨⟨dvd_mul_left _ _, hn0⟩, by nlinarith⟩
    · intro d hd
      simp only [L, D, coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hd.1.2
    · intro d hd
      simp only [U, D, coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hd.1.2
  have hE1 : E.card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    simp only [E, mem_filter] at hx hy
    exact Nat.mul_self_inj.1 (hx.2.trans hy.2.symm)
  have hE2 : E.Nonempty ↔ IsSquare n := by
    constructor
    · rintro ⟨d, hd⟩; simp only [E, mem_filter] at hd; exact ⟨d, hd.2.symm⟩
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      simp only [E, D, mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨r, hr⟩, by omega⟩, hr.symm⟩
  rw [hsplit, ← hLU]
  constructor
  · intro h
    apply hE2.1
    rw [← card_pos]
    rcases h with ⟨k, hk⟩; omega
  · intro h
    have := (hE2.2 h).card_pos
    exact ⟨L.card, by omega⟩

lemma N_one (n : ℕ) (hn : 1 ≤ n) : N n 1 = 1 := by
  unfold N
  rw [card_eq_one]
  refine ⟨{1}, ?_⟩
  ext S
  simp only [mem_filter, mem_powerset, mem_singleton, one_mul]
  constructor
  · rintro ⟨hS, hne, hsum⟩
    have hle : ∀ x ∈ S, (1 : ℕ) ≤ x := fun x hx => (mem_Icc.1 (hS hx)).1
    have hc : ∑ x ∈ S, (1 : ℕ) = ∑ x ∈ S, x := by rw [hsum]; simp
    have hall := (sum_eq_sum_iff_of_le hle).1 hc
    rw [← hne.subset_singleton_iff]
    intro x hx; rw [mem_singleton]; exact (hall x hx).symm
  · rintro rfl
    exact ⟨by simp [hn], singleton_nonempty _, by simp⟩

lemma N_self (n : ℕ) (hn : 1 ≤ n) : N n n = 1 := by
  unfold N
  rw [card_eq_one]
  refine ⟨{n}, ?_⟩
  ext S
  simp only [mem_filter, mem_powerset, mem_singleton]
  constructor
  · rintro ⟨hS, hne, hsum⟩
    have hle : ∀ x ∈ S, x ≤ n := fun x hx => (mem_Icc.1 (hS hx)).2
    have hc : ∑ x ∈ S, x = ∑ x ∈ S, n := by rw [hsum]; simp [mul_comm]
    have hall := (sum_eq_sum_iff_of_le hle).1 hc
    rw [← hne.subset_singleton_iff]
    intro x hx; rw [mem_singleton]; exact hall x hx
  · rintro rfl
    exact ⟨by simp [hn], singleton_nonempty _, by simp⟩

lemma a_parity (n : ℕ) (hn : 1 ≤ n) :
    ∃ K, OMA.S_oeis_a114976.a n = 2 * K + n.divisors.card := by
  rw [a_eq n hn]
  have : ∀ d ∈ n.divisors, ∃ K, N n d = 2 * K + 1 := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    apply N_odd
    rw [mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hdn (by omega), Nat.le_of_dvd (by omega) hdn⟩
  choose K hK using this
  refine ⟨∑ d ∈ n.divisors.attach, K d.1 d.2, ?_⟩
  rw [← sum_attach n.divisors, sum_congr rfl (fun d _ => hK d.1 d.2), sum_add_distrib, ← mul_sum,
    sum_const, card_attach, smul_eq_mul, mul_one]

end OMA.P114976

open OMA.P114976 in
theorem OMA.solution : type_of% @OMA.S_oeis_a114976.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · constructor
    · intro h2
      by_contra hp
      obtain ⟨K, hK⟩ := a_parity n hn
      rcases Nat.lt_or_ge n 2 with h | h
      · have : n = 1 := by omega
        subst this
        simp at hK
        omega
      · obtain ⟨m, hm, hm1, hmn⟩ := Nat.exists_dvd_of_not_prime h hp
        have hsub : ({1, m, n} : Finset ℕ) ⊆ n.divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Nat.mem_divisors.2 ⟨one_dvd _, by omega⟩
          · exact Nat.mem_divisors.2 ⟨hm, by omega⟩
          · exact Nat.mem_divisors.2 ⟨dvd_refl _, by omega⟩
        have h3 : ({1, m, n} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hmn]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have := Finset.card_le_card hsub
        omega
    · intro hp
      rw [a_eq n hn, hp.divisors, Finset.sum_pair (by have := hp.two_le; omega), N_one n hn,
        N_self n hn]
  · obtain ⟨K, hK⟩ := a_parity n hn
    rw [← divisors_card_odd n hn, hK]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j - K, by omega⟩
    · rintro ⟨j, hj⟩; exact ⟨K + j, by omega⟩
