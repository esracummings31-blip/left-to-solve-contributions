import OMAStatements.S_oeis_a163000

namespace OMA.A163000
open Finset OMA.S_oeis_a163000

lemma digits_bit (m b : ℕ) (hb : b < 2) (h : 0 < 2 * m + b) :
    Nat.digits 2 (2 * m + b) = b :: Nat.digits 2 m := by
  rw [Nat.digits_def' (by norm_num) h]
  congr 1
  · omega
  · congr 1; omega

lemma s_zero : s 0 = 0 := by simp [s]

lemma s_double (m : ℕ) : s (2 * m) = s m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [s]
  · have := digits_bit m 0 (by norm_num) (by omega)
    simp only [add_zero] at this
    simp [s, this]

lemma s_double_add_one (m : ℕ) : s (2 * m + 1) = s m + 1 := by
  have := digits_bit m 1 (by norm_num) (by omega)
  simp only [s, this, List.sum_cons]; ring

lemma s_pos (m : ℕ) (hm : 0 < m) : 1 ≤ s m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [s_double]; exact ih k (by omega) (by omega)
    · rw [s_double_add_one]; omega

lemma s_add_le : ∀ x y : ℕ, s (x + y) ≤ s x + s y := by
  intro x y
  induction h : x + y using Nat.strong_induction_on generalizing x y with
  | _ N ih =>
    rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' y with ⟨b, rfl | rfl⟩ <;>
      subst h
    · rw [show 2 * a + 2 * b = 2 * (a + b) by ring, s_double, s_double, s_double]
      rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
      · have : a = 0 := by omega
        have : b = 0 := by omega
        subst_vars; simp [s_zero]
      · exact ih (a + b) (by omega) a b rfl
    · rw [show 2 * a + (2 * b + 1) = 2 * (a + b) + 1 by ring, s_double_add_one, s_double,
        s_double_add_one]
      rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
      · have : a = 0 := by omega
        have : b = 0 := by omega
        subst_vars; simp [s_zero]
      · have := ih (a + b) (by omega) a b rfl; omega
    · rw [show 2 * a + 1 + 2 * b = 2 * (a + b) + 1 by ring, s_double_add_one, s_double,
        s_double_add_one]
      rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
      · have : a = 0 := by omega
        have : b = 0 := by omega
        subst_vars; simp [s_zero]
      · have := ih (a + b) (by omega) a b rfl; omega
    · rw [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring, s_double, s_double_add_one,
        s_double_add_one]
      have h1 := ih (a + b + 1) (by omega) (a + b) 1 rfl
      have h1' : s 1 = 1 := by simpa [s_zero] using s_double_add_one 0
      rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
      · have : a = 0 := by omega
        have : b = 0 := by omega
        subst_vars; simp [s_zero] at h1 ⊢; omega
      · have h2 := ih (a + b) (by omega) a b rfl
        omega

/-- s(m) = s(m-1) + 1 iff m is odd (for m ≥ 1); otherwise s(m) ≤ s(m-1). -/
lemma s_succ_odd (j : ℕ) : s (2 * j + 1) = s (2 * j) + 1 := by
  rw [s_double_add_one, s_double]

lemma s_succ_even (j : ℕ) (hj : 1 ≤ j) : s (2 * j) ≤ s (2 * j - 1) := by
  rw [s_double, show 2 * j - 1 = 2 * (j - 1) + 1 by omega, s_double_add_one]
  have := s_add_le (j - 1) 1
  have h1' : s 1 = 1 := by simpa [s_zero] using s_double_add_one 0
  rw [show j - 1 + 1 = j by omega, h1'] at this
  exact this

lemma T_bit (m b : ℕ) (hb : b < 2) (h : 0 < 2 * m + b) :
    a033264 (2 * m + b) = a033264 m + if b = 0 ∧ m % 2 = 1 then 1 else 0 := by
  unfold a033264
  rw [digits_bit m b hb h]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [show Nat.digits 2 m = m % 2 :: Nat.digits 2 (m / 2) from Nat.digits_def' (by norm_num) hm]
    simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons]
    split_ifs with h1 h2 h2 <;> simp_all <;> omega


def F (n k : ℕ) : Finset ℕ := (range (n + 1)).filter (fun x => s x + s (n - x) = s n + k)

lemma s_one : s 1 = 1 := by simpa [s_zero] using s_double_add_one 0

lemma F_odd (m k : ℕ) : (F (2 * m + 1) k).card = 2 * (F m k).card := by
  have hset : F (2 * m + 1) k = (F m k).image (fun x => 2 * x) ∪ (F m k).image (fun x => 2 * x + 1) := by
    ext x
    simp only [F, mem_union, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨hx, hc⟩
      rcases Nat.even_or_odd' x with ⟨x', rfl | rfl⟩
      · left; refine ⟨x', ⟨by omega, ?_⟩, rfl⟩
        rw [show 2 * m + 1 - 2 * x' = 2 * (m - x') + 1 by omega, s_double, s_double_add_one,
          s_double_add_one] at hc; omega
      · right; refine ⟨x', ⟨by omega, ?_⟩, rfl⟩
        rw [show 2 * m + 1 - (2 * x' + 1) = 2 * (m - x') by omega, s_double, s_double_add_one,
          s_double_add_one] at hc; omega
    · rintro (⟨x', ⟨hx', hc⟩, rfl⟩ | ⟨x', ⟨hx', hc⟩, rfl⟩)
      · refine ⟨by omega, ?_⟩
        rw [show 2 * m + 1 - 2 * x' = 2 * (m - x') + 1 by omega, s_double, s_double_add_one,
          s_double_add_one]; omega
      · refine ⟨by omega, ?_⟩
        rw [show 2 * m + 1 - (2 * x' + 1) = 2 * (m - x') by omega, s_double, s_double_add_one,
          s_double_add_one]; omega
  rw [hset, card_union_of_disjoint, card_image_of_injective _ (fun a b h => by simp at h; omega),
    card_image_of_injective _ (fun a b h => by simp at h; omega)]
  · ring
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [mem_image] at hy1 hy2
    obtain ⟨u, _, rfl⟩ := hy1; obtain ⟨v, _, hv⟩ := hy2; omega

lemma F_even0 (m : ℕ) : (F (2 * m) 0).card = (F m 0).card := by
  have hset : F (2 * m) 0 = (F m 0).image (fun x => 2 * x) := by
    ext x
    simp only [F, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨hx, hc⟩
      rcases Nat.even_or_odd' x with ⟨x', rfl | rfl⟩
      · refine ⟨x', ⟨by omega, ?_⟩, rfl⟩
        rw [show 2 * m - 2 * x' = 2 * (m - x') by omega, s_double, s_double, s_double] at hc; omega
      · exfalso
        rw [show 2 * m - (2 * x' + 1) = 2 * (m - 1 - x') + 1 by omega, s_double, s_double_add_one,
          s_double_add_one] at hc
        have h1 := s_add_le (m - 1) 1
        have h2 := s_add_le x' (m - 1 - x')
        rw [show m - 1 + 1 = m by omega, s_one] at h1
        rw [show x' + (m - 1 - x') = m - 1 by omega] at h2
        omega
    · rintro ⟨x', ⟨hx', hc⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      rw [show 2 * m - 2 * x' = 2 * (m - x') by omega, s_double, s_double, s_double]; omega
  rw [hset, card_image_of_injective _ (fun a b h => by simp at h; omega)]

lemma F_even1 (m : ℕ) (hm : 1 ≤ m) :
    (F (2 * m) 1).card = (F m 1).card + if m % 2 = 1 then (F (m - 1) 0).card else 0 := by
  have hev : ∀ x' ∈ F m 1, True := fun _ _ => trivial
  split_ifs with hodd
  · have hsm : s m = s (m - 1) + 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      rw [show 2 * j + 1 - 1 = 2 * j by omega, s_succ_odd]
    have hset : F (2 * m) 1 = (F m 1).image (fun x => 2 * x) ∪
        (F (m - 1) 0).image (fun x => 2 * x + 1) := by
      ext x
      simp only [F, mem_union, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨hx, hc⟩
        rcases Nat.even_or_odd' x with ⟨x', rfl | rfl⟩
        · left; refine ⟨x', ⟨by omega, ?_⟩, rfl⟩
          rw [show 2 * m - 2 * x' = 2 * (m - x') by omega, s_double, s_double, s_double] at hc
          omega
        · right; refine ⟨x', ⟨by omega, ?_⟩, rfl⟩
          rw [show 2 * m - (2 * x' + 1) = 2 * (m - 1 - x') + 1 by omega, s_double,
            s_double_add_one, s_double_add_one] at hc
          rw [show m - 1 - x' = m - 1 - x' from rfl]; omega
      · rintro (⟨x', ⟨hx', hc⟩, rfl⟩ | ⟨x', ⟨hx', hc⟩, rfl⟩)
        · refine ⟨by omega, ?_⟩
          rw [show 2 * m - 2 * x' = 2 * (m - x') by omega, s_double, s_double, s_double]; omega
        · refine ⟨by omega, ?_⟩
          rw [show 2 * m - (2 * x' + 1) = 2 * (m - 1 - x') + 1 by omega, s_double,
            s_double_add_one, s_double_add_one]; omega
    rw [hset, card_union_of_disjoint, card_image_of_injective _ (fun a b h => by simp at h; omega),
      card_image_of_injective _ (fun a b h => by simp at h; omega)]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [mem_image] at hy1 hy2
    obtain ⟨u, _, rfl⟩ := hy1; obtain ⟨v, _, hv⟩ := hy2; omega
  · have hsm : s m ≤ s (m - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      exact s_succ_even j (by omega)
    have hset : F (2 * m) 1 = (F m 1).image (fun x => 2 * x) := by
      ext x
      simp only [F, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨hx, hc⟩
        rcases Nat.even_or_odd' x with ⟨x', rfl | rfl⟩
        · refine ⟨x', ⟨by omega, ?_⟩, rfl⟩
          rw [show 2 * m - 2 * x' = 2 * (m - x') by omega, s_double, s_double, s_double] at hc
          omega
        · exfalso
          rw [show 2 * m - (2 * x' + 1) = 2 * (m - 1 - x') + 1 by omega, s_double,
            s_double_add_one, s_double_add_one] at hc
          have h2 := s_add_le x' (m - 1 - x')
          rw [show x' + (m - 1 - x') = m - 1 by omega] at h2
          omega
      · rintro ⟨x', ⟨hx', hc⟩, rfl⟩
        refine ⟨by omega, ?_⟩
        rw [show 2 * m - 2 * x' = 2 * (m - x') by omega, s_double, s_double, s_double]; omega
    rw [hset, card_image_of_injective _ (fun a b h => by simp at h; omega), add_zero]

lemma F0 (n : ℕ) : (F n 0).card = 2 ^ s n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [F, s_zero, Finset.filter_singleton]
      · rw [F_even0, ih m (by omega), s_double]
    · rw [F_odd, ih m (by omega), s_double_add_one, pow_succ]; ring

theorem key (n : ℕ) : (F n 1).card = a033264 n * 2 ^ (s n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [F, s_zero, a033264]
      · rw [F_even1 m hm, ih m (by omega), F0, s_double,
          show 2 * m = 2 * m + 0 from rfl, T_bit m 0 (by norm_num) (by omega)]
        split_ifs with h1 h2 h2
        · have : s (m - 1) = s m - 1 := by
            obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
            rw [show 2 * j + 1 - 1 = 2 * j by omega, s_succ_odd]; omega
          rw [this]; ring
        · exact absurd ⟨rfl, h1⟩ h2
        · exact absurd h2.2 h1
        · ring
    · rw [F_odd, ih m (by omega), s_double_add_one, T_bit m 1 (by norm_num) (by omega)]
      simp only [one_ne_zero, false_and, if_false, add_zero]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [a033264]
      · have := s_pos m hm
        rw [show s m + 1 - 1 = (s m - 1) + 1 by omega, pow_succ]; ring

theorem sol : type_of% @OMA.S_oeis_a163000.main := fun n => key n

end OMA.A163000

theorem OMA.solution : type_of% @OMA.S_oeis_a163000.main := OMA.A163000.sol
