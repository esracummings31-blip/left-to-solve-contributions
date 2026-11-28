import OMAStatements.S_oeis_a355076

namespace OMA.A355076
open Finset OMA.S_oeis_a355076

lemma fusc_zero : fusc 0 = 0 := by rw [fusc]
lemma fusc_one : fusc 1 = 1 := by rw [fusc]

lemma fusc_even (n : ℕ) : fusc (2 * n) = fusc n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, fusc]
    have h1 : (2 * k + 2) / 2 = k + 1 := by omega
    have h2 : ¬ (2 * k) % 2 = 1 := by omega
    rw [h1, if_neg h2, add_zero]

lemma fusc_odd (n : ℕ) : fusc (2 * n + 1) = fusc n + fusc (n + 1) := by
  cases n with
  | zero => simp [fusc_zero]
  | succ k =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, fusc]
    have h1 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    have h3 : (2 * k + 1 + 3) / 2 = k + 2 := by omega
    rw [h1, if_pos h2, h3]

lemma fusc_two : fusc 2 = 1 := by rw [show 2 = 2 * 1 from rfl, fusc_even, fusc_one]

lemma fusc_pos (n : ℕ) (hn : 1 ≤ n) : 0 < fusc n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · subst hm; rw [fusc_even]; exact ih m (by omega) (by omega)
    · subst hm; rw [fusc_odd]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp [fusc_zero, fusc_one]
      · have := ih (m + 1) (by omega) (by omega)
        omega

lemma fusc_pow (m : ℕ) : fusc (2 ^ m) = 1 := by
  induction m with
  | zero => simp [fusc_one]
  | succ m ih => rw [pow_succ, mul_comm, fusc_even, ih]

lemma fusc_pow_sub_one (m : ℕ) : fusc (2 ^ m - 1) = m := by
  induction m with
  | zero => simp [fusc_zero]
  | succ m ih =>
    have h : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega
    rw [h, fusc_odd, ih, show 2 ^ m - 1 + 1 = 2 ^ m by have := Nat.one_le_two_pow (n := m); omega,
      fusc_pow]

lemma fusc_symm : ∀ m i, i ≤ 2 ^ m → fusc (2 ^ m + i) = fusc (2 ^ (m + 1) - i) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    interval_cases i <;> simp [fusc_one, fusc_two]
  | succ m ih =>
    intro i hi
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hp2 : 2 ^ (m + 2) = 2 * 2 * 2 ^ m := by ring
    rcases Nat.even_or_odd' i with ⟨t, rfl | rfl⟩
    · have ht : t ≤ 2 ^ m := by omega
      rw [show 2 ^ (m + 1) + 2 * t = 2 * (2 ^ m + t) by omega,
        show 2 ^ (m + 1 + 1) - 2 * t = 2 * (2 ^ (m + 1) - t) by omega, fusc_even, fusc_even, ih t ht]
    · have ht : t < 2 ^ m := by omega
      rw [show 2 ^ (m + 1) + (2 * t + 1) = 2 * (2 ^ m + t) + 1 by omega,
        show 2 ^ (m + 1 + 1) - (2 * t + 1) = 2 * (2 ^ (m + 1) - t - 1) + 1 by omega,
        fusc_odd, fusc_odd, ih t ht.le,
        show 2 ^ m + t + 1 = 2 ^ m + (t + 1) by ring, ih (t + 1) ht,
        show 2 ^ (m + 1) - t - 1 + 1 = 2 ^ (m + 1) - t by omega,
        show 2 ^ (m + 1) - (t + 1) = 2 ^ (m + 1) - t - 1 by omega]
      ring

noncomputable def x (k : ℕ) : ℚ := (fusc k : ℚ) / fusc (k + 1)

lemma sum_two_mul (f : ℕ → ℚ) (N : ℕ) :
    ∑ i ∈ range (2 * N), f i = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]; ring

lemma half_sum (m : ℕ) :
    ∑ j ∈ range (2 ^ m), (fusc (2 ^ m + j) : ℚ) / (fusc (2 ^ m + j) + fusc (2 ^ m + j + 1)) =
      2 ^ m / 2 := by
  set A := ∑ j ∈ range (2 ^ m), (fusc (2 ^ m + j) : ℚ) / (fusc (2 ^ m + j) + fusc (2 ^ m + j + 1))
  set B := ∑ j ∈ range (2 ^ m), (fusc (2 ^ m + j + 1) : ℚ) / (fusc (2 ^ m + j) + fusc (2 ^ m + j + 1))
  have hAB : A + B = 2 ^ m := by
    rw [← sum_add_distrib]
    rw [show (2 : ℚ) ^ m = ∑ j ∈ range (2 ^ m), (1 : ℚ) by simp]
    apply sum_congr rfl; intro j _
    have h1 : (0 : ℚ) < fusc (2 ^ m + j) := by exact_mod_cast fusc_pos _ (by have := Nat.one_le_two_pow (n := m); omega)
    have h2 : (0 : ℚ) < fusc (2 ^ m + j + 1) := by exact_mod_cast fusc_pos _ (Nat.le_add_left 1 _)
    field_simp
  have hBA : B = A := by
    simp only [A, B]
    rw [← sum_range_reflect]
    apply sum_congr rfl; intro j hj
    rw [mem_range] at hj
    have e1 : fusc (2 ^ m + (2 ^ m - 1 - j) + 1) = fusc (2 ^ m + j) := by
      rw [show 2 ^ m + (2 ^ m - 1 - j) + 1 = 2 ^ (m + 1) - j by rw [pow_succ]; omega,
        ← fusc_symm m j (by omega)]
    have e2 : fusc (2 ^ m + (2 ^ m - 1 - j)) = fusc (2 ^ m + j + 1) := by
      rw [show 2 ^ m + (2 ^ m - 1 - j) = 2 ^ (m + 1) - (j + 1) by rw [pow_succ]; omega,
        ← fusc_symm m (j + 1) (by omega)]; ring_nf
    rw [e1, e2]; ring
  rw [hBA] at hAB; linarith

lemma row_sum (m : ℕ) : ∑ i ∈ range (2 ^ m), x (2 ^ m + i) = (3 * 2 ^ m - 1) / 2 := by
  induction m with
  | zero => simp [x]; norm_num [fusc]
  | succ m ih =>
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring, sum_two_mul]
    have hterm : ∀ j ∈ range (2 ^ m), x (2 * 2 ^ m + 2 * j) + x (2 * 2 ^ m + (2 * j + 1)) =
        (fusc (2 ^ m + j) : ℚ) / (fusc (2 ^ m + j) + fusc (2 ^ m + j + 1)) + 1 + x (2 ^ m + j) := by
      intro j _
      have h2 : (0 : ℚ) < fusc (2 ^ m + j + 1) := by exact_mod_cast fusc_pos _ (Nat.le_add_left 1 _)
      simp only [x]
      rw [show 2 * 2 ^ m + 2 * j = 2 * (2 ^ m + j) by ring,
        show 2 * (2 ^ m + j) + 1 = 2 * (2 ^ m + j) + 1 by ring, fusc_even, fusc_odd,
        show 2 * 2 ^ m + (2 * j + 1) = 2 * (2 ^ m + j) + 1 by ring,
        show 2 * (2 ^ m + j) + 1 + 1 = 2 * (2 ^ m + j + 1) by ring, fusc_odd, fusc_even]
      push_cast
      field_simp
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, half_sum, ih]
    simp; ring

lemma total (j : ℕ) : ∑ k ∈ range (2 ^ j), x k = (3 * (2 ^ j - 1) - j) / 2 := by
  induction j with
  | zero => simp [x, fusc]
  | succ j ih =>
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring, sum_range_add, ih, row_sum]
    push_cast; ring

lemma pow_odd (k : ℕ) : (2 : ℕ) ^ (2 * k + 1) = 2 * 4 ^ k := by
  rw [pow_succ, pow_mul]; norm_num; ring

theorem sol : type_of% @OMA.S_oeis_a355076.main := by
  intro k
  have hpos : 1 ≤ 2 * 4 ^ k := by have := Nat.one_le_pow k 4 (by norm_num); omega
  have hT := total (2 * k + 1)
  rw [pow_odd] at hT
  push_cast at hT
  have h4 : (2 : ℚ) ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have hT' : ∑ i ∈ range (2 * 4 ^ k), x i = ((3 * 4 ^ k - k - 2 : ℤ) : ℚ) := by
    rw [hT, h4]; push_cast; ring
  constructor
  · unfold a
    rw [show 2 * 4 ^ k - 1 + 1 = 2 * 4 ^ k by omega]
    have : ∑ i ∈ range (2 * 4 ^ k), (fusc i : ℚ) / fusc (i + 1) = ∑ i ∈ range (2 * 4 ^ k), x i := rfl
    rw [this, hT']; exact Rat.den_intCast _
  · unfold a
    have hlast : x (2 * 4 ^ k - 1) = 2 * k + 1 := by
      simp only [x]
      rw [← pow_odd, fusc_pow_sub_one,
        show 2 ^ (2 * k + 1) - 1 + 1 = 2 ^ (2 * k + 1) by have := Nat.one_le_two_pow (n := 2 * k + 1); omega,
        fusc_pow]
      push_cast; ring
    have hsplit := sum_range_succ x (2 * 4 ^ k - 1)
    rw [show 2 * 4 ^ k - 1 + 1 = 2 * 4 ^ k by omega, hT', hlast] at hsplit
    rw [show 2 * 4 ^ k - 2 + 1 = 2 * 4 ^ k - 1 by omega]
    have : ∑ i ∈ range (2 * 4 ^ k - 1), (fusc i : ℚ) / fusc (i + 1) =
        ∑ i ∈ range (2 * 4 ^ k - 1), x i := rfl
    rw [this, show ∑ i ∈ range (2 * 4 ^ k - 1), x i = ((3 * 4 ^ k - 3 * k - 3 : ℤ) : ℚ) by
      push_cast at hsplit ⊢; linarith]
    exact Rat.den_intCast _

end OMA.A355076

theorem OMA.solution : type_of% @OMA.S_oeis_a355076.main := OMA.A355076.sol
