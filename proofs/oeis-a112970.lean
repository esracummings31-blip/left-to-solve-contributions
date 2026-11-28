import OMAStatements.S_oeis_a112970

namespace OMA.A112970
open OMA.S_oeis_a112970

lemma a_zero : a 0 = 1 := by rw [a]
lemma a_one : a 1 = 1 := by rw [a]

lemma a_odd (n : ℕ) : a (2 * n + 1) = a n := by
  cases n with
  | zero => rw [a_one, a_zero]
  | succ k =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, a]
    rw [if_pos (by omega), show (2 * k + 1 + 2) / 2 = k + 1 by omega]

lemma a_even (n : ℕ) (hn : 1 ≤ n) :
    a (2 * n) = a n + if 2 ≤ n then a (n - 2) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, a]
  rw [if_neg (by omega), show (2 * k + 2) / 2 = k + 1 by omega]

lemma a_two : a 2 = 1 := by
  rw [show 2 = 2 * 1 from rfl, a_even 1 le_rfl, if_neg (by norm_num), a_one]

lemma a_pow_sub_one (n : ℕ) : a (2 ^ n - 1) = 1 := by
  induction n with
  | zero => simpa using a_zero
  | succ n ih =>
    have h := Nat.one_le_two_pow (n := n)
    rw [show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 by rw [pow_succ]; omega, a_odd, ih]

lemma a_three_pow_sub_one (n : ℕ) : a (3 * 2 ^ n - 1) = 1 := by
  induction n with
  | zero => simpa using a_two
  | succ n ih =>
    have h := Nat.one_le_two_pow (n := n)
    rw [show 3 * 2 ^ (n + 1) - 1 = 2 * (3 * 2 ^ n - 1) + 1 by rw [pow_succ]; omega, a_odd, ih]

lemma b_formula : ∀ m, 1 ≤ m → a (2 ^ m - 2) = (m + 1) / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h3
    · simpa using a_zero
    · simpa using a_two
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have hp : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
      have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h1 := Nat.one_le_two_pow (n := k)
      rw [show 2 ^ (k + 3) - 2 = 2 * (2 ^ (k + 2) - 1) by omega,
        a_even _ (by omega), if_pos (by omega), a_pow_sub_one,
        show 2 ^ (k + 2) - 1 - 2 = 2 * (2 ^ (k + 1) - 2) + 1 by omega, a_odd,
        ih (k + 1) (by omega) (by omega)]
      omega

lemma a_pow (n : ℕ) : a (2 ^ n) = n ^ 2 / 4 + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
    · simpa using a_one
    · simpa using a_two
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h1 := Nat.one_le_two_pow (n := k)
      rw [show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring, a_even _ (by omega), if_pos (by omega),
        ih (k + 1) (by omega), b_formula (k + 1) (by omega)]
      rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
      · have e1 : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
        have e2 : (2 * t + 2) ^ 2 = 4 * (t * t + 2 * t + 1) := by ring
        rw [show 2 * t + 1 + 1 = 2 * t + 2 by ring, e1, e2]
        omega
      · have e1 : (2 * t + 1 + 1) ^ 2 = 4 * (t * t + 2 * t + 1) := by ring
        have e2 : (2 * t + 1 + 2) ^ 2 = 4 * (t * t + 3 * t + 2) + 1 := by ring
        rw [e1, e2]
        omega

theorem sol : type_of% @OMA.S_oeis_a112970.main := by
  intro n
  refine ⟨a_pow n, ?_, a_pow_sub_one n, a_three_pow_sub_one n⟩
  rw [show 2 ^ (n + 1) + 1 = 2 * 2 ^ n + 1 by ring, a_odd, a_pow]; rfl

end OMA.A112970

theorem OMA.solution : type_of% @OMA.S_oeis_a112970.main := OMA.A112970.sol
