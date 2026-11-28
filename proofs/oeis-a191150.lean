import OMAStatements.S_oeis_a191150

namespace OMA.A191150
open Finset

lemma sum_proper (n : ℕ) :
    ∑ d ∈ n.properDivisors, (d : ℤ) = (ArithmeticFunction.sigma 1 n : ℤ) - n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  push_cast; ring

theorem sol : type_of% @OMA.S_oeis_a191150.main := by
  intro a g H ha hg hH
  have hf1 : g 1 - a 1 = 0 := by
    rw [hg 1 le_rfl, ha.1]; simp
  have key : ∀ n, 2 ≤ n → g n - a n = H n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hrec : g n - a n = 1 + ∑ d ∈ n.properDivisors, (g d - a d) := by
        rw [hg n (by omega), ha.2 n hn, sum_add_distrib, sum_proper, sum_sub_distrib]; ring
      have h1mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
      have hdiff : ∑ d ∈ n.properDivisors, ((g d - a d) - H d) = -1 := by
        rw [sum_eq_single 1]
        · rw [hf1, hH.1]; ring
        · intro d hd hd1
          have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_properDivisors hd)
          have hdlt : d < n := (Nat.mem_properDivisors.mp hd).2
          rw [ih d hdlt (by omega)]; ring
        · intro h; exact absurd h1mem h
      rw [hH.2 n hn, hrec]
      rw [sum_sub_distrib] at hdiff
      linarith
  intro n hn
  have := key n hn
  linarith

end OMA.A191150

theorem OMA.solution : type_of% @OMA.S_oeis_a191150.main := OMA.A191150.sol
