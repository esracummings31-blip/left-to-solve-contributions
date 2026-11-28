import OMAStatements.S_oeis_a062368

namespace OMA.S_oeis_a062368.Pf
open OMA.S_oeis_a062368 Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

def f : ArithmeticFunction ℕ := ⟨fun m => if m = 0 then 0 else 4 ^ m.primeFactors.card, rfl⟩

lemma f_apply {m : ℕ} (hm : m ≠ 0) : f m = 4 ^ m.primeFactors.card := if_neg hm

lemma f_mult : f.IsMultiplicative := by
  refine ⟨by simp [f], ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · subst hm; simp [f]
  by_cases hn : n = 0
  · subst hn; simp [f]
  rw [f_apply hm, f_apply hn, f_apply (mul_ne_zero hm hn), hmn.primeFactors_mul,
    Finset.card_union_of_disjoint hmn.disjoint_primeFactors, pow_add]

def G1 : ArithmeticFunction ℕ := ζ * f
def G2 : ArithmeticFunction ℕ := ζ * G1
def G3 : ArithmeticFunction ℕ := ζ * G2

lemma G3_mult : G3.IsMultiplicative :=
  isMultiplicative_zeta.mul (isMultiplicative_zeta.mul (isMultiplicative_zeta.mul f_mult))

lemma f_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : f (p ^ i) = if i = 0 then 1 else 4 := by
  rw [f_apply (pow_ne_zero _ hp.ne_zero)]
  rcases i with _ | i
  · simp
  · rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero i) hp]; simp

lemma G1_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : G1 (p ^ e) = 4 * e + 1 := by
  rw [G1, zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  induction e with
  | zero => simp [f_pow hp]
  | succ e ih => rw [sum_range_succ, ih, f_pow hp, if_neg (Nat.succ_ne_zero e)]; ring

lemma G2_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : G2 (p ^ e) = (e + 1) * (2 * e + 1) := by
  rw [G2, zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  induction e with
  | zero => simp [G1_pow hp]
  | succ e ih => rw [sum_range_succ, ih, G1_pow hp]; ring

lemma G3_pow6 {p : ℕ} (hp : p.Prime) (e : ℕ) : 6 * G3 (p ^ e) = (e + 1) * (e + 2) * (4 * e + 3) := by
  rw [G3, zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  induction e with
  | zero => simp [G2_pow hp]
  | succ e ih => rw [sum_range_succ, mul_add, ih, G2_pow hp]; ring

lemma G3_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : G3 (p ^ e) = (e + 1) * (e + 2) * (4 * e + 3) / 6 := by
  rw [← G3_pow6 hp e, Nat.mul_div_cancel_left _ (by norm_num)]

lemma inv_eq (n : ℕ) (_hn : n ≠ 0) :
    invMobius (invMobius (invMobius (fun m => 4 ^ m.primeFactors.card))) n = G3 n := by
  have h1 : ∀ m ≠ 0, invMobius (fun m => 4 ^ m.primeFactors.card) m = G1 m := by
    intro m hm
    rw [G1, zeta_mul_apply, invMobius]
    apply sum_congr rfl
    intro d hd
    rw [f_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  have h2 : ∀ m ≠ 0, invMobius (invMobius (fun m => 4 ^ m.primeFactors.card)) m = G2 m := by
    intro m hm
    rw [G2, zeta_mul_apply, invMobius]
    apply sum_congr rfl
    intro d hd
    rw [h1 d (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  rw [G3, zeta_mul_apply, invMobius]
  apply sum_congr rfl
  intro d hd
  rw [h2 d (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]

end OMA.S_oeis_a062368.Pf

open OMA.S_oeis_a062368.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a062368.main := by
  intro n hn
  rw [inv_eq n (by omega), ArithmeticFunction.IsMultiplicative.multiplicative_factorization G3 G3_mult (show n ≠ 0 by omega),
    OMA.S_oeis_a062368.a]
  apply Finsupp.prod_congr
  intro p hp
  rw [G3_pow (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))]
