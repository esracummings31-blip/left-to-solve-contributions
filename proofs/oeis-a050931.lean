import OMAStatements.S_oeis_a050931

namespace OMA.A050931
open ArithmeticFunction Complex Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def s : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
noncomputable def ω : ℂ := -1/2 + s * I

lemma hs : s ^ 2 = 3 / 4 := by
  unfold s; rw [← ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; push_cast; norm_num

lemma ω_sq : ω ^ 2 = -1/2 - s * I := by
  unfold ω; linear_combination I ^ 2 * hs + (3/4 : ℂ) * I_sq

lemma ω_cube : ω ^ 3 = 1 := by
  rw [pow_succ, ω_sq]; unfold ω; linear_combination (-I ^ 2) * hs - (3/4 : ℂ) * I_sq

lemma exp_eq : exp (2 * (Real.pi : ℂ) * I / 3) = ω := by
  rw [show 2 * (Real.pi:ℂ) * I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin]
  have h1 : Real.cos (2 * Real.pi / 3) = -1/2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have h2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [h1, h2]; unfold ω s; push_cast; ring

lemma cpow_eq (k : ℕ) : (-1 : ℂ) ^ ((2 * (k : ℂ)) / 3) = ω ^ k := by
  rw [cpow_def_of_ne_zero (by norm_num), log_neg_one, ← exp_eq, ← exp_nat_mul]
  congr 1; ring

def chi : ArithmeticFunction ℤ :=
  ⟨fun d => if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0, by simp⟩
def chi0 : ArithmeticFunction ℤ := ⟨fun d => if d % 3 = 0 then 0 else 1, by simp⟩

lemma chi_apply (d : ℕ) : chi d = if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0 := rfl
lemma chi0_apply (d : ℕ) : chi0 d = if d % 3 = 0 then 0 else 1 := rfl

lemma mod3_cases (a : ℕ) : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega

lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  simp only [chi_apply]; rw [Nat.mul_mod]
  rcases mod3_cases a with h | h | h <;> rcases mod3_cases b with h' | h' | h' <;>
    simp [h, h']

lemma chi0_mul (a b : ℕ) : chi0 (a * b) = chi0 a * chi0 b := by
  simp only [chi0_apply]; rw [Nat.mul_mod]
  rcases mod3_cases a with h | h | h <;> rcases mod3_cases b with h' | h' | h' <;>
    simp [h, h']

lemma chi_mult : IsMultiplicative chi :=
  ⟨by simp [chi_apply], fun {a b} _ => chi_mul a b⟩
lemma chi0_mult : IsMultiplicative chi0 :=
  ⟨by simp [chi0_apply], fun {a b} _ => chi0_mul a b⟩

lemma ω_pow (k : ℕ) : ω ^ k = 1 - 3/2 * ((chi0 k : ℤ) : ℂ) + s * I * ((chi k : ℤ) : ℂ) := by
  rw [← Nat.div_add_mod k 3, pow_add, pow_mul, ω_cube, one_pow, one_mul]
  simp only [chi_apply, chi0_apply]
  simp only [show (3 * (k / 3) + k % 3) % 3 = k % 3 by omega]
  rcases mod3_cases k with h | h | h
  · simp [h]
  · simp [h, ω]; norm_num
  · rw [h, ω_sq]; simp; ring


lemma F_prime_pow (g : ArithmeticFunction ℤ) (hg : IsMultiplicative g) {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) :
    (pmul μ g * (ζ : ArithmeticFunction ℤ)) (p ^ k) = 1 - g p := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have h0 : ∀ i ∈ range j, (pmul μ g) (p ^ (i + 1 + 1)) = 0 := by
    intro i _
    rw [pmul_apply, moebius_apply_prime_pow hp (by omega)]; simp
  rw [sum_eq_zero h0, pmul_apply, pmul_apply,
    moebius_apply_prime_pow hp (by omega)]
  simp [hg.map_one]; ring

lemma F_mult (g : ArithmeticFunction ℤ) (hg : IsMultiplicative g) :
    IsMultiplicative (pmul μ g * (ζ : ArithmeticFunction ℤ)) :=
  (isMultiplicative_moebius.pmul hg).mul isMultiplicative_zeta.natCast

lemma F_zero_iff (g : ArithmeticFunction ℤ) (hg : IsMultiplicative g) {m : ℕ} (hm : m ≠ 0) :
    (pmul μ g * (ζ : ArithmeticFunction ℤ)) m = 0 ↔
      ∃ p ∈ m.primeFactors, g p = 1 := by
  rw [(F_mult g hg).multiplicative_factorization _ hm, Finsupp.prod,
    Nat.support_factorization]
  rw [prod_congr rfl (g := fun p => 1 - g p)]
  · rw [prod_eq_zero_iff]
    exact exists_congr fun p => and_congr_right fun _ => by omega
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact F_prime_pow g hg hpp (Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))


lemma sum_eq (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Icc 1 m, (if k ∣ m then ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
        (-1 : ℂ) ^ ((2 * (k : ℂ)) / 3) else 0))
      = ((((μ * (ζ : ArithmeticFunction ℤ)) m : ℤ) : ℂ)
          - 3/2 * (((pmul μ chi0 * (ζ : ArithmeticFunction ℤ)) m : ℤ) : ℂ))
        + s * I * (((pmul μ chi * (ζ : ArithmeticFunction ℤ)) m : ℤ) : ℂ) := by
  rw [← sum_filter]
  have hfil : (Icc 1 m).filter (· ∣ m) = m.divisors := by
    ext k; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
  rw [hfil, coe_mul_zeta_apply, coe_mul_zeta_apply, coe_mul_zeta_apply]
  simp only [pmul_apply, cpow_eq, ω_pow]
  push_cast
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun d _ => by ring

lemma chi_eq_one (p : ℕ) : chi p = 1 ↔ p % 3 = 1 := by
  rw [chi_apply]; split_ifs <;> simp <;> omega

lemma chi0_eq_one (p : ℕ) : chi0 p = 1 ↔ p % 3 ≠ 0 := by
  rw [chi0_apply]; split_ifs <;> simp <;> omega

lemma mod6 {p : ℕ} (hp : p.Prime) : p % 6 = 1 ↔ p % 3 = 1 := by
  constructor
  · intro h; omega
  · intro h
    rcases hp.eq_two_or_odd with h2 | h2
    · subst h2; norm_num at h
    · omega

theorem sol : type_of% @OMA.S_oeis_a050931.main := by
  intro m hm
  have hm0 : m ≠ 0 := by omega
  rw [sum_eq m hm, norm_eq_zero]
  have hA : (μ * (ζ : ArithmeticFunction ℤ)) m = if m = 1 then 1 else 0 := by
    rw [moebius_mul_coe_zeta, one_apply]
  have hB := F_zero_iff chi chi_mult hm0
  have hE := F_zero_iff chi0 chi0_mult hm0
  have hE1' : m = 1 → (pmul μ chi0 * (ζ : ArithmeticFunction ℤ)) m = 1 := by
    rintro rfl; exact (F_mult chi0 chi0_mult).map_one
  generalize (pmul μ chi0 * (ζ : ArithmeticFunction ℤ)) m = E at hE hE1' ⊢
  generalize (pmul μ chi * (ζ : ArithmeticFunction ℤ)) m = B at hB ⊢
  rw [hA]
  have hs0 : (Real.sqrt 3 / 2) ≠ 0 := by positivity
  have key : ∀ a : ℤ, (((a : ℤ) : ℂ) - 3/2 * (E : ℂ) + s * I * (B : ℂ)) = 0 ↔
      ((a : ℝ) - 3/2 * E = 0 ∧ (B : ℝ) = 0) := by
    intro a
    rw [Complex.ext_iff]; simp [s, hs0]
  rw [key]
  rcases eq_or_ne m 1 with rfl | h1
  · have hE1 : E = 1 := hE1' rfl
    simp only [if_true, hE1]
    constructor
    · rintro ⟨p, hp, hd, _⟩; exact absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
    · rintro ⟨h, _⟩; norm_num at h
  · simp only [h1, if_false, Int.cast_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      Int.cast_eq_zero]
    constructor
    · rintro ⟨p, hp, hd, h6⟩
      have hp3 := (mod6 hp).mp h6
      have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hm0⟩
      refine ⟨Or.inr (hE.mpr ⟨p, hpm, (chi0_eq_one p).mpr (by omega)⟩),
        hB.mpr ⟨p, hpm, (chi_eq_one p).mpr hp3⟩⟩
    · rintro ⟨_, h⟩
      obtain ⟨p, hpm, hp1⟩ := hB.mp h
      have hp := Nat.prime_of_mem_primeFactors hpm
      exact ⟨p, hp, Nat.dvd_of_mem_primeFactors hpm, (mod6 hp).mpr ((chi_eq_one p).mp hp1)⟩

end OMA.A050931

theorem OMA.solution : type_of% @OMA.S_oeis_a050931.main := OMA.A050931.sol
