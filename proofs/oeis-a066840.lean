import OMAStatements.S_oeis_a066840

namespace OMA.A066840
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- `∑_{d ∣ m} μ d = [m = 1]`. -/
lemma sum_mu (m : ℕ) : ∑ d ∈ m.divisors, (μ d : ℤ) = if m = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

lemma mob (n : ℕ) (hn : n ≠ 0) (h : ℕ) (g : ℕ → ℤ) :
    ∑ k ∈ Icc 1 h, (if Nat.gcd k n = 1 then g k else 0)
      = ∑ d ∈ n.divisors, (μ d : ℤ) * ∑ j ∈ Icc 1 (h / d), g (d * j) := by
  have h1 : ∀ k ∈ Icc 1 h, (if Nat.gcd k n = 1 then g k else 0)
      = ∑ d ∈ n.divisors, if d ∣ k then (μ d : ℤ) * g k else 0 := by
    intro k _
    have hdiv : (Nat.gcd k n).divisors = n.divisors.filter (· ∣ k) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hn⟩, h1⟩
      · rintro ⟨⟨h2, _⟩, h1⟩
        exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_right hn⟩
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← hdiv, sum_mu]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun j => d * j) (fun k => k / d) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · nlinarith
    · have := (Nat.le_div_iff_mul_le hd0).1 hj.2
      nlinarith
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hk2⟩, c, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left _ hd0]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; simp at hk1
      · exact h0
    · exact (Nat.le_div_iff_mul_le hd0).2 (by linarith [mul_comm d c])
  · intro j _
    simp [Nat.mul_div_cancel_left _ hd0]
  · intro k hk
    simp only [mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro j _
    rfl

end OMA.A066840

namespace OMA.A066840
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma bound (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hp : ∀ p k : ℕ, p.Prime → 1 ≤ k → |f (p ^ k)| ≤ ((p ^ k : ℕ) : ℤ)) (n : ℕ) (hn : n ≠ 0) :
    |f n| ≤ (n : ℤ) := by
  rw [hf.multiplicative_factorization f hn]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  unfold Finsupp.prod
  rw [Finset.abs_prod, Nat.cast_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp' => ?_)
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp')
  have hk : 1 ≤ n.factorization p := by
    have := Finsupp.mem_support_iff.1 hp'
    omega
  exact hp p _ hpr hk

/-- `d ↦ μ d * d`. -/
def f1 : ArithmeticFunction ℤ := ⟨fun d => (μ d : ℤ) * d, by simp⟩
/-- indicator of odd numbers. -/
def chi : ArithmeticFunction ℤ := ⟨fun e => if Odd e then 1 else 0, by simp⟩

lemma f1_apply (d : ℕ) : f1 d = (μ d : ℤ) * d := rfl
lemma chi_apply (e : ℕ) : chi e = if Odd e then 1 else 0 := rfl

lemma f1_mult : f1.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [f1_apply], fun {m n} _ _ hmn => ?_⟩
  simp only [f1_apply, isMultiplicative_moebius.map_mul_of_coprime hmn]
  push_cast; ring

lemma chi_mult : chi.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [chi_apply], fun {m n} _ _ _ => ?_⟩
  simp only [chi_apply, Nat.odd_mul]
  split_ifs <;> tauto

def G : ArithmeticFunction ℤ := f1 * chi

lemma G_apply (n : ℕ) :
    G n = ∑ d ∈ n.divisors, (μ d : ℤ) * d * (if Odd (n / d) then 1 else 0) := by
  rw [G, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f1 a * chi b)]
  rfl

lemma G_pp (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : |G (p ^ k)| ≤ ((p ^ k : ℕ) : ℤ) := by
  rw [G_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i ∈ range m, (μ (p ^ (i + 1 + 1)) : ℤ) * ((p ^ (i + 1 + 1) : ℕ) : ℤ) *
      (if Odd (p ^ (m + 1) / p ^ (i + 1 + 1)) then 1 else 0) = 0 := by
    intro i _
    rw [moebius_apply_prime_pow hp (by omega)]
    simp
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl hz, Finset.sum_const_zero, zero_add]
  simp only [pow_zero, zero_add, pow_one, moebius_apply_one, moebius_apply_prime hp]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpk : p ≤ p ^ (m + 1) := Nat.le_self_pow (by omega) p
  have hpk' : ((p : ℕ) : ℤ) ≤ ((p ^ (m + 1) : ℕ) : ℤ) := by exact_mod_cast hpk
  have hp1' : (1:ℤ) ≤ p := by exact_mod_cast hp1
  push_cast at hpk' ⊢
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

lemma G_bound (n : ℕ) (hn : n ≠ 0) : |G n| ≤ (n : ℤ) :=
  bound G (f1_mult.mul chi_mult) G_pp n hn

end OMA.A066840

namespace OMA.A066840
open Finset ArithmeticFunction OMA.S_oeis_a066840
open scoped ArithmeticFunction.Moebius

lemma gauss (q : ℕ) : 2 * ∑ j ∈ Icc 1 q, (j : ℤ) = (q : ℤ) * (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast; ring

lemma a_eq (n : ℕ) (hn : n ≠ 0) :
    2 * (a n : ℤ) = ∑ d ∈ n.divisors,
      (μ d : ℤ) * ((d : ℤ) * (((n / d / 2 : ℕ) : ℤ) * ((n / d / 2 : ℕ) + 1))) := by
  have h := mob n hn (n / 2) (fun k => (k : ℤ))
  have ha : (a n : ℤ) = ∑ k ∈ Icc 1 (n / 2), (if Nat.gcd k n = 1 then (k : ℤ) else 0) := by
    simp only [a]; push_cast; rfl
  rw [ha, h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [show n / 2 / d = n / d / 2 by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]]
  rw [← gauss]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast
  ring

lemma phi_eq (n : ℕ) (hn : n ≠ 0) :
    (Nat.totient n : ℤ) = ∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ) := by
  have h := mob n hn n (fun _ => (1 : ℤ))
  have hc : (Nat.totient n : ℤ) = ∑ k ∈ Icc 1 n, (if Nat.gcd k n = 1 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.filter_coprime_Ico_eq_totient n 1]
    simp only [nsmul_eq_mul, mul_one]
    congr 2
    ext k
    simp only [mem_filter, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, Nat.coprime_comm.1 h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, Nat.coprime_comm.1 h3⟩
  rw [hc, h]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp

lemma term (d e : ℕ) :
    4 * ((d : ℤ) * (((e / 2 : ℕ) : ℤ) * ((e / 2 : ℕ) + 1))) - (d * e : ℕ) * (e : ℤ)
      = 2 * (d * e : ℕ) * (if 2 ∣ e then 1 else 0) - d * (if Odd e then 1 else 0) := by
  rcases Nat.even_or_odd' e with ⟨q, rfl | rfl⟩
  · have h1 : 2 * q / 2 = q := by omega
    have h2 : ¬ Odd (2 * q) := by simp
    rw [h1, if_pos (dvd_mul_right 2 q), if_neg h2]
    push_cast; ring
  · have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : ¬ 2 ∣ 2 * q + 1 := by omega
    have h3 : Odd (2 * q + 1) := ⟨q, rfl⟩
    rw [h1, if_neg h2, if_pos h3]
    push_cast; ring

lemma S1_bound (n : ℕ) (hn : n ≠ 0) :
    |∑ d ∈ n.divisors, (μ d : ℤ) * (if 2 ∣ n / d then 1 else 0)| ≤ 1 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : m ≠ 0 := by omega
    have hf : (2 * m).divisors.filter (fun d => 2 ∣ 2 * m / d) = m.divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨e, he⟩, _⟩, h2⟩
        have hd : 0 < d := by
          rcases Nat.eq_zero_or_pos d with h | h
          · subst h; simp at he; omega
          · exact h
        rw [he, Nat.mul_div_cancel_left _ hd] at h2
        obtain ⟨f, rfl⟩ := h2
        exact ⟨⟨f, by linarith⟩, hm⟩
      · rintro ⟨⟨f, hf⟩, _⟩
        have hd : 0 < d := by
          rcases Nat.eq_zero_or_pos d with h | h
          · subst h; simp at hf; omega
          · exact h
        refine ⟨⟨⟨2 * f, by rw [hf]; ring⟩, hn⟩, ?_⟩
        rw [show 2 * m = d * (2 * f) by rw [hf]; ring, Nat.mul_div_cancel_left _ hd]
        exact dvd_mul_right 2 f
    rw [hf, sum_mu]
    split_ifs <;> simp
  · have hf : (2 * m + 1).divisors.filter (fun d => 2 ∣ (2 * m + 1) / d) = ∅ := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false, not_and]
      intro ⟨hd, _⟩ h2
      have := dvd_trans h2 (Nat.div_dvd_of_dvd hd)
      omega
    rw [hf]; simp

lemma main_bound (n : ℕ) (hn : n ≠ 0) :
    |8 * (a n : ℤ) - n * (Nat.totient n : ℤ)| ≤ 3 * n := by
  have key : 8 * (a n : ℤ) - n * (Nat.totient n : ℤ)
      = 2 * n * (∑ d ∈ n.divisors, (μ d : ℤ) * (if 2 ∣ n / d then 1 else 0)) - G n := by
    rw [show 8 * (a n : ℤ) = 4 * (2 * a n) by ring, a_eq n hn, phi_eq n hn, G_apply,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have := term d (n / d)
    rw [hdn] at this
    linear_combination (μ d : ℤ) * this
  rw [key]
  have h1 := S1_bound n hn
  have h2 := G_bound n hn
  have hn0 : (0 : ℤ) ≤ n := by positivity
  calc |2 * n * (∑ d ∈ n.divisors, (μ d : ℤ) * (if 2 ∣ n / d then 1 else 0)) - G n|
      ≤ |2 * n * (∑ d ∈ n.divisors, (μ d : ℤ) * (if 2 ∣ n / d then 1 else 0))| + |G n| :=
        abs_sub _ _
    _ = 2 * n * |∑ d ∈ n.divisors, (μ d : ℤ) * (if 2 ∣ n / d then 1 else 0)| + |G n| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 2 * n * 1 + n := by gcongr
    _ = 3 * n := by ring

theorem sol : type_of% @OMA.S_oeis_a066840.main := by
  refine Asymptotics.IsBigO.of_bound (3 / 8) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hb := main_bound n (by omega)
  have hb' : |8 * (a n : ℝ) - n * (Nat.totient n : ℝ)| ≤ 3 * n := by exact_mod_cast hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
  rw [show (a n : ℝ) - n * (Nat.totient n : ℝ) / 8
      = (8 * (a n : ℝ) - n * (Nat.totient n : ℝ)) / 8 by ring, abs_div]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 8)]
  linarith

end OMA.A066840

theorem OMA.solution : type_of% @OMA.S_oeis_a066840.main := OMA.A066840.sol
