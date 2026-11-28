import OMAStatements.S_oeis_a367865

namespace OMA.S_oeis_a367865.Pf
open OMA.S_oeis_a367865 Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma rad_mul_gcd {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    rad (n * k) * rad (Nat.gcd n k) = rad n * rad k := by
  unfold rad
  rw [Nat.primeFactors_mul hn hk, Nat.primeFactors_gcd hn hk, prod_union_inter]

lemma rad_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) : rad (m * n) = rad m * rad n := by
  unfold rad
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors]

lemma rad_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) : rad (p ^ e) = p := by
  unfold rad; rw [Nat.primeFactors_prime_pow he hp, prod_singleton]

lemma step1 {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    (rad (n * k) : ℚ) / rad k = (rad n : ℚ) / rad (Nat.gcd n k) := by
  have h := rad_mul_gcd hn hk
  have h1 : (rad k : ℚ) ≠ 0 := by exact_mod_cast (rad_pos k).ne'
  have h2 : (rad (Nat.gcd n k) : ℚ) ≠ 0 := by exact_mod_cast (rad_pos _).ne'
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast h

lemma step2 (n : ℕ) (hn : n ≠ 0) (F : ℕ → ℚ) :
    ∑ k ∈ Icc 1 n, F (Nat.gcd n k) = ∑ d ∈ n.divisors, F d * (n / d).totient := by
  have e1 : ∑ k ∈ Icc 1 n, F (Nat.gcd n k) = ∑ k ∈ range n, F (Nat.gcd n k) := by
    have a1 : ∑ k ∈ range (n + 1), F (Nat.gcd n k) = ∑ k ∈ range n, F (Nat.gcd n k) + F n := by
      rw [sum_range_succ, Nat.gcd_self]
    have a2 : ∑ k ∈ range (n + 1), F (Nat.gcd n k) = ∑ k ∈ Icc 1 n, F (Nat.gcd n k) + F n := by
      rw [sum_range_succ', Nat.gcd_zero_right, show Icc 1 n = Ico 1 (n + 1) by ext; simp,
        sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      congr 1
      apply sum_congr rfl; intro i _; rw [add_comm]
    linarith
  rw [e1, ← sum_fiberwise_of_maps_to (g := Nat.gcd n) (t := n.divisors)]
  · apply sum_congr rfl
    intro d hd
    rw [sum_congr rfl (fun k hk => by rw [(mem_filter.1 hk).2]), sum_const, nsmul_eq_mul,
      Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd), mul_comm]
  · intro k _
    exact Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left n k, hn⟩


/-- `1 / rad d` -/
def r : ArithmeticFunction ℚ := ⟨fun d => if d = 0 then 0 else 1 / (rad d : ℚ), rfl⟩
/-- totient -/
def ph : ArithmeticFunction ℚ := ⟨fun d => (d.totient : ℚ), by simp⟩
/-- `rad n ^ 2 / n` -/
def q : ArithmeticFunction ℚ := ⟨fun d => if d = 0 then 0 else (rad d : ℚ) ^ 2 / d, rfl⟩
/-- `d φ(d) μ(d)^2` -/
def g : ArithmeticFunction ℚ := ⟨fun d => (d : ℚ) * (d.totient : ℚ) * (μ d : ℚ) ^ 2, by simp⟩

lemma r_mult : r.IsMultiplicative := by
  refine ⟨by simp [r, rad], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · subst hm; simp [r]
  by_cases hn : n = 0
  · subst hn; simp [r]
  simp only [r, coe_mk, mul_eq_zero, hm, hn, or_self, if_false, rad_mul_coprime h]
  push_cast; field_simp

lemma q_mult : q.IsMultiplicative := by
  refine ⟨by simp [q, rad], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · subst hm; simp [q]
  by_cases hn : n = 0
  · subst hn; simp [q]
  simp only [q, coe_mk, mul_eq_zero, hm, hn, or_self, if_false, rad_mul_coprime h]
  push_cast; field_simp

lemma ph_mult : ph.IsMultiplicative := by
  refine ⟨by simp [ph], ?_⟩
  intro m n h
  simp only [ph, coe_mk, Nat.totient_mul h]; push_cast; ring

lemma g_mult : g.IsMultiplicative := by
  refine ⟨by simp [g], ?_⟩
  intro m n h
  simp only [g, coe_mk, Nat.totient_mul h, isMultiplicative_moebius.map_mul_of_coprime h]
  push_cast; ring

lemma a_eq (n : ℕ) : (a n : ℚ) = ((ζ : ArithmeticFunction ℚ) * g) n := by
  rw [coe_zeta_mul_apply, a]
  push_cast
  rfl

lemma rhs_eq (n : ℕ) (hn : n ≠ 0) :
    (rad n : ℚ) / n * ∑ k ∈ Finset.Icc 1 n, (rad (n * k) : ℚ) / (rad k : ℚ) = (q.pmul (r * ph)) n := by
  rw [sum_congr rfl (fun k hk => step1 hn (by simp at hk; omega)),
    step2 n hn (fun d => (rad n : ℚ) / rad d), pmul_apply, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => r x * ph y)]
  simp only [q, r, ph, coe_mk, if_neg hn]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  rw [if_neg hd0]
  ring


lemma sum_phi_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ j ∈ range (e + 1), ((p ^ j).totient : ℚ) = (p : ℚ) ^ e := by
  have h := Nat.sum_totient (p ^ e)
  rw [Nat.sum_divisors_prime_pow hp] at h
  exact_mod_cast h

lemma lhs_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((ζ : ArithmeticFunction ℚ) * g) (p ^ (e + 1)) = 1 + (p : ℚ) * (p - 1) := by
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have hz : ∀ i ∈ range e, g (p ^ (i + 1 + 1)) = 0 := by
    intro i _
    simp only [g, coe_mk, moebius_apply_prime_pow hp (by omega : i + 1 + 1 ≠ 0),
      if_neg (by omega : i + 1 + 1 ≠ 1)]
    simp
  rw [sum_eq_zero hz]
  simp only [g, coe_mk, zero_add, pow_one, pow_zero, Nat.totient_one, moebius_apply_one,
    moebius_apply_prime hp, Nat.totient_prime hp]
  rw [Nat.cast_sub hp.one_le]
  push_cast; ring

lemma rhs_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (q.pmul (r * ph)) (p ^ (e + 1)) = 1 + (p : ℚ) * (p - 1) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [pmul_apply, mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => r x * ph y),
    Nat.sum_divisors_prime_pow hp, sum_range_succ']
  have e1 : ∀ i ∈ range (e + 1), r (p ^ (i + 1)) * ph (p ^ (e + 1) / p ^ (i + 1)) =
      1 / (p : ℚ) * ((p ^ (e - i)).totient : ℚ) := by
    intro i hi
    rw [mem_range] at hi
    simp only [r, ph, coe_mk, if_neg (pow_ne_zero _ hp.ne_zero), rad_prime_pow hp (Nat.succ_ne_zero i),
      Nat.pow_div (by omega : i + 1 ≤ e + 1) hp.pos, show e + 1 - (i + 1) = e - i by omega]
  rw [sum_congr rfl e1, ← mul_sum]
  have e2 : ∑ i ∈ range (e + 1), ((p ^ (e - i)).totient : ℚ) = (p : ℚ) ^ e := by
    rw [← sum_phi_pow hp e, ← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    congr 3
    omega
  rw [e2]
  simp only [q, r, ph, coe_mk, if_neg (pow_ne_zero _ hp.ne_zero), pow_zero, Nat.div_one,
    rad_prime_pow hp (Nat.succ_ne_zero e), if_neg one_ne_zero, Nat.totient_prime_pow_succ hp]
  simp only [rad, Nat.primeFactors_one, prod_empty]
  push_cast [Nat.cast_sub hp.one_le]
  field_simp
  ring

lemma key : (ζ : ArithmeticFunction ℚ) * g = q.pmul (r * ph) := by
  have hm1 : ((ζ : ArithmeticFunction ℚ) * g).IsMultiplicative :=
    isMultiplicative_zeta.natCast.mul g_mult
  have hm2 : (q.pmul (r * ph)).IsMultiplicative := q_mult.pmul (r_mult.mul ph_mult)
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ hm1 _ hm2]
  intro p i hp
  rcases i with _ | e
  · simp [hm1.map_one, hm2.map_one]
  · rw [lhs_pow hp, rhs_pow hp]

end OMA.S_oeis_a367865.Pf

open OMA.S_oeis_a367865.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a367865.main := by
  intro n hn
  rw [a_eq, rhs_eq n (by omega), key]
