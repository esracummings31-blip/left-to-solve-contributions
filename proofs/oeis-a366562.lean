import OMAStatements.S_oeis_a366562

namespace OMA.S_oeis_a366562.Pf
open OMA.S_oeis_a366562 Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

lemma sum_range_eq_univ (d : ℕ) [NeZero d] (F : ZMod d → ℚ) :
    ∑ x ∈ range d, F x = ∑ u : ZMod d, F u := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => F i) (k + 1)]
  apply Fintype.sum_congr
  intro i
  congr 1
  exact Fin.cast_val_eq_self i

lemma sum_range_mul (d : ℕ) [NeZero d] (F : ZMod d → ℚ) (m : ℕ) :
    ∑ x ∈ range (d * m), F x = m * ∑ u : ZMod d, F u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, sum_range_add, ih, ← sum_range_eq_univ]
    have : ∀ x ∈ range d, F ((d * m + x : ℕ) : ZMod d) = F x := by
      intro x _
      congr 1
      push_cast
      simp
    rw [sum_congr rfl this]
    push_cast; ring

lemma sum_Icc_eq_range (n : ℕ) (G : ℕ → ℚ) (hG : G 0 = G n) :
    ∑ x ∈ Icc 1 n, G x = ∑ x ∈ range n, G x := by
  have a1 : ∑ k ∈ range (n + 1), G k = ∑ k ∈ range n, G k + G n := sum_range_succ _ _
  have a2 : ∑ k ∈ range (n + 1), G k = ∑ k ∈ Icc 1 n, G k + G 0 := by
    rw [sum_range_succ', show Icc 1 n = Ico 1 (n + 1) by ext; simp, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    congr 1
    apply sum_congr rfl; intro i _; rw [add_comm]
  linarith

/-- counting pairs over `Icc 1 n` by residues mod `d`. -/
lemma sum_pairs (n d : ℕ) (hd : d ∣ n) [NeZero d] (F : ZMod d → ZMod d → ℚ) :
    ∑ p ∈ Icc 1 n ×ˢ Icc 1 n, F (p.1 : ZMod d) (p.2 : ZMod d) =
      ((n / d : ℕ) : ℚ) ^ 2 * ∑ u : ZMod d, ∑ v : ZMod d, F u v := by
  obtain ⟨m, rfl⟩ := hd
  have hd0 : d ≠ 0 := NeZero.ne d
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0), sum_product]
  have inner : ∀ x, ∑ y ∈ Icc 1 (d * m), F (x : ZMod d) (y : ZMod d) =
      m * ∑ v : ZMod d, F (x : ZMod d) v := by
    intro x
    rw [sum_Icc_eq_range _ (fun y => F (x : ZMod d) (y : ZMod d)) (by simp), sum_range_mul]
  simp only [inner]
  rw [sum_Icc_eq_range _ (fun x => (m : ℚ) * ∑ v : ZMod d, F (x : ZMod d) v) (by simp),
    sum_range_mul d (fun u => (m : ℚ) * ∑ v : ZMod d, F u v), ← mul_sum]
  ring


/-- A023900 as an arithmetic function -/
def Lg : ArithmeticFunction ℤ := ⟨fun m => if m = 0 then 0 else A023900 m, rfl⟩

lemma Lg_mult : Lg.IsMultiplicative := by
  refine ⟨by simp [Lg, A023900], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · subst hm; simp [Lg]
  by_cases hn : n = 0
  · subst hn; simp [Lg]
  simp only [Lg, coe_mk, mul_eq_zero, hm, hn, or_self, if_false, A023900]
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors]

/-- `μ(d) * d` summed -/
def Rg : ArithmeticFunction ℤ := (pmul (μ : ArithmeticFunction ℤ) (ArithmeticFunction.id : ArithmeticFunction ℤ)) * (ζ : ArithmeticFunction ℤ)

lemma Rg_apply (m : ℕ) : Rg m = ∑ d ∈ m.divisors, μ d * (d : ℤ) := by
  rw [Rg, coe_mul_zeta_apply]
  apply sum_congr rfl
  intro d _
  simp [pmul_apply]

lemma Rg_mult : Rg.IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul isMultiplicative_id.natCast).mul isMultiplicative_zeta.natCast

lemma Lg_eq_Rg : Lg = Rg := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ Lg_mult _ Rg_mult]
  intro p i hp
  rcases i with _ | e
  · simp [Lg_mult.map_one, Rg_mult.map_one]
  rw [Rg_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have hz : ∀ i ∈ range e, μ (p ^ (i + 1 + 1)) * ((p ^ (i + 1 + 1) : ℕ) : ℤ) = 0 := by
    intro i _
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega), zero_mul]
  rw [sum_eq_zero hz]
  simp only [Lg, coe_mk, pow_ne_zero _ hp.ne_zero, if_false, A023900,
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, prod_singleton, zero_add, pow_one,
    pow_zero, moebius_apply_prime hp, moebius_apply_one]
  push_cast; ring

lemma A023900_eq (m : ℕ) (hm : m ≠ 0) : A023900 m = ∑ d ∈ m.divisors, μ d * (d : ℤ) := by
  rw [← Rg_apply, ← Lg_eq_Rg]; simp [Lg, hm]

/-- number of solutions of `x^2 = y^2` mod `d` -/
noncomputable def H (d : ℕ) : ℕ := Nat.card {q : ZMod d × ZMod d // q.1 ^ 2 = q.2 ^ 2}

lemma H_mul {m n : ℕ} (h : Nat.Coprime m n) : H (m * n) = H m * H n := by
  unfold H
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let e := (ZMod.chineseRemainder h).toEquiv
  refine (Equiv.subtypeEquiv ((e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _))
    (fun q => ?_)).trans (Equiv.subtypeProdEquivProd)
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply]
  constructor
  · intro hq
    have := congrArg (ZMod.chineseRemainder h) hq
    simp only [map_pow] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro ⟨h1, h2⟩
    apply (ZMod.chineseRemainder h).injective
    simp only [map_pow]
    exact Prod.ext h1 h2


lemma H_eq_sum (d : ℕ) [NeZero d] :
    (H d : ℚ) = ∑ u : ZMod d, ∑ v : ZMod d, if u ^ 2 = v ^ 2 then (1 : ℚ) else 0 := by
  unfold H
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Fintype.sum_prod_type']
  push_cast [Finset.card_filter]
  rfl

lemma H_two : H 2 = 2 := by
  unfold H
  rw [Nat.card_eq_fintype_card]
  rfl

lemma H_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (H p : ℚ) = 2 * p - 1 := by
  have := Fact.mk hp
  rw [H_eq_sum, Finset.sum_comm]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    exact hp2 this
  have inner : ∀ v : ZMod p, (∑ u : ZMod p, if u ^ 2 = v ^ 2 then (1 : ℚ) else 0) =
      if v = 0 then 1 else 2 := by
    intro v
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun u : ZMod p => u ^ 2 = v ^ 2)) = {v, -v} := by
      ext u; simp [sq_eq_sq_iff_eq_or_eq_neg]
    rw [this]
    by_cases hv : v = 0
    · subst hv; simp
    · rw [if_neg hv, Finset.card_pair]
      · norm_num
      · intro hvv
        apply hv
        have : (2 : ZMod p) * v = 0 := by rw [two_mul]; nth_rewrite 1 [hvv]; ring
        exact (mul_eq_zero.1 this).resolve_left h2
  rw [Fintype.sum_congr _ _ inner, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  rw [Finset.filter_eq' Finset.univ (0 : ZMod p), if_pos (Finset.mem_univ _)]
  rw [Finset.filter_ne' Finset.univ (0 : ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card]
  simp only [Finset.card_singleton, nsmul_eq_mul, Nat.cast_one, mul_one]
  rw [Nat.cast_sub hp.one_le]
  push_cast; ring


lemma gcd_ne_zero' (t : ℤ) {n : ℕ} (hn : n ≠ 0) : Int.gcd t n ≠ 0 := by
  rw [Int.gcd_eq_natAbs]
  exact Nat.gcd_ne_zero_right (by simpa using hn)

lemma divisors_gcd (t : ℤ) {n : ℕ} (hn : n ≠ 0) :
    (Int.gcd t n).divisors = n.divisors.filter (fun d : ℕ => (d : ℤ) ∣ t) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, Int.gcd_eq_natAbs, Int.natAbs_natCast,
    Nat.dvd_gcd_iff, Int.ofNat_dvd_left]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hn⟩, h1⟩
  · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_right hn⟩

lemma main_chain (n : ℕ) (hn : n ≠ 0) :
    (n : ℚ) * a n = ∑ d ∈ n.divisors, (μ d : ℚ) * d * ((n / d : ℕ) : ℚ) ^ 2 * H d := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  set P := Icc 1 n ×ˢ Icc 1 n
  set t : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2
  have s1 : ∑ k ∈ Icc 1 n, (T n k : ℚ) * (A023900 k : ℚ) =
      ∑ p ∈ P, (A023900 (Int.gcd (t p) n) : ℚ) := by
    rw [← sum_fiberwise_of_maps_to (s := P) (t := Icc 1 n) (g := fun p => Int.gcd (t p) n)]
    · apply sum_congr rfl
      intro k _
      rw [sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, nsmul_eq_mul]
      rfl
    · intro p _
      have h0 := gcd_ne_zero' (t p) hn
      have h1 : Int.gcd (t p) n ∣ n := by
        have := Int.gcd_dvd_right (a := t p) (b := (n : ℤ))
        exact_mod_cast this
      simp only [mem_Icc]
      exact ⟨Nat.pos_of_ne_zero h0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1⟩
  have s2 : ∀ p ∈ P, (A023900 (Int.gcd (t p) n) : ℚ) = ∑ d ∈ n.divisors,
      (μ d : ℚ) * d * (if ((p.1 : ZMod d)) ^ 2 = ((p.2 : ZMod d)) ^ 2 then 1 else 0) := by
    intro p _
    rw [A023900_eq _ (gcd_ne_zero' (t p) hn), divisors_gcd _ hn, sum_filter]
    push_cast
    apply sum_congr rfl
    intro d _
    have e : (d : ℤ) ∣ t p ↔ ((p.1 : ZMod d)) ^ 2 = ((p.2 : ZMod d)) ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [t]
      push_cast
      exact sub_eq_zero
    by_cases h : (d : ℤ) ∣ t p
    · rw [if_pos h, if_pos (e.1 h)]; ring
    · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]; ring
  rw [a, mul_div_cancel₀ _ hnq, s1, sum_congr rfl s2, sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have : NeZero d := ⟨hd0⟩
  rw [← mul_sum, sum_pairs n d (Nat.dvd_of_mem_divisors hd)
    (fun u v => if u ^ 2 = v ^ 2 then (1 : ℚ) else 0), H_eq_sum]
  ring


noncomputable def Hq : ArithmeticFunction ℚ := ⟨fun d => if d = 0 then 0 else (H d : ℚ), rfl⟩

lemma H_one : H 1 = 1 := by
  unfold H; rw [Nat.card_eq_fintype_card]; rfl

lemma Hq_mult : Hq.IsMultiplicative := by
  refine ⟨by simp [Hq, H_one], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · subst hm; simp [Hq]
  by_cases hn : n = 0
  · subst hn; simp [Hq]
  simp only [Hq, coe_mk, mul_eq_zero, hm, hn, or_self, if_false, H_mul h]
  push_cast; ring

noncomputable def K : ArithmeticFunction ℚ :=
  pmul (μ : ArithmeticFunction ℚ) Hq * (ArithmeticFunction.id : ArithmeticFunction ℚ)

lemma K_mult : K.IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul Hq_mult).mul isMultiplicative_id.natCast

lemma a_eq_K (n : ℕ) (hn : n ≠ 0) : a n = K n := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h := main_chain n hn
  rw [K, mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => pmul (μ : ArithmeticFunction ℚ) Hq x *
    (ArithmeticFunction.id : ArithmeticFunction ℚ) y)]
  apply mul_left_cancel₀ hnq
  rw [h, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [ArithmeticFunction.pmul_apply, intCoe_apply, natCoe_apply, id_apply]
  simp only [Hq, coe_mk, if_neg hd0]
  have : (n : ℚ) = d * ((n / d : ℕ) : ℚ) := by exact_mod_cast hdn.symm
  rw [this]; ring

noncomputable def t1 : ArithmeticFunction ℚ :=
  ⟨fun n => if n % 2 = 1 then (n.totient : ℚ) * (-1) ^ n.primeFactors.card else 0, by simp⟩

lemma t1_mult : t1.IsMultiplicative := by
  refine ⟨by simp [t1], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · subst hm; simp [t1]
  by_cases hn : n = 0
  · subst hn; simp [t1]
  simp only [t1, coe_mk, Nat.totient_mul h, h.primeFactors_mul,
    card_union_of_disjoint h.disjoint_primeFactors, pow_add]
  rw [Nat.mul_mod]
  have hm2 := Nat.mod_two_eq_zero_or_one m
  have hn2 := Nat.mod_two_eq_zero_or_one n
  rcases hm2 with h1 | h1 <;> rcases hn2 with h2 | h2 <;> simp [h1, h2] <;> ring

lemma t1_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    t1 (p ^ (e + 1)) = if p = 2 then 0 else -((p : ℚ) ^ e * (p - 1)) := by
  simp only [t1, coe_mk, Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, card_singleton,
    pow_one, Nat.totient_prime_pow_succ hp]
  by_cases h2 : p = 2
  · subst h2; simp [Nat.pow_mod]
  · have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left h2
    rw [if_neg h2, if_pos (by rw [Nat.pow_mod, hodd]; simp)]
    push_cast [Nat.cast_sub hp.one_le]; ring

lemma K_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    K (p ^ (e + 1)) = (p : ℚ) ^ (e + 1) - (H p : ℚ) * (p : ℚ) ^ e := by
  rw [K, mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => pmul (μ : ArithmeticFunction ℚ) Hq x *
    (ArithmeticFunction.id : ArithmeticFunction ℚ) y), Nat.sum_divisors_prime_pow hp,
    sum_range_succ', sum_range_succ']
  have hz : ∀ i ∈ range e, pmul (μ : ArithmeticFunction ℚ) Hq (p ^ (i + 1 + 1)) *
      (ArithmeticFunction.id : ArithmeticFunction ℚ) (p ^ (e + 1) / p ^ (i + 1 + 1)) = 0 := by
    intro i _
    rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  rw [sum_eq_zero hz, ArithmeticFunction.pmul_apply, ArithmeticFunction.pmul_apply, intCoe_apply,
    intCoe_apply, natCoe_apply, natCoe_apply, id_apply, id_apply]
  simp only [Hq, coe_mk, zero_add, pow_one,
    pow_zero, moebius_apply_prime hp, moebius_apply_one, if_neg hp.ne_zero, if_neg one_ne_zero,
    H_one, Nat.div_one]
  rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
  push_cast; ring

lemma K_eq_t1 : K = t1 := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ K_mult _ t1_mult]
  intro p i hp
  rcases i with _ | e
  · simp [K_mult.map_one, t1_mult.map_one]
  rw [K_pow hp, t1_pow hp]
  by_cases h2 : p = 2
  · subst h2; rw [H_two, if_pos rfl]; push_cast; ring
  · rw [H_odd_prime hp h2, if_neg h2]; ring

lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    a n = if n % 2 = 1 then (n.totient : ℚ) * (-1) ^ n.primeFactors.card else 0 := by
  rw [a_eq_K n (by omega), K_eq_t1]; rfl


def O : ArithmeticFunction ℚ := ⟨fun d => (oddPart d : ℚ), by simp [oddPart]⟩

lemma O_mult : O.IsMultiplicative := by
  refine ⟨by simp [O, oddPart], ?_⟩
  intro m n _
  simp only [O, coe_mk, oddPart, Nat.ordCompl_mul]
  push_cast; ring

lemma oddPart_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    oddPart (p ^ k) = if p = 2 then 1 else p ^ k := by
  unfold oddPart
  rw [hp.factorization_pow]
  by_cases h2 : p = 2
  · subst h2; simp
  · rw [if_neg h2, Finsupp.single_eq_of_ne (Ne.symm h2)]; simp

def sg : ArithmeticFunction ℚ := ⟨fun n => if n = 0 then 0 else (-1) ^ n.primeFactors.card, rfl⟩

lemma sg_mult : sg.IsMultiplicative := by
  refine ⟨by simp [sg], ?_⟩
  intro m n h
  by_cases hm : m = 0
  · subst hm; simp [sg]
  by_cases hn : n = 0
  · subst hn; simp [sg]
  simp only [sg, coe_mk, mul_eq_zero, hm, hn, or_self, if_false, h.primeFactors_mul,
    card_union_of_disjoint h.disjoint_primeFactors, pow_add]

lemma Om_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (O * (μ : ArithmeticFunction ℚ)) (p ^ (e + 1)) =
      (oddPart (p ^ (e + 1)) : ℚ) - (oddPart (p ^ e) : ℚ) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y => O x * (μ : ArithmeticFunction ℚ) y),
    Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have hz : ∀ i ∈ range e, O (p ^ (e + 1) / p ^ (i + 1 + 1)) *
      (μ : ArithmeticFunction ℚ) (p ^ (i + 1 + 1)) = 0 := by
    intro i _
    rw [intCoe_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  rw [sum_eq_zero hz, intCoe_apply, intCoe_apply]
  simp only [O, coe_mk, zero_add, pow_one, pow_zero, moebius_apply_prime hp, moebius_apply_one,
    Nat.div_one]
  rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
  push_cast; ring

lemma sgOm_eq_t1 : pmul sg (O * (μ : ArithmeticFunction ℚ)) = t1 := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
    (sg_mult.pmul (O_mult.mul isMultiplicative_moebius.intCast)) _ t1_mult]
  intro p i hp
  rcases i with _ | e
  · simp [(sg_mult.pmul (O_mult.mul isMultiplicative_moebius.intCast)).map_one, t1_mult.map_one]
  rw [ArithmeticFunction.pmul_apply, Om_pow hp, t1_pow hp, oddPart_pow hp, oddPart_pow hp]
  simp only [sg, coe_mk, pow_ne_zero _ hp.ne_zero, if_false,
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, card_singleton, pow_one]
  by_cases h2 : p = 2
  · simp [h2]
  · simp only [if_neg h2]; push_cast; ring

lemma part3 (n : ℕ) (hn : 1 ≤ n) : a n = (-1) ^ n.primeFactors.card *
    ∑ d ∈ n.divisors, (μ (n / d) : ℚ) * (oddPart d : ℚ) := by
  have h : (pmul sg (O * (μ : ArithmeticFunction ℚ))) n = t1 n := by rw [sgOm_eq_t1]
  rw [part1 n hn]
  change t1 n = _
  rw [← h, ArithmeticFunction.pmul_apply, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => O x * (μ : ArithmeticFunction ℚ) y)]
  simp only [sg, coe_mk, if_neg (show n ≠ 0 by omega), intCoe_apply, O]
  congr 1
  apply sum_congr rfl
  intro d _
  ring

lemma part2 (n : ℕ) (hn : 1 ≤ n) :
    a n = (-1) ^ n.primeFactors.card * (2 * (n.totient : ℚ) - ((2 * n).totient : ℚ)) := by
  rw [part1 n hn]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_neg (by omega), Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega)]
    push_cast; ring
  · rw [if_pos h, Nat.totient_mul (Nat.coprime_two_left.2 (Nat.odd_iff.2 h)), Nat.totient_two]
    push_cast; ring

end OMA.S_oeis_a366562.Pf

open OMA.S_oeis_a366562.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a366562.main := by
  refine ⟨part1, part2, part3, fun n hn => ?_, fun n => ?_⟩
  · rw [part1 (2 * n) (by omega), if_neg (by omega)]
  · rw [part1 (2 * n + 1) (by omega), if_pos (by omega)]; ring
