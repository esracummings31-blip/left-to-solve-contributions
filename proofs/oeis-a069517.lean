import OMAStatements.S_oeis_a069517

namespace OMA.A069517
open OMA.S_oeis_a069517 ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- The head stays at positions `≥ b` during the first `k` steps from `c`. -/
def Safe (b : ℤ) (c : Cfg) (k : ℕ) : Prop := ∀ s < k, b ≤ (step^[s] c).pos

lemma safe_add {b : ℤ} {c : Cfg} {k₁ k₂ : ℕ} (h₁ : Safe b c k₁) (h₂ : Safe b (step^[k₁] c) k₂) :
    Safe b c (k₂ + k₁) := by
  intro s hs
  by_cases h : s < k₁
  · exact h₁ s h
  · obtain ⟨r, rfl⟩ : ∃ r, s = r + k₁ := ⟨s - k₁, by omega⟩
    rw [Function.iterate_add_apply]
    exact h₂ r (by omega)

lemma safe_one {b : ℤ} {c : Cfg} (h : b ≤ c.pos) : Safe b c 1 := by
  intro s hs
  obtain rfl : s = 0 := by omega
  simpa using h

lemma safe_mono {b b' : ℤ} {c : Cfg} {k : ℕ} (hb : b' ≤ b) (h : Safe b c k) : Safe b' c k :=
  fun s hs => le_trans hb (h s hs)

lemma iter_add (k₁ k₂ : ℕ) (c : Cfg) : step^[k₂ + k₁] c = step^[k₂] (step^[k₁] c) :=
  Function.iterate_add_apply _ _ _ _

/-- Walking left in state 0 over `m` blank cells. -/
lemma walk (m : ℕ) : ∀ (p : ℤ) (t : ℤ → Bool), (∀ q, p ≤ q → q < p + m → t q = false) →
    step^[m] ⟨0, p, t⟩ = ⟨0, p + m, t⟩ ∧ Safe p ⟨0, p, t⟩ m := by
  induction m with
  | zero => intro p t _; exact ⟨by simp, fun s hs => absurd hs (by omega)⟩
  | succ m ih =>
    intro p t ht
    have hp : t p = false := ht p le_rfl (by push_cast; omega)
    have h1 : step ⟨0, p, t⟩ = ⟨0, p + 1, t⟩ := by
      simp only [step, hp]
      congr 1
      rw [← hp, Function.update_eq_self]
    obtain ⟨e, s⟩ := ih (p + 1) t (fun q h1 h2 => ht q (by omega) (by push_cast at h2 ⊢; omega))
    have e' : step^[m + 1] ⟨0, p, t⟩ = step^[m] (step^[1] ⟨0, p, t⟩) := iter_add 1 m _
    refine ⟨?_, ?_⟩
    · rw [e', Function.iterate_one, h1, e]; congr 1; push_cast; ring
    · have := safe_add (k₁ := 1) (k₂ := m) (safe_one (b := p) (c := ⟨0, p, t⟩) le_rfl)
        (by rw [Function.iterate_one, h1]; exact safe_mono (by omega) s)
      exact this

/-- Number of steps of the counting phase on `j` cells. -/
def h : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * h j + j + 3

/-- The counting phase: state 1 entering a block of `j` blank cells `b, …, b+j-1` from the
anchor `b + j` (a 1), until the head leaves the block to the right. -/
lemma count (j : ℕ) : ∀ (b : ℤ) (t : ℤ → Bool), (∀ q, b ≤ q → q < b + j → t q = false) →
    t (b + j) = true →
    step^[h j] ⟨1, b + j - 1, t⟩ = ⟨1, b - 1, t⟩ ∧ Safe b ⟨1, b + j - 1, t⟩ (h j) := by
  induction j with
  | zero => intro b t _ _; exact ⟨by simp [h], fun s hs => absurd hs (by simp [h])⟩
  | succ j ih =>
    intro b t hz ha
    have hb : t b = false := hz b le_rfl (by push_cast; omega)
    -- first sub-count on cells b+1 .. b+j
    obtain ⟨e1, s1⟩ := ih (b + 1) t (fun q h1 h2 => hz q (by omega) (by push_cast at h2 ⊢; omega))
      (by rw [← ha]; congr 1; push_cast; ring)
    have c0 : (⟨1, b + ↑(j + 1) - 1, t⟩ : Cfg) = ⟨1, b + 1 + ↑j - 1, t⟩ := by
      congr 1; push_cast; ring
    -- one step: write 1 at b, move left
    set t1 := Function.update t b true with ht1
    have st1 : step ⟨1, b + 1 - 1, t⟩ = ⟨0, b + 1, t1⟩ := by
      have : b + 1 - 1 = b := by ring
      simp only [step, this, hb]
      rfl
    -- walk over cells b+1 .. b+j
    have hz1 : ∀ q, b + 1 ≤ q → q < b + 1 + j → t1 q = false := by
      intro q h1 h2
      rw [ht1, Function.update_of_ne (by omega)]
      exact hz q (by omega) (by push_cast; omega)
    obtain ⟨e2, s2⟩ := walk j (b + 1) t1 hz1
    -- anchor
    have ha1 : t1 (b + 1 + j) = true := by
      rw [ht1, Function.update_of_ne (by omega)]; rw [← ha]; congr 1; push_cast; ring
    have st2 : step ⟨0, b + 1 + j, t1⟩ = ⟨1, b + 1 + j - 1, t1⟩ := by
      simp only [step, ha1]
      congr 1
      rw [Function.update_eq_self_iff, ← ha1]
    obtain ⟨e3, s3⟩ := ih (b + 1) t1 hz1 ha1
    -- final step: read 1 at b, write 0, move right
    have st3 : step ⟨1, b + 1 - 1, t1⟩ = ⟨1, b - 1, t⟩ := by
      have : b + 1 - 1 = b := by ring
      have hb1 : t1 b = true := by rw [ht1, Function.update_self]
      simp only [step, this, hb1]
      congr 1
      rw [ht1, Function.update_idem, ← hb, Function.update_eq_self]
    have key : h (j + 1) = 1 + (h j + (1 + (j + (1 + h j)))) := by simp [h]; ring
    -- chain
    have E1 : step^[1 + h j] ⟨1, b + 1 + ↑j - 1, t⟩ = ⟨0, b + 1, t1⟩ := by
      rw [iter_add, e1, Function.iterate_one, st1]
    have E2 : step^[j + (1 + h j)] ⟨1, b + 1 + ↑j - 1, t⟩ = ⟨0, b + 1 + j, t1⟩ := by
      rw [iter_add, E1, e2]
    have E3 : step^[1 + (j + (1 + h j))] ⟨1, b + 1 + ↑j - 1, t⟩ = ⟨1, b + 1 + j - 1, t1⟩ := by
      rw [iter_add, E2, Function.iterate_one, st2]
    have E4 : step^[h j + (1 + (j + (1 + h j)))] ⟨1, b + 1 + ↑j - 1, t⟩ = ⟨1, b + 1 - 1, t1⟩ := by
      rw [iter_add, E3, e3]
    refine ⟨?_, ?_⟩
    · rw [c0, key, iter_add, E4, Function.iterate_one, st3]
    · rw [c0, key]
      refine safe_add (safe_add (safe_add (safe_add (safe_add
        (safe_mono (b' := b) (by omega) s1) ?_) ?_) ?_) ?_) ?_
      · rw [e1]; exact safe_one (by simp)
      · rw [E1]; exact safe_mono (by omega) s2
      · rw [E2]; exact safe_one (by simp; omega)
      · rw [E3]; exact safe_mono (by omega) s3
      · rw [E4]; exact safe_one (by simp)


lemma h_eq (j : ℕ) : h j + j + 4 = 2 ^ (j + 2) := by
  induction j with
  | zero => simp [h]
  | succ j ih => simp only [h, pow_succ] at ih ⊢; omega

lemma halt (e k : ℕ) (hk : Odd k) : IsHaltTime (2 ^ e * k) (h e + (1 + e)) := by
  set n := 2 ^ e * k
  set t0 := (init n).tape with ht0
  have hz : ∀ q, (0 : ℤ) ≤ q → q < 0 + (e : ℤ) → t0 q = false := by
    intro q h1 h2
    simp only [ht0, init, h1, if_true, n, Nat.testBit_two_pow_mul]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega
  have ha : t0 (0 + (e : ℤ)) = true := by
    simp only [ht0, init, n, Nat.testBit_two_pow_mul, zero_add, Nat.cast_nonneg, if_true,
      Int.toNat_natCast, ge_iff_le, le_refl, decide_true, Bool.true_and, Nat.sub_self]
    rw [Nat.testBit_zero]; simpa [Nat.odd_iff] using hk
  have hi : init n = ⟨0, 0, t0⟩ := rfl
  obtain ⟨e1, s1⟩ := walk e 0 t0 hz
  have st : step ⟨0, 0 + e, t0⟩ = ⟨1, 0 + e - 1, t0⟩ := by
    simp only [step, ha]
    congr 1
    rw [Function.update_eq_self_iff, ha]
  obtain ⟨e2, s2⟩ := count e 0 t0 hz ha
  have E1 : step^[1 + e] ⟨0, 0, t0⟩ = ⟨1, 0 + e - 1, t0⟩ := by
    rw [iter_add, e1, Function.iterate_one, st]
  have E2 : run n (h e + (1 + e)) = ⟨1, 0 - 1, t0⟩ := by
    rw [run, hi, iter_add, E1, e2]
  refine ⟨by rw [E2]; simp, ?_⟩
  have S := safe_add (safe_add s1 (by rw [e1]; exact safe_one (by simp))) (by rw [E1]; exact s2)
  intro s hs
  have := S s hs
  rwa [run, hi]

/-- `c ↦ (-1)^(c+1)` as an arithmetic function. -/
def sgn : ArithmeticFunction ℤ := ⟨fun c => if c = 0 then 0 else (-1) ^ (c + 1), by simp⟩

lemma sgn_apply {c : ℕ} (hc : c ≠ 0) : sgn c = (-1) ^ (c + 1) := by
  simp [sgn, hc]

lemma sgn_mult : sgn.IsMultiplicative := by
  refine ⟨by simp [sgn], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sgn]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sgn]
  rw [sgn_apply (by positivity), sgn_apply (by omega), sgn_apply (by omega)]
  rcases Nat.even_or_odd m with h1 | h1 <;> rcases Nat.even_or_odd n with h2 | h2
  · exfalso
    have h1' := even_iff_two_dvd.mp h1
    have h2' := even_iff_two_dvd.mp h2
    have := Nat.dvd_gcd h1' h2'
    rw [hmn] at this
    omega
  · rw [(h1.mul_right n).add_one.neg_one_pow, h1.add_one.neg_one_pow, h2.add_one.neg_one_pow]; simp
  · rw [(h2.mul_left m).add_one.neg_one_pow, h1.add_one.neg_one_pow, h2.add_one.neg_one_pow]; simp
  · rw [(h1.mul h2).add_one.neg_one_pow, h1.add_one.neg_one_pow, h2.add_one.neg_one_pow]; simp

/-- `A069517` as an arithmetic function. -/
def A : ArithmeticFunction ℤ := sgn.pmul μ * (ζ : ArithmeticFunction ℤ)

lemma A_apply (d : ℕ) : A d = a d := by
  rw [A, coe_mul_zeta_apply, a]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [pmul_apply, sgn_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hc))]

lemma A_mult : A.IsMultiplicative :=
  (sgn_mult.pmul isMultiplicative_moebius).mul isMultiplicative_zeta.natCast

/-- The summand `a(d)^2 φ(d)`. -/
def F : ArithmeticFunction ℤ := ⟨fun d => A d ^ 2 * (d.totient : ℤ), by simp⟩

lemma F_apply (d : ℕ) : F d = A d ^ 2 * (d.totient : ℤ) := rfl

lemma F_mult : F.IsMultiplicative := by
  refine ⟨by simp [F_apply, A_mult.map_one], fun {m n} hmn => ?_⟩
  simp only [F_apply, A_mult.map_mul_of_coprime hmn, Nat.totient_mul hmn]
  push_cast; ring

def S : ArithmeticFunction ℤ := F * (ζ : ArithmeticFunction ℤ)

lemma S_mult : S.IsMultiplicative := F_mult.mul isMultiplicative_zeta.natCast

lemma A_prime_pow {p : ℕ} (hp : p.Prime) (x : ℕ) (hx : 1 ≤ x) : A (p ^ x) = 1 + sgn p * -1 := by
  rw [A, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  induction x with
  | zero => omega
  | succ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx'
    · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pmul_apply, pmul_apply,
        moebius_apply_prime hp, sgn_apply one_ne_zero]
      simp
    · rw [Finset.sum_range_succ, ih hx', pmul_apply, moebius_apply_prime_pow hp (by omega),
        if_neg (by omega)]
      ring

lemma S_odd_prime_pow {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (i : ℕ) : S (p ^ i) = 1 := by
  rw [S, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [F_apply, A_mult.map_one]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, F_apply, A_prime_pow hp _ (by omega),
      sgn_apply hp.ne_zero, (hp.odd_of_ne_two h2).add_one.neg_one_pow]
    simp

lemma S_odd {k : ℕ} (hk : Odd k) : S k = 1 := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  rw [S_mult.multiplicative_factorization _ hk0]
  apply Finset.prod_eq_one
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization k ▸ hp)
  have hpd : p ∣ k := Nat.dvd_of_mem_primeFactors (Nat.support_factorization k ▸ hp)
  apply S_odd_prime_pow hpp
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr hpd)

lemma S_two_pow (e : ℕ) : S (2 ^ e) + 3 = 2 ^ (e + 2) := by
  rw [S, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow Nat.prime_two]
  induction e with
  | zero => simp [F_apply, A_mult.map_one]
  | succ e ih =>
    rw [Finset.sum_range_succ, F_apply, A_prime_pow Nat.prime_two _ (by omega),
      sgn_apply (by norm_num), Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp only [Nat.add_sub_cancel]
    push_cast
    norm_num
    linear_combination ih

lemma sum_eq (e k : ℕ) (hk : Odd k) :
    ∑ d ∈ (2 ^ e * k).divisors, a d ^ 2 * (d.totient : ℤ) + 3 = 2 ^ (e + 2) := by
  have hc : Nat.Coprime (2 ^ e) k := (Nat.coprime_two_left.mpr hk).pow_left e
  have : ∑ d ∈ (2 ^ e * k).divisors, a d ^ 2 * (d.totient : ℤ) = S (2 ^ e * k) := by
    rw [S, coe_mul_zeta_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [F_apply, A_apply]
  rw [this, S_mult.map_mul_of_coprime hc, S_odd hk, mul_one, S_two_pow]

theorem solution_main : ∀ n : ℕ, 1 ≤ n →
    ∃ t : ℕ, IsHaltTime n t ∧ (t : ℤ) = ∑ d ∈ n.divisors, a d ^ 2 * (d.totient : ℤ) := by
  intro n hn
  obtain ⟨e, k, hk, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  refine ⟨h e + (1 + e), halt e k hk, ?_⟩
  have h1 := sum_eq e k hk
  have h2 : ((h e + e + 4 : ℕ) : ℤ) = ((2 ^ (e + 2) : ℕ) : ℤ) := congrArg _ (h_eq e)
  push_cast at h1 h2 ⊢
  linarith

end OMA.A069517

theorem OMA.solution : type_of% @OMA.S_oeis_a069517.main := OMA.A069517.solution_main
