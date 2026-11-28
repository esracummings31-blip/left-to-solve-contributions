import OMAStatements.S_oeis_a191161

namespace OMA.A191161
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def toAF (g : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else g n, by simp⟩
lemma toAF_apply (g : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) : toAF g n = g n := by simp [toAF, hn]

def Phi : ArithmeticFunction ℤ := ⟨fun n => (Nat.totient n : ℤ), by simp⟩
def I : ArithmeticFunction ℤ := ⟨fun n => (n : ℤ), by simp⟩
def M : ArithmeticFunction ℤ := pmul μ I
abbrev Z : ArithmeticFunction ℤ := (ζ : ArithmeticFunction ℤ)
def T : ArithmeticFunction ℤ := 2 * Phi - I
def D : ArithmeticFunction ℤ := 2 - Z

lemma Phi_apply (n : ℕ) : Phi n = (Nat.totient n : ℤ) := rfl
lemma I_apply (n : ℕ) : I n = (n : ℤ) := rfl

lemma conv (X Y : ArithmeticFunction ℤ) (n : ℕ) :
    (X * Y) n = ∑ d ∈ n.divisors, X d * Y (n / d) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => X x * Y y)]

lemma sub_apply' (X Y : ArithmeticFunction ℤ) (n : ℕ) : (X - Y) n = X n - Y n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, ← sub_eq_add_neg]

lemma two_apply (n : ℕ) : (2 : ArithmeticFunction ℤ) n = if n = 1 then 2 else 0 := by
  rw [show (2 : ArithmeticFunction ℤ) = 1 + 1 by norm_num, ArithmeticFunction.add_apply, one_apply]
  split_ifs <;> norm_num

lemma T_apply (n : ℕ) : T n = 2 * (Nat.totient n : ℤ) - n := by
  simp only [T, sub_apply', I_apply]
  rw [show (2 : ArithmeticFunction ℤ) * Phi = Phi + Phi by ring, ArithmeticFunction.add_apply, Phi_apply]; ring

lemma hPhiZ : Phi * Z = I := by
  ext n
  rw [coe_mul_zeta_apply, I_apply]
  simp only [Phi_apply]
  exact_mod_cast Nat.sum_totient n

lemma sum_mu (n : ℕ) : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  have h : ((μ : ArithmeticFunction ℤ) * Z) n = (1 : ArithmeticFunction ℤ) n := by
    rw [moebius_mul_coe_zeta]
  rwa [coe_mul_zeta_apply, one_apply] at h

lemma hMI : M * I = 1 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [mul_apply]
  have : ∀ x ∈ n.divisorsAntidiagonal, M x.1 * I x.2 = (n : ℤ) * μ x.1 := by
    intro x hx
    have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
    simp only [M, pmul_apply, I_apply]
    rw [← h]; push_cast; ring
  rw [sum_congr rfl this, ← mul_sum,
    Nat.sum_divisorsAntidiagonal (fun x _ => μ x), sum_mu n, one_apply]
  split_ifs with h <;> simp [h]

lemma hZmu : Z * μ = 1 := by rw [mul_comm]; exact moebius_mul_coe_zeta

lemma hPhi : Phi = I * μ := by
  calc Phi = Phi * (Z * μ) := by rw [hZmu, mul_one]
    _ = (Phi * Z) * μ := by ring
    _ = I * μ := by rw [hPhiZ]

lemma hT : T = I * D * μ := by
  unfold T D
  calc 2 * Phi - I = 2 * Phi - I * (Z * μ) := by rw [hZmu, mul_one]
    _ = I * (2 - Z) * μ := by rw [hPhi]; ring

/-- divisor sum split -/
lemma split {n : ℕ} (hn : 0 < n) (f : ℕ → ℤ) :
    ∑ d ∈ n.divisors, f d = ∑ d ∈ n.properDivisors, f d + f n := by
  rw [← Nat.insert_self_properDivisors (by omega), sum_insert Nat.self_notMem_properDivisors, add_comm]

lemma uniq {X Y : ArithmeticFunction ℤ} (hX : X * T = 1) (hY : Y * T = 1) : X = Y := by
  calc X = X * (Y * T) := by rw [hY, mul_one]
    _ = (X * T) * Y := by ring
    _ = Y := by rw [hX, one_mul]


def S : ArithmeticFunction ℤ := ⟨fun n => (ArithmeticFunction.sigma 1 n : ℤ), by simp⟩
def U : ArithmeticFunction ℤ := 2 * I - S
lemma S_apply (n : ℕ) : S n = (ArithmeticFunction.sigma 1 n : ℤ) := rfl

lemma U_apply (n : ℕ) : U n = 2 * (n : ℤ) - (ArithmeticFunction.sigma 1 n : ℤ) := by
  simp only [U, sub_apply', S_apply]
  rw [show (2 : ArithmeticFunction ℤ) * I = I + I by ring, ArithmeticFunction.add_apply, I_apply]; ring

lemma hS : S = I * Z := by
  ext n
  rw [coe_mul_zeta_apply, S_apply, ArithmeticFunction.sigma_one_apply]
  simp only [I_apply]; push_cast; rfl

lemma hU : U = I * D := by
  unfold U D; rw [hS]; ring

lemma inv_of_rec (X : ArithmeticFunction ℤ) (hX1 : X 1 = 1) (a : ℕ → ℤ) (ha1 : a 1 = 1)
    (ha : ∀ n : ℕ, 2 ≤ n → a n = -∑ d ∈ n.properDivisors, X (n / d) * a d) :
    toAF a * X = 1 := by
  ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [conv, split hm, one_apply, Nat.div_self hm, toAF_apply a (by omega), hX1]
  have hp : ∀ d ∈ m.properDivisors, toAF a d * X (m / d) = X (m / d) * a d := by
    intro d hd
    rw [toAF_apply a (Nat.ne_of_gt (Nat.pos_of_mem_properDivisors hd)), mul_comm]
  rw [sum_congr rfl hp]
  rcases eq_or_ne m 1 with rfl | h1
  · simp [ha1]
  · rw [ha m (by omega)]; simp [h1]

lemma at_n (X Y : ArithmeticFunction ℤ) (x y : ℕ → ℤ) (hx : ∀ d, d ≠ 0 → X d = x d)
    (hy : ∀ d, d ≠ 0 → Y d = y d) (n : ℕ) :
    (X * Y) n = ∑ d ∈ n.divisors, x d * y (n / d) := by
  rw [conv]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hq : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_ne_zero hd0)).ne'
  rw [hx d hd0, hy _ hq]

lemma uniqU {X Y : ArithmeticFunction ℤ} (hX : X * U = 1) (hY : Y * U = 1) : X = Y := by
  calc X = X * (Y * U) := by rw [hY, mul_one]
    _ = (X * U) * Y := by ring
    _ = Y := by rw [hX, one_mul]


lemma uniqD {X : ArithmeticFunction ℤ} (H' : ArithmeticFunction ℤ) (hHD : H' * D = 1)
    (hX : X * D = S) : X = S * H' := by
  calc X = X * (H' * D) := by rw [hHD, mul_one]
    _ = (X * D) * H' := by ring
    _ = S * H' := by rw [hX]

theorem sol : type_of% @OMA.S_oeis_a191161.main := by
  intro a B H e ha hB hH he n hn
  have hE : toAF e * T = 1 := inv_of_rec T (by simp [T_apply]) e he.1 (fun m hm => by
    rw [he.2 m hm]; congr 1; exact sum_congr rfl fun d _ => by rw [T_apply])
  have hAD : toAF a * D = S := by
    ext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [D, mul_sub, sub_apply', coe_mul_zeta_apply, split hm,
      show toAF a * 2 = toAF a + toAF a by ring, ArithmeticFunction.add_apply,
      toAF_apply a (by omega), S_apply]
    have hp : ∀ d ∈ m.properDivisors, toAF a d = a d := fun d hd =>
      toAF_apply a (Nat.ne_of_gt (Nat.pos_of_mem_properDivisors hd))
    rw [sum_congr rfl hp]
    have := ha m hm; linarith
  have hHD : toAF H * D = 1 := by
    ext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [D, mul_sub, sub_apply', coe_mul_zeta_apply, split hm, one_apply,
      show toAF H * 2 = toAF H + toAF H by ring, ArithmeticFunction.add_apply,
      toAF_apply H (by omega)]
    have hp : ∀ d ∈ m.properDivisors, toAF H d = H d := fun d hd =>
      toAF_apply H (Nat.ne_of_gt (Nat.pos_of_mem_properDivisors hd))
    rw [sum_congr rfl hp]
    rcases eq_or_ne m 1 with rfl | h1
    · simp [hH.1]
    · rw [if_neg h1]; have := hH.2 m (by omega); linarith
  have hBD : toAF B * D = Z := by
    ext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [D, mul_sub, sub_apply', coe_mul_zeta_apply, split hm,
      show toAF B * 2 = toAF B + toAF B by ring, ArithmeticFunction.add_apply,
      toAF_apply B (by omega), natCoe_apply, zeta_apply, if_neg (by omega)]
    have hp : ∀ d ∈ m.properDivisors, toAF B d = B d := fun d hd =>
      toAF_apply B (Nat.ne_of_gt (Nat.pos_of_mem_properDivisors hd))
    rw [sum_congr rfl hp]
    rcases eq_or_ne m 1 with rfl | h1
    · simp [hB.1]
    · have := hB.2 m (by omega); push_cast; linarith
  have hA := uniqD (toAF H) hHD hAD
  have h1 : I * toAF B = S * toAF H := uniqD (toAF H) hHD (by rw [mul_assoc, hBD, hS])
  have h3 : I * I * toAF e = S * toAF H := uniqD (toAF H) hHD (by
    calc I * I * toAF e * D = I * I * toAF e * D * (Z * μ) := by rw [hZmu, mul_one]
      _ = I * Z * (toAF e * (I * D * μ)) := by ring
      _ = S := by rw [← hT, hE, ← hS, mul_one])
  have hII : ∀ d, d ≠ 0 → (I * I) d = (d : ℤ) * (d.divisors.card : ℤ) := by
    intro d _
    rw [conv]
    rw [sum_congr rfl (g := fun _ => (d : ℤ)) (fun x hx => by
      simp only [I_apply]
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hx)])]
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hn0 : n ≠ 0 := by omega
  have ga := toAF_apply a hn0
  refine ⟨?_, ?_, ?_⟩
  · rw [← ga, hA, ← h1]
    exact at_n _ _ (fun d => (d : ℤ)) B (fun d _ => rfl) (fun d hd => toAF_apply B hd) n
  · rw [← ga, hA]
    exact at_n _ _ (fun d => (ArithmeticFunction.sigma 1 d : ℤ)) H (fun d _ => rfl)
      (fun d hd => toAF_apply H hd) n
  · rw [← ga, hA, ← h3]
    exact at_n _ _ (fun d => (d : ℤ) * (d.divisors.card : ℤ)) e hII
      (fun d hd => toAF_apply e hd) n

end OMA.A191161

theorem OMA.solution : type_of% @OMA.S_oeis_a191161.main := OMA.A191161.sol
