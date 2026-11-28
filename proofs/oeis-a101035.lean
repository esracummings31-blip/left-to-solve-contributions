import OMAStatements.S_oeis_a101035

namespace OMA.A101035
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def Pf : ArithmeticFunction ℤ :=
  ⟨fun n => ∑ k ∈ Icc 1 n, ((Nat.gcd k n : ℕ) : ℤ), by simp⟩
def Phi : ArithmeticFunction ℤ := ⟨fun n => (Nat.totient n : ℤ), by simp⟩
def I : ArithmeticFunction ℤ := ⟨fun n => (n : ℤ), by simp⟩
def M : ArithmeticFunction ℤ := pmul μ I

lemma Pf_apply (n : ℕ) : Pf n = ∑ k ∈ Icc 1 n, ((Nat.gcd k n : ℕ) : ℤ) := rfl
lemma Phi_apply (n : ℕ) : Phi n = (Nat.totient n : ℤ) := rfl
lemma I_apply (n : ℕ) : I n = (n : ℤ) := rfl

lemma sum_Icc_eq_range (n : ℕ) (G : ℕ → ℤ) (hG : G 0 = G n) :
    ∑ x ∈ Icc 1 n, G x = ∑ x ∈ range n, G x := by
  have a1 : ∑ k ∈ range (n + 1), G k = ∑ k ∈ range n, G k + G n := sum_range_succ _ _
  have a2 : ∑ k ∈ range (n + 1), G k = ∑ k ∈ Icc 1 n, G k + G 0 := by
    rw [sum_range_succ', show Icc 1 n = Ico 1 (n + 1) by ext; simp, sum_Ico_eq_sum_range]
    simp [add_comm]
  linarith

lemma gcd_sum (n : ℕ) : Pf n = ∑ d ∈ n.divisors, (d : ℤ) * (Nat.totient (n / d) : ℤ) := by
  rw [Pf_apply, sum_Icc_eq_range n (fun k => ((Nat.gcd k n : ℕ) : ℤ)) (by simp)]
  simp_rw [Nat.gcd_comm _ n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← sum_fiberwise_of_maps_to (s := range n) (t := n.divisors) (g := fun k => Nat.gcd n k)]
  · refine sum_congr rfl fun d hd => ?_
    rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
    rw [sum_congr rfl (g := fun _ => (d : ℤ)) (fun k hk => by rw [(mem_filter.mp hk).2])]
    rw [sum_const, nsmul_eq_mul, mul_comm]
  · intro k _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n k, by omega⟩

lemma hPf : Pf = I * Phi := by
  ext n
  rw [gcd_sum, mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => I x * Phi y)]
  rfl

lemma hPhiZ : Phi * (ζ : ArithmeticFunction ℤ) = I := by
  ext n
  rw [coe_mul_zeta_apply, I_apply]
  simp only [Phi_apply]
  exact_mod_cast Nat.sum_totient n

lemma sum_mu (n : ℕ) (_hn : n ≠ 0) : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  have h : ((μ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) n =
      (1 : ArithmeticFunction ℤ) n := by rw [moebius_mul_coe_zeta]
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
    Nat.sum_divisorsAntidiagonal (fun x _ => μ x), sum_mu n (by omega), one_apply]
  split_ifs with h <;> simp [h]

lemma key (a : ℕ → ℤ)
    (ha : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ n.divisors, a d * ∑ k ∈ Finset.Icc 1 (n / d), ((Nat.gcd k (n / d) : ℕ) : ℤ) =
          if n = 1 then 1 else 0) (m : ℕ) (hm : 1 ≤ m) :
    a m = (M * (M * (ζ : ArithmeticFunction ℤ))) m := by
  let A : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else a n, by simp⟩
  have hA : A * Pf = 1 := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => A x * Pf y), one_apply,
      ← ha n hn]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [A, hd0, Pf_apply]
  have hB : M * (M * (ζ : ArithmeticFunction ℤ)) * Pf = 1 := by
    rw [hPf]
    calc M * (M * (ζ : ArithmeticFunction ℤ)) * (I * Phi)
        = (M * I) * (M * (Phi * (ζ : ArithmeticFunction ℤ))) := by ring
      _ = 1 := by rw [hPhiZ, hMI, one_mul]
  have hAB : A = M * (M * (ζ : ArithmeticFunction ℤ)) := by
    calc A = A * (M * (M * (ζ : ArithmeticFunction ℤ)) * Pf) := by rw [hB, mul_one]
      _ = (A * Pf) * (M * (M * (ζ : ArithmeticFunction ℤ))) := by ring
      _ = _ := by rw [hA, one_mul]
  have := congrArg (fun f => f m) hAB
  simpa [A, show m ≠ 0 by omega] using this

theorem sol : type_of% @OMA.S_oeis_a101035.main := by
  intro a ha m hm
  rw [key a ha m hm, mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => M x * (M * (ζ : ArithmeticFunction ℤ)) y)]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [div_eq_iff hm0, sum_mul]
  push_cast
  refine sum_congr rfl fun n hn => ?_
  have hnm := Nat.dvd_of_mem_divisors hn
  rw [coe_mul_zeta_apply, Int.cast_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hkm := Nat.dvd_of_mem_divisors hk
  have hnk : n * k ∣ m := Nat.mul_dvd_of_dvd_div hnm hkm
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hn)
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hk)
  rw [Nat.cast_div hnk (by positivity)]
  simp only [M, pmul_apply, I_apply]
  push_cast
  field_simp

end OMA.A101035

theorem OMA.solution : type_of% @OMA.S_oeis_a101035.main := OMA.A101035.sol
