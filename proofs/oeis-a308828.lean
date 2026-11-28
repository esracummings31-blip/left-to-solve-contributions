import OMAStatements.S_oeis_a308828

namespace OMA.A308828
open Finset OMA.S_oeis_a308828

def S (a k : ℕ) : ℕ := ∑ i ∈ range k, a ^ i

def Cond (n a : ℕ) : Prop := (∀ p ∈ n.primeFactors, a % p = 1) ∧ (4 ∣ n → a % 4 = 1)

lemma lcg_lt (n a c i : ℕ) (hn : 0 < n) : lcg n a c i < n := by
  cases i with
  | zero => simp [lcg]; exact hn
  | succ i => simp only [lcg]; exact Nat.mod_lt _ hn

lemma lcg_cast (n a c i : ℕ) : ((lcg n a c i : ℕ) : ZMod n) = c * (S a i : ℕ) := by
  induction i with
  | zero => simp [lcg, S]
  | succ i ih =>
    simp only [lcg, ZMod.natCast_mod]; push_cast [ih]; simp only [S]; push_cast
    rw [geom_sum_succ]; ring

lemma S_mod_two (a k : ℕ) (ha : a % 2 = 1) : S a k % 2 = k % 2 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    simp only [S] at *
    have : a ^ k % 2 = 1 := by rw [Nat.pow_mod, ha]; simp
    rw [Finset.sum_range_succ]; omega

lemma S_pos (a k : ℕ) (hk : k ≠ 0) : S a k ≠ 0 := by
  simp only [S]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Finset.sum_range_succ']; simp

lemma val_S (p a k : ℕ) [hp : Fact p.Prime] (hk : k ≠ 0) (ha : a % p = 1)
    (h2 : p = 2 → a % 4 = 1) : padicValNat p (S a k) = padicValNat p k := by
  have hp2 := hp.out.two_le
  rcases Nat.lt_or_ge a 2 with h | h
  · have : a = 1 := by
      interval_cases a
      · simp at ha
      · rfl
    subst this; simp [S]
  · have hz : ((S a k : ℕ) : ℤ) * ((a : ℤ) - 1) = (a : ℤ) ^ k - 1 := by
      simp only [S]; push_cast; exact geom_sum_mul _ _
    have hgeom : (a - 1) * S a k = a ^ k - 1 := by
      have h1 : 1 ≤ a ^ k := Nat.one_le_pow _ _ (by omega)
      zify [(by omega : 1 ≤ a), h1]; linarith
    have hS := S_pos a k hk
    have hmul : padicValNat p (a ^ k - 1) = padicValNat p (a - 1) + padicValNat p (S a k) := by
      rw [← hgeom, padicValNat.mul (by omega) hS]
    have hpa1 : p ∣ a - 1 := by
      have := Nat.div_add_mod a p; rw [ha] at this
      exact ⟨a / p, by omega⟩
    have hpa : ¬ p ∣ a := by
      intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
    rcases Nat.Prime.eq_two_or_odd' hp.out with rfl | hodd
    · have ha4 := h2 rfl
      rcases Nat.even_or_odd k with hke | hko
      · have hl := padicValNat.pow_two_sub_one (by omega : 1 < a) hpa hk hke
        have hv1 : padicValNat 2 (a + 1) = 1 := by
          have h2m : a + 1 = 2 * ((a + 1) / 2) := by omega
          have hodd2 : ¬ 2 ∣ (a + 1) / 2 := by omega
          rw [h2m, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
            padicValNat.eq_zero_of_not_dvd hodd2]
        omega
      · have hSodd : ¬ 2 ∣ S a k := by
          have := S_mod_two a k (by omega)
          have := Nat.odd_iff.mp hko
          omega
        rw [padicValNat.eq_zero_of_not_dvd hSodd,
          padicValNat.eq_zero_of_not_dvd (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hko)]
    · have hl := padicValNat.pow_sub_pow (p := p) hodd (x := a) (y := 1) (by omega)
        (by simpa using hpa1) hpa hk
      rw [one_pow] at hl
      omega

lemma dvd_of_dvd_S (n a k : ℕ) (hn : n ≠ 0) (hk : k ≠ 0) (hc : Cond n a) (h : n ∣ S a k) :
    n ∣ k := by
  rw [← Nat.factorization_prime_le_iff_dvd hn hk]
  intro p hp
  haveI := Fact.mk hp
  by_cases hpn : p ∣ n
  · have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    have hSne := S_pos a k hk
    have h1 : p ^ n.factorization p ∣ S a k := (Nat.ordProj_dvd n p).trans h
    rw [← hp.pow_dvd_iff_le_factorization hk]
    by_cases hcase : p = 2 ∧ ¬ 4 ∣ n
    · obtain ⟨rfl, h4⟩ := hcase
      have he : n.factorization 2 ≤ 1 := by
        by_contra hc2; push_neg at hc2
        exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hc2)
      have hfpos : 1 ≤ n.factorization 2 := (Nat.Prime.factorization_pos_of_dvd hp hn hpn)
      have h2S : 2 ∣ S a k := by
        have := (pow_dvd_pow 2 hfpos).trans h1; simpa using this
      have ha2 : a % 2 = 1 := hc.1 2 hpf
      have := S_mod_two a k ha2
      have h2k : 2 ∣ k := by omega
      exact (pow_dvd_pow 2 he).trans (by simpa using h2k)
    · rw [padicValNat_dvd_iff_le hk, ← val_S p a k hk (hc.1 p hpf) (fun hp2 => hc.2 (by
        subst hp2; by_contra h4; exact hcase ⟨rfl, h4⟩))]
      exact (padicValNat_dvd_iff_le hSne).mp h1
  · rw [Nat.factorization_eq_zero_of_not_dvd hpn]; exact Nat.zero_le _

lemma S_add (a i j : ℕ) : S a (i + j) = S a i + a ^ i * S a j := by
  simp only [S]; rw [Finset.sum_range_add, Finset.mul_sum]; congr 1
  apply Finset.sum_congr rfl; intro x _; ring

lemma coprime_of_cond (n a : ℕ) (hn : n ≠ 0) (hc : Cond n a) : Nat.Coprime a n := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpn
  have h1 := hc.1 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)
  have h0 := Nat.mod_eq_zero_of_dvd hpa
  omega


def Full (n a c : ℕ) : Prop := ∀ r < n, ∃ i ∈ Icc 1 n, lcg n a c i = r

lemma lcg_cast' (n m a c i : ℕ) (hmn : m ∣ n) :
    ((lcg n a c i : ℕ) : ZMod m) = c * (S a i : ℕ) := by
  induction i with
  | zero => simp [lcg, S]
  | succ i ih =>
    simp only [lcg]
    rw [(ZMod.natCast_eq_natCast_iff _ _ m).mpr ((Nat.mod_modEq _ n).of_dvd hmn)]
    push_cast [ih]; simp only [S]; push_cast
    rw [geom_sum_succ]; ring

lemma full_of_cond (n a c : ℕ) (hn : 0 < n) (hc : Nat.Coprime c n) (ha : Cond n a) :
    Full n a c := by
  have key : ∀ i j, 1 ≤ i → i < j → j ≤ n → lcg n a c i = lcg n a c j → False := by
    intro i j hi hlt hj hij
    have hcast := congrArg (fun x : ℕ => (x : ZMod n)) hij
    simp only [lcg_cast] at hcast
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    rw [S_add] at hcast
    push_cast at hcast
    have h0 : (c : ZMod n) * ((a : ZMod n) ^ i * ((S a d : ℕ) : ZMod n)) = 0 := by
      linear_combination -hcast
    have hcu : IsUnit (c : ZMod n) := (ZMod.isUnit_iff_coprime c n).mpr hc
    have hau : IsUnit ((a : ZMod n) ^ i) :=
      ((ZMod.isUnit_iff_coprime a n).mpr (coprime_of_cond n a hn.ne' ha)).pow i
    rw [hcu.mul_right_eq_zero, hau.mul_right_eq_zero, ZMod.natCast_eq_zero_iff] at h0
    have h1 := dvd_of_dvd_S n a d hn.ne' (by omega) ha h0
    have := Nat.le_of_dvd (by omega) h1
    omega
  have hinj : Set.InjOn (lcg n a c) (Icc 1 n : Set ℕ) := by
    intro i hi j hj hij
    simp only [coe_Icc, Set.mem_Icc] at hi hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (key i j hi.1 hlt hj.2 hij).elim
    · exact heq
    · exact (key j i hj.1 hgt hi.2 hij.symm).elim
  have himg : (Icc 1 n).image (lcg n a c) = range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx
      exact mem_range.mpr (lcg_lt n a c i hn)
    · rw [card_image_of_injOn hinj]; simp
  intro r hr
  have : r ∈ (Icc 1 n).image (lcg n a c) := himg ▸ mem_range.mpr hr
  simpa using this

lemma coprime_of_full (n a c : ℕ) (hn : 0 < n) (hf : Full n a c) : Nat.Coprime c n := by
  have hdvd : ∀ i, Nat.gcd c n ∣ lcg n a c i := by
    intro i; induction i with
    | zero => simp [lcg]
    | succ i ih =>
      simp only [lcg]; rw [Nat.dvd_mod_iff (Nat.gcd_dvd_right c n)]
      exact dvd_add (dvd_mul_of_dvd_right ih a) (Nat.gcd_dvd_left c n)
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n; simp
  · obtain ⟨i, _, hi⟩ := hf 1 (by omega)
    have := hdvd i; rw [hi] at this; exact Nat.dvd_one.mp this

lemma modp_of_full (n a c p : ℕ) (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) (hf : Full n a c) :
    a % p = 1 := by
  haveI := Fact.mk hp
  by_contra hne
  have hp2 := hp.two_le
  have hpn' : p ≤ n := Nat.le_of_dvd hn hpn
  have h1a : (1 : ZMod p) - a ≠ 0 := by
    intro h
    have : ((a : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; linear_combination -h
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at this; exact hne this
  set z : ZMod p := c / (1 - a)
  have hy : ∀ i, ((lcg n a c i : ℕ) : ZMod p) = z - z * (a : ZMod p) ^ i := by
    intro i
    rw [lcg_cast' n p a c i hpn]
    have hg : ((S a i : ℕ) : ZMod p) * ((a : ZMod p) - 1) = (a : ZMod p) ^ i - 1 := by
      simp only [S]; push_cast; exact geom_sum_mul _ _
    have hS : ((S a i : ℕ) : ZMod p) = (1 - (a : ZMod p) ^ i) / (1 - a) := by
      rw [eq_div_iff h1a]; linear_combination -hg
    rw [hS]; simp only [z]; ring
  obtain ⟨j, hj, hj0⟩ := hf 0 hn
  obtain ⟨i, hi, hiz⟩ := hf z.val (lt_of_lt_of_le (ZMod.val_lt z) hpn')
  obtain ⟨k, hk, hk1⟩ := hf 1 (by omega)
  simp only [mem_Icc] at hi hj hk
  have e0 := hy j; rw [hj0] at e0; push_cast at e0
  have ez := hy i; rw [hiz, ZMod.natCast_zmod_val] at ez
  have e1 := hy k; rw [hk1] at e1; push_cast at e1
  have hz0 : z = 0 := by
    have : z * (a : ZMod p) ^ i = 0 := by linear_combination ez
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · have ha0 : (a : ZMod p) = 0 := pow_eq_zero_iff (by omega) |>.mp h
      rw [ha0, zero_pow (by omega)] at e0; linear_combination -e0
  rw [hz0] at e1; simp at e1

lemma sumneg (i : ℕ) : (∑ t ∈ range i, (-1 : ZMod 4) ^ t) = 0 ∨
    (∑ t ∈ range i, (-1 : ZMod 4) ^ t) = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [geom_sum_succ]
    rcases ih with h | h <;> rw [h] <;> decide

lemma mod4_of_full (n a c : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (hf : Full n a c) :
    a % 4 = 1 := by
  have hc := coprime_of_full n a c hn hf
  have ha2 : a % 2 = 1 := modp_of_full n a c 2 hn Nat.prime_two (dvd_trans (by norm_num) h4) hf
  by_contra hne
  have ha3 : a % 4 = 3 := by omega
  have hc2 : c % 2 = 1 := by
    have : ¬ 2 ∣ c := fun h2 => by
      have h2c := Nat.Coprime.coprime_dvd_left h2 hc
      have h2n : 2 ∣ n := dvd_trans (by norm_num : (2:ℕ) ∣ 4) h4
      have := Nat.Coprime.eq_one_of_dvd h2c h2n
      omega
    omega
  obtain ⟨i, _, hi⟩ := hf 2 (by have := Nat.le_of_dvd hn h4; omega)
  have e := lcg_cast' n 4 a c i h4
  rw [hi] at e
  have haz : ((a : ℕ) : ZMod 4) = -1 := by
    rw [← ZMod.natCast_mod, ha3]; decide
  have hcz : ((c : ℕ) : ZMod 4) = 1 ∨ ((c : ℕ) : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod]
    have : c % 4 = 1 ∨ c % 4 = 3 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  simp only [S] at e; push_cast at e; rw [haz] at e
  rcases sumneg i with h | h <;> rw [h] at e <;> rcases hcz with h' | h' <;> rw [h'] at e <;>
    revert e <;> decide

lemma cond_of_full (n a c : ℕ) (hn : 0 < n) (hf : Full n a c) : Cond n a :=
  ⟨fun p hp => modp_of_full n a c p hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp) hf, fun h4 => mod4_of_full n a c hn h4 hf⟩

lemma full_iff (n a c : ℕ) (hn : 0 < n) : Full n a c ↔ Nat.Coprime c n ∧ Cond n a :=
  ⟨fun hf => ⟨coprime_of_full n a c hn hf, cond_of_full n a c hn hf⟩,
   fun h => full_of_cond n a c hn h.1 h.2⟩


def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma dvd_rad_iff (n k : ℕ) : rad n ∣ k ↔ ∀ p ∈ n.primeFactors, p ∣ k :=
  ⟨fun h p hp => (Finset.dvd_prod_of_mem _ hp).trans h,
   fun h => Finset.prod_primes_dvd k (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h⟩

lemma rad_two (n : ℕ) (h2 : 2 ∣ n) (hn : n ≠ 0) : ∃ R, rad n = 2 * R ∧ ¬ 2 ∣ R := by
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩
  refine ⟨∏ p ∈ n.primeFactors.erase 2, p, (Finset.mul_prod_erase _ _ hmem).symm, ?_⟩
  rw [Prime.dvd_finset_prod_iff Nat.prime_two.prime]
  rintro ⟨q, hq, h2q⟩
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2q
  exact (Finset.ne_of_mem_erase hq) this.symm

lemma mod_eq_one_iff (p a : ℕ) (hp : 2 ≤ p) (ha : 1 ≤ a) : a % p = 1 ↔ p ∣ a - 1 := by
  rw [← Nat.modEq_iff_dvd' ha]; unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt (by omega : 1 < p)]; exact ⟨fun h => h.symm, fun h => h.symm⟩

def L (n : ℕ) : ℕ := rad n * (if 4 ∣ n then 2 else 1)

lemma L_pos (n : ℕ) : 0 < L n := by
  unfold L rad
  apply Nat.mul_pos (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
  split_ifs <;> norm_num

lemma L_dvd (n : ℕ) (hn : n ≠ 0) : L n ∣ n := by
  unfold L
  split_ifs with h4
  · obtain ⟨R, hR, hRodd⟩ := rad_two n (dvd_trans (by norm_num) h4) hn
    have hRn : R ∣ n := (Dvd.intro_left 2 hR.symm).trans (Nat.prod_primeFactors_dvd n)
    have hcop : Nat.Coprime 4 R := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hRodd)
    have := hcop.mul_dvd_of_dvd_of_dvd h4 hRn
    rw [hR]; convert this using 1; ring
  · rw [mul_one]; exact Nat.prod_primeFactors_dvd n

lemma cond_iff (n a : ℕ) (hn : n ≠ 0) (ha : 1 ≤ a) : Cond n a ↔ L n ∣ a - 1 := by
  have hp : ∀ p ∈ n.primeFactors, (a % p = 1 ↔ p ∣ a - 1) := fun p hp =>
    mod_eq_one_iff p a (Nat.prime_of_mem_primeFactors hp).two_le ha
  unfold Cond L
  split_ifs with h4
  · obtain ⟨R, hR, hRodd⟩ := rad_two n (dvd_trans (by norm_num) h4) hn
    constructor
    · rintro ⟨h1, h2⟩
      have hrad : rad n ∣ a - 1 := (dvd_rad_iff n _).mpr (fun p hpp => (hp p hpp).mp (h1 p hpp))
      have h4a : 4 ∣ a - 1 := (mod_eq_one_iff 4 a (by norm_num) ha).mp (h2 h4)
      obtain ⟨m, hm⟩ := hrad
      rw [hR] at hm
      have h2m : 2 ∣ m := by
        have : 2 ∣ R * m := by
          rw [hm] at h4a; obtain ⟨t, ht⟩ := h4a; exact ⟨t, by linarith⟩
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hRodd).dvd_of_dvd_mul_left this
      obtain ⟨m', rfl⟩ := h2m
      exact ⟨m', by rw [hm, hR]; ring⟩
    · intro h
      have hrad : rad n ∣ a - 1 := (Dvd.intro _ rfl).trans h
      refine ⟨fun p hpp => (hp p hpp).mpr (((dvd_rad_iff n _).mp hrad) p hpp), fun _ => ?_⟩
      rw [mod_eq_one_iff 4 a (by norm_num) ha]
      exact (show 4 ∣ rad n * 2 from by rw [hR]; exact ⟨R, by ring⟩).trans h
  · rw [mul_one, dvd_rad_iff]
    constructor
    · rintro ⟨h1, _⟩ p hpp; exact (hp p hpp).mp (h1 p hpp)
    · intro h; exact ⟨fun p hpp => (hp p hpp).mpr (h p hpp), fun h' => absurd h' h4⟩

open Classical in
lemma card_A (n : ℕ) (hn : 0 < n) :
    ((range n).filter (fun a => Cond n a)).card = n / L n := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have : n = 1 := by omega
    subst this
    have : L 1 = 1 := by simp [L, rad]
    rw [this]
    have hc : Cond 1 0 := ⟨by simp, by omega⟩
    rw [Finset.range_one, Finset.filter_singleton, if_pos hc]; rfl
  · have hL := L_pos n
    obtain ⟨q, hq⟩ := L_dvd n (by omega)
    have hpos : ∀ a, Cond n a → 1 ≤ a := by
      intro a ha
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
      have := ha.1 _ hmem
      by_contra h0; push_neg at h0; interval_cases a; simp at this
    have hq' : n / L n = q := Nat.div_eq_of_eq_mul_right hL hq
    have hL2 : 2 ≤ L n := by
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
      have h1 : n.minFac ∣ L n := (Finset.dvd_prod_of_mem _ hmem).trans (Dvd.intro _ rfl)
      have := Nat.le_of_dvd hL h1
      have := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
      omega
    rw [hq']
    have heq : (range n).filter (fun a => Cond n a) = (range q).image (fun t => 1 + L n * t) := by
      ext a
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨han, ha⟩
        have h1 := hpos a ha
        obtain ⟨t, ht⟩ := (cond_iff n a (by omega) h1).mp ha
        refine ⟨t, ?_, by omega⟩
        by_contra htq; push_neg at htq
        have : L n * q ≤ L n * t := Nat.mul_le_mul_left _ htq
        omega
      · rintro ⟨t, ht, rfl⟩
        refine ⟨?_, (cond_iff n _ (by omega) (by omega)).mpr ⟨t, by omega⟩⟩
        have : L n * (t + 1) ≤ L n * q := Nat.mul_le_mul_left _ ht
        rw [mul_add] at this; omega
    rw [heq, card_image_of_injective _ (fun x y hxy => by
      exact Nat.eq_of_mul_eq_mul_left hL (by omega))]
    simp

lemma L_eq (n : ℕ) (hn : 0 < n) : n / L n = a003557 (n / Nat.gcd n 2) := by
  unfold a003557
  rcases Nat.even_or_odd n with he | ho
  · have h2 : 2 ∣ n := even_iff_two_dvd.mp he
    have hg : Nat.gcd n 2 = 2 := Nat.gcd_eq_right h2
    rw [hg]
    obtain ⟨m, rfl⟩ := h2
    have hm : m ≠ 0 := by omega
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    have hpf : (2 * m).primeFactors = {2} ∪ m.primeFactors := by
      rw [Nat.primeFactors_mul (by norm_num) hm, Nat.Prime.primeFactors Nat.prime_two]
    by_cases h4 : 4 ∣ 2 * m
    · have h2m : 2 ∣ m := by omega
      have hmem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, hm⟩
      have hpf' : (2 * m).primeFactors = m.primeFactors := by
        rw [hpf]; exact Finset.union_eq_right.mpr (by simpa using hmem)
      simp only [L, rad, if_pos h4, hpf']
      rw [show 2 * m = m * 2 by ring, Nat.mul_div_mul_right _ _ (by norm_num : 0 < 2)]
    · have h2m : ¬ 2 ∣ m := by omega
      have hnot : 2 ∉ m.primeFactors := fun h => h2m (Nat.dvd_of_mem_primeFactors h)
      have hpf' : (2 * m).primeFactors = insert 2 m.primeFactors := by
        rw [hpf]; rfl
      simp only [L, rad, if_neg h4, hpf', Finset.prod_insert hnot, mul_one]
      exact Nat.mul_div_mul_left _ _ (by norm_num)
  · have h4 : ¬ 4 ∣ n := by intro h; obtain ⟨k, hk⟩ := ho; omega
    have hg : Nat.gcd n 2 = 1 := by
      rw [Nat.gcd_comm]; exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr ho)
    rw [hg, Nat.div_one]
    simp only [L, rad, if_neg h4, mul_one]

open Classical in
theorem sol : type_of% @OMA.S_oeis_a308828.main := by
  intro n hn
  have hn0 : 0 < n := hn
  set P := ((range n).filter (fun a => Cond n a)) ×ˢ ((range n).filter (fun c => Nat.Coprime c n))
  have hset : {f : ℕ → ℕ | ∃ a < n, ∃ c < n, f = lcg n a c ∧
      ∀ r < n, ∃ i ∈ Finset.Icc 1 n, f i = r} = ↑(P.image (fun q => lcg n q.1 q.2)) := by
    ext f
    simp only [Set.mem_setOf_eq, coe_image, Set.mem_image, mem_coe, P, mem_product, mem_filter,
      mem_range]
    constructor
    · rintro ⟨a, ha, c, hc, rfl, hf⟩
      have := (full_iff n a c hn0).mp hf
      exact ⟨(a, c), ⟨⟨ha, this.2⟩, ⟨hc, this.1⟩⟩, rfl⟩
    · rintro ⟨⟨a, c⟩, ⟨⟨ha, hca⟩, ⟨hc, hcc⟩⟩, rfl⟩
      exact ⟨a, ha, c, hc, rfl, (full_iff n a c hn0).mpr ⟨hcc, hca⟩⟩
  have hinj : Set.InjOn (fun q : ℕ × ℕ => lcg n q.1 q.2) ↑P := by
    rintro ⟨a, c⟩ hq ⟨a', c'⟩ hq' heq
    simp only [P, coe_product, coe_filter, Set.mem_prod, Set.mem_setOf_eq, mem_range] at hq hq'
    simp only at heq
    have h1 := congrFun heq 1
    simp only [lcg, mul_zero, zero_add] at h1
    rw [Nat.mod_eq_of_lt hq.2.1, Nat.mod_eq_of_lt hq'.2.1] at h1
    subst h1
    have h2 := congrArg (fun x : ℕ => (x : ZMod n)) (congrFun heq 2)
    simp only [lcg_cast] at h2
    simp only [S, Finset.sum_range_succ, Finset.sum_range_zero] at h2
    push_cast at h2
    have h3 : (c : ZMod n) * ((a : ZMod n) - a') = 0 := by linear_combination h2
    have hcu : IsUnit (c : ZMod n) := (ZMod.isUnit_iff_coprime c n).mpr hq.2.2
    rw [hcu.mul_right_eq_zero, sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at h3
    rw [Nat.mod_eq_of_lt hq.1.1, Nat.mod_eq_of_lt hq'.1.1] at h3
    rw [h3]
  unfold a
  rw [hset, Set.ncard_coe_finset, card_image_of_injOn hinj, card_product, card_A n hn0, L_eq n hn0,
    mul_comm, Nat.totient_eq_card_coprime]
  congr 2
  ext c; simp [Nat.coprime_comm]

end OMA.A308828

theorem OMA.solution : type_of% @OMA.S_oeis_a308828.main := OMA.A308828.sol
