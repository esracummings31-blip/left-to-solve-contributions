import OMAStatements.S_oeis_a360116

namespace OMA.A360116
open Finset OMA.S_oeis_a360116

lemma dvd_iff_zmod (n x : ℕ) : n ∣ x ↔ ((x : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff x n).symm

/-- 2-adic decomposition with exponent the 2-adic valuation. -/
lemma two_adic (k : ℕ) (hk : k ≠ 0) : ∃ u, Odd u ∧ k = 2 ^ padicValNat 2 k * u := by
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine ⟨u, Nat.odd_iff.mpr (by omega), ?_⟩
  rw [padicValNat.mul (by positivity) hu0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hu, add_zero]

/-- If p is an odd prime with v2(p-1) <= v2(k), then x^k = -1 has no solution in ZMod p. -/
lemma no_root (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : k ≠ 0)
    (hv : padicValNat 2 (p - 1) ≤ padicValNat 2 k) (x : ZMod p) (hx : x ^ k = -1) : False := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  obtain ⟨u, hu, hku⟩ := two_adic k hk
  obtain ⟨w, hw, hpw⟩ := two_adic (p - 1) hp1
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [zero_pow hk] at hx
    have := neg_eq_zero.mp hx.symm; exact one_ne_zero this
  have hF : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  set s := padicValNat 2 (p - 1)
  set t := padicValNat 2 k
  have e1 : x ^ (k * w) = -1 := by rw [pow_mul, hx, Odd.neg_one_pow hw]
  have e2 : x ^ (k * w) = 1 := by
    have : k * w = (p - 1) * (2 ^ (t - s) * u) := by
      rw [hku, hpw]
      have : 2 ^ t = 2 ^ s * 2 ^ (t - s) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [this, pow_mul, hF, one_pow]
  have h3 : (2 < p) := by have := hp.out.two_le; omega
  haveI : Fact (2 < p) := ⟨h3⟩
  exact ZMod.neg_one_ne_one (e1.symm.trans e2)

/-- If every prime factor of n divides c, then n ∣ c ^ n. -/
lemma dvd_pow_self_of_primes {n c : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, p ∣ c) :
    n ∣ c ^ n := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [zero_pow hn]; exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd hn (pow_ne_zero _ hc.ne')]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ n.primeFactors
  · have h1 : 1 ≤ c.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hc.ne' |>.mp (h p hp)
    have := Nat.factorization_lt p hn
    nlinarith
  · have : n.factorization p = 0 := by
      rw [← Nat.support_factorization] at hp; exact Finsupp.notMem_support_iff.mp hp
    omega

lemma dvd_of_sol {n c : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, p ∣ c) (hs : n ∣ c ^ n + c) :
    n ∣ c := (Nat.dvd_add_right (dvd_pow_self_of_primes hn h)).mp hs

/-- a(n) = 1 and n odd: the only solution is 0. -/
lemma odd_case {n : ℕ} (hn : 2 ≤ n) (hodd : ¬ 2 ∣ n)
    (ha : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) :
    (range n).filter (fun c => n ∣ c ^ n + c) ⊆ {0} := by
  intro c hc
  obtain ⟨hcn, hs⟩ := mem_filter.mp hc
  rw [mem_range] at hcn
  rw [mem_singleton]
  have hall : ∀ p ∈ n.primeFactors, p ∣ c := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hpp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl; exact hodd (Nat.dvd_of_mem_primeFactors hp)
    by_contra hpc
    have hx0 : ((c : ℕ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hsp : ((c ^ n + c : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.dvd_of_mem_primeFactors hp).trans hs)
    push_cast at hsp
    have hroot : ((c : ℕ) : ZMod p) ^ (n - 1) = -1 := by
      have : ((c : ℕ) : ZMod p) * (((c : ℕ) : ZMod p) ^ (n - 1) + 1) = 0 := by
        rw [mul_add, ← pow_succ', mul_one, show n - 1 + 1 = n by omega]; exact hsp
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hx0
      · exact eq_neg_of_add_eq_zero_left h
    exact no_root p hp2 (n - 1) (by omega) (ha p hp) _ hroot
  have := dvd_of_sol (by omega) hall hs
  rcases Nat.eq_zero_or_pos c with h | h
  · exact h
  · exact absurd (Nat.le_of_dvd h this) (by omega)


/-- In (ZMod (2^k))ˣ, an element whose odd power is 1 is 1. -/
lemma units_two_pow_odd {k : ℕ} (w : (ZMod (2 ^ k))ˣ) {m : ℕ} (hm : Odd m) (hw : w ^ m = 1) :
    w = 1 := by
  have h1 : orderOf w ∣ m := orderOf_dvd_of_pow_eq_one hw
  have h2 : orderOf w ∣ Fintype.card (ZMod (2 ^ k))ˣ := orderOf_dvd_card
  have hk : 2 ^ k ≠ 0 := by positivity
  haveI : NeZero (2 ^ k) := ⟨hk⟩
  rw [ZMod.card_units_eq_totient] at h2
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp at h2; exact h2
  rw [Nat.totient_prime_pow Nat.prime_two hkpos] at h2
  simp only [show (2 : ℕ) - 1 = 1 by rfl, mul_one] at h2
  have hcop : Nat.Coprime m (2 ^ (k - 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hm)
  have : orderOf w ∣ 1 := by
    rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp this)

/-- a(n) = 1 and n even: n is a power of 2 and the solutions lie in {0, n - 1}. -/
lemma even_case {n : ℕ} (hn : 2 ≤ n) (heven : 2 ∣ n)
    (ha : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) :
    (range n).filter (fun c => n ∣ c ^ n + c) ⊆ {0, n - 1} := by
  have hv : padicValNat 2 (n - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  have hpf : ∀ p ∈ n.primeFactors, p = 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h0 := ha p hp; rw [hv] at h0
    have h1 : ¬ 2 ∣ p - 1 := by
      intro h2
      have := one_le_padicValNat_of_dvd (by have := hpp.two_le; omega) h2
      omega
    rcases hpp.eq_two_or_odd with h | h
    · exact h
    · exfalso; exact h1 (by omega)
  have hn0 : n ≠ 0 := by omega
  set k := n.factorization 2
  have hnk : n = 2 ^ k := by
    apply Nat.eq_pow_of_factorization_eq_single hn0
    ext q
    by_cases hq : q = 2
    · subst hq; simp [k]
    · rw [Finsupp.single_apply, if_neg (Ne.symm hq)]
      by_contra hne
      have : q ∈ n.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      exact hq (hpf q this)
  intro c hc
  obtain ⟨hcn, hs⟩ := mem_filter.mp hc
  rw [mem_range] at hcn
  rw [mem_insert, mem_singleton]
  by_cases hc2 : 2 ∣ c
  · left
    have hall : ∀ p ∈ n.primeFactors, p ∣ c := fun p hp => (hpf p hp) ▸ hc2
    have := dvd_of_sol hn0 hall hs
    rcases Nat.eq_zero_or_pos c with h | h
    · exact h
    · exact absurd (Nat.le_of_dvd h this) (by omega)
  · right
    -- work in ZMod (2^k)
    have hcop : Nat.Coprime c (2 ^ k) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr (by omega)))
    set u := ZMod.unitOfCoprime c hcop with hu
    have hs' : ((c ^ n + c : ℕ) : ZMod (2 ^ k)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; rw [← hnk]; exact hs
    push_cast at hs'
    have hodd1 : Odd (n - 1) := Nat.odd_iff.mpr (by omega)
    have hw : (-u) ^ (n - 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_neg, Odd.neg_pow hodd1, hu,
        ZMod.coe_unitOfCoprime, Units.val_one]
      have : ((c : ℕ) : ZMod (2 ^ k)) * (((c : ℕ) : ZMod (2 ^ k)) ^ (n - 1) + 1) = 0 := by
        rw [mul_add, ← pow_succ', mul_one, show n - 1 + 1 = n by omega]; exact hs'
      have hunit : IsUnit ((c : ℕ) : ZMod (2 ^ k)) := (ZMod.unitOfCoprime c hcop).isUnit
      have := (hunit.mul_right_eq_zero).mp this
      rw [eq_neg_of_add_eq_zero_left this, neg_neg]
    have hu1 := units_two_pow_odd (-u) hodd1 hw
    have hcv : ((c : ℕ) : ZMod (2 ^ k)) = ((n - 1 : ℕ) : ZMod (2 ^ k)) := by
      have : (u : ZMod (2 ^ k)) = -1 := by
        have := congrArg (fun x : (ZMod (2 ^ k))ˣ => (x : ZMod (2 ^ k))) hu1
        simp only [Units.val_neg, Units.val_one] at this
        rw [← neg_neg (u : ZMod (2 ^ k)), this]
      rw [hu, ZMod.coe_unitOfCoprime] at this
      rw [this, Nat.cast_sub (by omega), hnk]; push_cast
      have h0 : ((2 : ZMod (2 ^ k))) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ k)
      rw [h0]; ring
    have := (ZMod.natCast_eq_natCast_iff' c (n - 1) (2 ^ k)).mp hcv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this


/-- In (ZMod p^e)ˣ (p odd), x^k = -1 is solvable when v2(k) < v2(p-1). -/
lemma exists_root (p e k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hk : k ≠ 0)
    (hv : padicValNat 2 k < padicValNat 2 (p - 1)) : ∃ g : ZMod (p ^ e), g ^ k = -1 := by
  haveI := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ e))ˣ)
  set M := Fintype.card (ZMod (p ^ e))ˣ with hMdef
  have hMval : M = p ^ (e - 1) * (p - 1) := by
    rw [hMdef, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hM0 : M ≠ 0 := by rw [hMval]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp1
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hζ (-1))
  have hord : orderOf ζ = M := by
    rw [hMdef, ← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hζ
  -- M ∣ 2 j
  have h2j : (M : ℤ) ∣ 2 * j := by
    rw [← hord, orderOf_dvd_iff_zpow_eq_one, mul_comm, zpow_mul, hj]
    simp
  -- d = gcd k M divides j
  set d := Nat.gcd k M with hd
  have hdM : d ∣ M := Nat.gcd_dvd_right k M
  obtain ⟨f, hf⟩ := hdM
  have hd0 : d ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hk)).ne'
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf; exact hM0 hf
  have hfeven : 2 ∣ f := by
    have hvM : padicValNat 2 M = padicValNat 2 (p - 1) := by
      rw [hMval, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hp1]
      have : padicValNat 2 (p ^ (e - 1)) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro h2
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)
        exact hp2 this.symm
      omega
    have hvd : padicValNat 2 d ≤ padicValNat 2 k := by
      have : 2 ^ padicValNat 2 d ∣ k := (pow_padicValNat_dvd).trans (Nat.gcd_dvd_left k M)
      exact (padicValNat_dvd_iff_le hk).mp this
    have hsum : padicValNat 2 M = padicValNat 2 d + padicValNat 2 f := by
      rw [hf, padicValNat.mul hd0 hf0]
    have : 1 ≤ padicValNat 2 f := by omega
    exact dvd_of_one_le_padicValNat this
  obtain ⟨f', rfl⟩ := hfeven
  obtain ⟨r, hr⟩ := h2j
  have hjt : j = (d : ℤ) * (f' * r) := by
    have : (2 : ℤ) * j = 2 * ((d : ℤ) * (f' * r)) := by
      rw [hr, hf]; push_cast; ring
    linarith
  set t : ℤ := f' * r
  have hbez := Nat.gcd_eq_gcd_ab k M
  set A := Nat.gcdA k M
  set B := Nat.gcdB k M
  set y : ℤ := A * t
  have hMone : ζ ^ (M : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one
  have hkey : ζ ^ ((k : ℤ) * y) = ζ ^ j := by
    have : (k : ℤ) * y = j - (M : ℤ) * (B * t) := by
      rw [hjt]; simp only [y]; rw [← hd] at hbez; linear_combination (-t) * hbez
    rw [this, zpow_sub, zpow_mul, hMone, one_zpow, inv_one, mul_one]
  refine ⟨((ζ ^ y : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, hkey, hj]
  simp

lemma three_le {s : Finset ℕ} {a b c : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ s.card := by
  have hsub : ({a, b, c} : Finset ℕ) ⊆ s := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have := card_le_card hsub; omega

lemma mem_split {n q m x : ℕ} (hqm : Nat.Coprime q m) (hn : q * m = n) (hx : x < n)
    (h1 : q ∣ x ^ n + x) (h2 : m ∣ x ^ n + x) : x ∈ (range n).filter (fun c => n ∣ c ^ n + c) := by
  subst hn; rw [mem_filter, mem_range]; exact ⟨hx, hqm.mul_dvd_of_dvd_of_dvd h1 h2⟩

/-- a(n) = 0 gives at least three solutions. -/
lemma three_sols {n : ℕ} (hn : 2 ≤ n)
    (ha : ¬ ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) :
    3 ≤ ((range n).filter (fun c => n ∣ c ^ n + c)).card := by
  push_neg at ha
  obtain ⟨p, hp, hv⟩ := ha
  have hn0 : n ≠ 0 := by omega
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl; simp at hv
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  have h0mem : 0 ∈ (range n).filter (fun c => n ∣ c ^ n + c) := by
    rw [mem_filter, mem_range]; refine ⟨by omega, ?_⟩; rw [zero_pow hn0]; simp
  by_cases heven : 2 ∣ n
  · -- even case
    set k := n.factorization 2
    set q := 2 ^ k
    set m := n / q
    have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
    have hcop : Nat.Coprime q m := Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_two hn0)
    have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp heven
    have hq2 : 2 ≤ q := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      simpa [q] using this
    have hpm : p ∣ m := by
      have hpq : Nat.Coprime p q := Nat.Coprime.pow_right _
        ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2)
      exact hpq.dvd_of_dvd_mul_left (hqm ▸ hpn)
    have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hqm; omega
    have hm3 : 3 ≤ m := le_trans hp3 (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm)
    -- n - 1 is a solution
    have hsol1 : n ∣ (n - 1) ^ n + (n - 1) := by
      rw [dvd_iff_zmod]; push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
      rw [ZMod.natCast_self, zero_sub, Even.neg_one_pow (even_iff_two_dvd.mpr heven)]; ring
    have hn1mem : n - 1 ∈ (range n).filter (fun c => n ∣ c ^ n + c) := by
      rw [mem_filter, mem_range]; exact ⟨by omega, hsol1⟩
    set c := (Nat.chineseRemainder hcop (n - 1) 0 : ℕ) with hc
    have hcq := (Nat.chineseRemainder hcop (n - 1) 0).2.1
    have hcm := (Nat.chineseRemainder hcop (n - 1) 0).2.2
    rw [← hc] at hcq hcm
    have hclt : c < n := hqm ▸ Nat.chineseRemainder_lt_mul hcop _ _ (by omega) hm0
    have hmc : m ∣ c := (Nat.modEq_zero_iff_dvd).mp hcm
    have hcmem : c ∈ (range n).filter (fun c => n ∣ c ^ n + c) := by
      refine mem_split hcop hqm hclt ?_ ?_
      · have h1 : c ^ n + c ≡ (n - 1) ^ n + (n - 1) [MOD q] := (hcq.pow n).add hcq
        have h2 : q ∣ (n - 1) ^ n + (n - 1) := (Dvd.intro m hqm).trans hsol1
        exact (Nat.modEq_zero_iff_dvd).mp (h1.trans ((Nat.modEq_zero_iff_dvd).mpr h2))
      · exact dvd_add (dvd_pow hmc hn0) hmc
    refine three_le h0mem hn1mem hcmem (by omega) ?_ ?_
    · intro h0
      have : q ∣ n - 1 := by
        have := hcq; rw [← h0] at this; exact (Nat.modEq_zero_iff_dvd).mp this.symm
      have hqn : q ∣ n := Dvd.intro m hqm
      have := Nat.dvd_sub hqn this
      rw [show n - (n - 1) = 1 by omega] at this
      have := Nat.le_of_dvd one_pos this; omega
    · intro h1
      rw [← h1] at hmc
      have := Nat.dvd_sub (Dvd.intro_left q hqm) hmc
      rw [show n - (n - 1) = 1 by omega] at this
      have := Nat.le_of_dvd one_pos this; omega
  · -- odd case
    set e := n.factorization p
    set q := p ^ e
    set m := n / q
    have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop : Nat.Coprime q m := Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hpp hn0)
    have he : 1 ≤ e := (hpp.dvd_iff_one_le_factorization hn0).mp hpn
    have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hqm; omega
    have hq3 : 3 ≤ q := le_trans hp3 (by
      have : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hpp.pos he
      simpa using this)
    haveI : NeZero q := ⟨by omega⟩
    haveI : Fact (1 < q) := ⟨by omega⟩
    have hn3 : 3 ≤ n := by omega
    obtain ⟨g, hg⟩ := exists_root p e (n - 1) hpp hp2 he (by omega) hv
    have hgn : g ^ n = -g := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, hg]; ring
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have heven1 : Even (n - 1) := by rw [even_iff_two_dvd]; omega
    have hneg1 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hg0 : g ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hg; exact hneg1 hg.symm
    have hng0 : -g ≠ 0 := neg_ne_zero.mpr hg0
    have hgng : g ≠ -g := by
      intro h
      have h2 : (g + g) * g ^ (n - 2) = 0 := by rw [← sub_neg_eq_add, ← h, sub_self, zero_mul]
      have h3 : g * g ^ (n - 2) = g ^ (n - 1) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      rw [add_mul, h3, hg] at h2
      have h4 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h2
      rw [ZMod.natCast_eq_zero_iff] at h4
      have := Nat.le_of_dvd (by norm_num) h4; omega
    -- the two CRT solutions
    have mk : ∀ h : ZMod q, h ^ n = -h →
        let x := (Nat.chineseRemainder hcop h.val 0 : ℕ)
        x ∈ (range n).filter (fun c => n ∣ c ^ n + c) ∧ ((x : ℕ) : ZMod q) = h := by
      intro h hh
      have hxq := (Nat.chineseRemainder hcop h.val 0).2.1
      have hxm := (Nat.chineseRemainder hcop h.val 0).2.2
      set x := (Nat.chineseRemainder hcop h.val 0 : ℕ)
      have hxlt : x < n := hqm ▸ Nat.chineseRemainder_lt_mul hcop _ _ (by omega) hm0
      have hxh : ((x : ℕ) : ZMod q) = h := by
        rw [(ZMod.natCast_eq_natCast_iff x h.val q).mpr hxq, ZMod.natCast_zmod_val]
      refine ⟨mem_split hcop hqm hxlt ?_ ?_, hxh⟩
      · rw [dvd_iff_zmod]; push_cast; rw [hxh, hh]; ring
      · have hmx : m ∣ x := (Nat.modEq_zero_iff_dvd).mp hxm
        exact dvd_add (dvd_pow hmx hn0) hmx
    obtain ⟨hc1, hc1v⟩ := mk g hgn
    obtain ⟨hc2, hc2v⟩ := mk (-g) (by rw [Odd.neg_pow hodd, hgn])
    refine three_le h0mem hc1 hc2 ?_ ?_ ?_
    · intro h; apply hg0; rw [← hc1v, ← h]; simp
    · intro h; apply hng0; rw [← hc2v, ← h]; simp
    · intro h; apply hgng
      have := congrArg (fun x : ℕ => (x : ZMod q)) h
      rw [hc1v, hc2v] at this; exact this

theorem sol : type_of% @OMA.S_oeis_a360116.main := by
  intro n hn
  unfold a
  by_cases ha : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)
  · rw [if_pos ha, if_pos]
    unfold a333570
    by_cases heven : 2 ∣ n
    · exact le_trans (card_le_card (even_case hn heven ha)) (card_le_two)
    · exact le_trans (card_le_card (odd_case hn heven ha)) (by simp)
  · rw [if_neg ha, if_neg]
    unfold a333570
    have := three_sols hn ha
    omega

end OMA.A360116

theorem OMA.solution : type_of% @OMA.S_oeis_a360116.main := OMA.A360116.sol
