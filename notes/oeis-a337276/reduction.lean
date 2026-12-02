import OMAStatements.S_oeis_a337276_fixed

/-! # A337276 (corrected statement): elementary part of Nichols, arXiv:2609.18054, in Lean

Everything here is kernel-checked with only propext / Classical.choice / Quot.sound.
The conjecture is NOT proved unconditionally. The weakest hypothesis used is `ProperRatio`
(Nichols' inequality (8.6): P_N ≥ (1+δ) F_N at arbitrarily late N for an unsaturated support with
infinitely many full starts), whose proof in the paper uses the prime number theorem and Mertens.
`main_of_properRatio : ProperRatio → (corrected main)` is kernel-checked.
Chain: ProperRatio → FullStartFinite → EpisodeExclusion → surjectivity → main
(also ProperExcess → FullStartFinite).
Faithfulness: `seqA_valid` + `seqA_lex_least` show the formal sequence is the lexicographically earliest
infinite sequence 1, 2, ... with overlap / lag-two coprimality / distinctness (A336957's definition). -/

namespace OMA.S_oeis_a337276

/-- Invariant of the prefix lists: newest-first list of length ≥ 2, positive entries,
and the newest term has a prime not dividing the one before it (novelty). -/
def Inv (L : List ℕ) : Prop :=
  2 ≤ L.length ∧ (∀ x ∈ L, 0 < x) ∧
    ∃ r : ℕ, r.Prime ∧ r ∣ L.getD 0 0 ∧ ¬ r ∣ L.getD 1 0

lemma candidates_nonempty (L : List ℕ) (h : Inv L) :
    {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0) ∧ Nat.gcd m (L.getD 1 0) = 1 ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ L.getD 0 0}.Nonempty := by
  obtain ⟨hlen, hpos, r, hr, hr0, hr1⟩ := h
  set M := L.foldr max 0 with hM
  have hle : ∀ x ∈ L, x ≤ M := by
    intro x hx
    clear hpos hr0 hr1 hlen
    induction L with
    | nil => simp at hx
    | cons y L ih =>
      simp only [List.foldr_cons] at hM ⊢
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih rfl hx) (le_max_right _ _)
  obtain ⟨Q, hQge, hQ⟩ := Nat.exists_infinite_primes (M + r + 1)
  have h0mem : L.getD 0 0 ∈ L := by
    rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp_all
  have h1mem : L.getD 1 0 ∈ L := by
    rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp_all
  have hQ0 : ¬ Q ∣ L.getD 0 0 := by
    intro hd
    have := Nat.le_of_dvd (hpos _ h0mem) hd
    have := hle _ h0mem
    omega
  have hQ1 : ¬ Q ∣ L.getD 1 0 := by
    intro hd
    have := Nat.le_of_dvd (hpos _ h1mem) hd
    have := hle _ h1mem
    omega
  refine ⟨r * Q, ?_, ?_, ?_, ?_, Q, hQ, dvd_mul_left _ _, hQ0⟩
  · exact Nat.mul_pos hr.pos hQ.pos
  · intro hm
    have h1 := hle _ hm
    have : Q ≤ r * Q := Nat.le_mul_of_pos_left Q hr.pos
    have : 2 * Q ≤ r * Q := Nat.mul_le_mul_right Q hr.two_le
    omega
  · have hd : r ∣ Nat.gcd (r * Q) (L.getD 0 0) := Nat.dvd_gcd (dvd_mul_right _ _) hr0
    have hpos' : 0 < Nat.gcd (r * Q) (L.getD 0 0) :=
      Nat.gcd_pos_of_pos_right _ (hpos _ h0mem)
    have := Nat.le_of_dvd hpos' hd
    have := hr.two_le
    omega
  · apply Nat.Coprime.mul
    · exact (Nat.Prime.coprime_iff_not_dvd hr).mpr hr1
    · exact (Nat.Prime.coprime_iff_not_dvd hQ).mpr hQ1

lemma next_spec (L : List ℕ) (h : Inv L) :
    0 < next L ∧ next L ∉ L ∧ 1 < Nat.gcd (next L) (L.getD 0 0) ∧
      Nat.gcd (next L) (L.getD 1 0) = 1 ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ next L ∧ ¬ p ∣ L.getD 0 0 :=
  Nat.sInf_mem (candidates_nonempty L h)

lemma inv_next (L : List ℕ) (h : Inv L) : Inv (next L :: L) := by
  obtain ⟨hpos, -, -, -, p, hp, hpd, hpn⟩ := next_spec L h
  refine ⟨by simp only [List.length_cons]; have := h.1; omega, ?_, p, hp, by simpa using hpd, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hpos
    · exact h.2.1 x hx
  · rcases L with _ | ⟨a, L⟩
    · exact absurd h.1 (by simp)
    · simpa using hpn

theorem inv_terms (k : ℕ) : Inv (terms k) := by
  induction k with
  | zero => exact ⟨by simp [terms], by simp [terms], 2, Nat.prime_two, by simp [terms], by simp [terms]⟩
  | succ k ih => exact inv_next _ ih

/-- Every term after the seeds satisfies the Enots Wolley rules, so the formal sequence is the
greedy sequence of A336957 (no junk values). -/
theorem terms_succ_spec (k : ℕ) :
    let L := terms k
    0 < next L ∧ next L ∉ L ∧ 1 < Nat.gcd (next L) (L.getD 0 0) ∧
      Nat.gcd (next L) (L.getD 1 0) = 1 ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ next L ∧ ¬ p ∣ L.getD 0 0 :=
  next_spec _ (inv_terms k)



/-! ## Every prime eventually divides a term (Nichols, Lemmas 2.3 and 2.4; OEIS A336957) -/

def Seen (k p : ℕ) : Prop := ∃ x ∈ terms k, p ∣ x

lemma terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

lemma nodup_terms (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [terms_succ]
    exact List.Nodup.cons (next_spec _ (inv_terms k)).2.1 ih

lemma getD0_mem (k : ℕ) : (terms k).getD 0 0 ∈ terms k := by
  have h := (inv_terms k).1
  rcases hL : terms k with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp_all

lemma getD1_mem (k : ℕ) : (terms k).getD 1 0 ∈ terms k := by
  have h := (inv_terms k).1
  rcases hL : terms k with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp_all

lemma pos_of_mem {k x : ℕ} (hx : x ∈ terms k) : 0 < x := (inv_terms k).2.1 x hx

/-- A candidate `b * R` built from a prime `b` of the newest term that avoids the previous
term and an unseen prime `R`. -/
lemma cand_mem (k b R : ℕ) (hb : b.Prime) (hb0 : b ∣ (terms k).getD 0 0)
    (hb1 : ¬ b ∣ (terms k).getD 1 0) (hR : R.Prime) (hRu : ¬ Seen k R) :
    b * R ∈ {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 1 < Nat.gcd m ((terms k).getD 0 0) ∧
      Nat.gcd m ((terms k).getD 1 0) = 1 ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ (terms k).getD 0 0} := by
  have hR0 : ¬ R ∣ (terms k).getD 0 0 := fun h => hRu ⟨_, getD0_mem k, h⟩
  have hR1 : ¬ R ∣ (terms k).getD 1 0 := fun h => hRu ⟨_, getD1_mem k, h⟩
  refine ⟨Nat.mul_pos hb.pos hR.pos, ?_, ?_, ?_, R, hR, dvd_mul_left _ _, hR0⟩
  · intro hm; exact hRu ⟨_, hm, dvd_mul_left _ _⟩
  · have hd : b ∣ Nat.gcd (b * R) ((terms k).getD 0 0) := Nat.dvd_gcd (dvd_mul_right _ _) hb0
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (pos_of_mem (getD0_mem k))) hd
    have := hb.two_le
    omega
  · exact Nat.Coprime.mul ((Nat.Prime.coprime_iff_not_dvd hb).mpr hb1)
      ((Nat.Prime.coprime_iff_not_dvd hR).mpr hR1)

/-- Debut order: when a prime `Q` first appears, every smaller prime has already appeared. -/
lemma debut_order (k Q R : ℕ) (hQ : Q.Prime) (hQd : Q ∣ next (terms k)) (hQu : ¬ Seen k Q)
    (hR : R.Prime) (hRQ : R < Q) : Seen k R := by
  by_contra hRu
  obtain ⟨-, -, hg0, hg1, -⟩ := next_spec _ (inv_terms k)
  obtain ⟨b, hb, hbd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg0)
  have hbn : b ∣ next (terms k) := hbd.trans (Nat.gcd_dvd_left _ _)
  have hb0 : b ∣ (terms k).getD 0 0 := hbd.trans (Nat.gcd_dvd_right _ _)
  have hb1 : ¬ b ∣ (terms k).getD 1 0 := by
    intro h
    have := Nat.dvd_gcd hbn h
    rw [hg1] at this
    exact hb.one_lt.ne' (Nat.dvd_one.mp this)
  have hle : next (terms k) ≤ b * R := Nat.sInf_le (cand_mem k b R hb hb0 hb1 hR hRu)
  have hbQ : b ≠ Q := by
    rintro rfl; exact hQu ⟨_, getD0_mem k, hb0⟩
  have hdiv : b * Q ∣ next (terms k) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hb hQ).mpr hbQ) hbn hQd
  have := Nat.le_of_dvd (next_spec _ (inv_terms k)).1 hdiv
  have : b * R < b * Q := Nat.mul_lt_mul_of_pos_left hRQ hb.pos
  omega

lemma seen_mono {k p : ℕ} (h : Seen k p) : Seen (k + 1) p := by
  obtain ⟨x, hx, hd⟩ := h
  exact ⟨x, by rw [terms_succ]; exact List.mem_cons_of_mem _ hx, hd⟩

lemma seen_mono' {j k p : ℕ} (hjk : j ≤ k) (h : Seen j p) : Seen k p := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact seen_mono ih

/-- Seen primes form an initial segment of the primes. -/
lemma seen_down (k : ℕ) : ∀ p q : ℕ, p.Prime → q.Prime → q < p → Seen k p → Seen k q := by
  induction k with
  | zero =>
    intro p q hp hq hqp ⟨x, hx, hd⟩
    simp [terms] at hx
    rcases hx with rfl | rfl
    · have := Nat.le_of_dvd (by norm_num) hd
      have := hq.two_le
      have := hp.two_le
      interval_cases p; omega
    · exact absurd (Nat.dvd_one.mp hd) hp.one_lt.ne'
  | succ k ih =>
    intro p q hp hq hqp hs
    by_cases hk : Seen k p
    · exact seen_mono (ih p q hp hq hqp hk)
    · obtain ⟨x, hx, hd⟩ := hs
      rw [terms_succ] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact seen_mono (debut_order k p q hp hd hk hq hqp)
      · exact absurd ⟨x, hx, hd⟩ hk

/-- A fixed unseen prime bounds the whole prefix (Lemma 2.4). -/
lemma bound_of_unseen (k Q : ℕ) (hQ : Q.Prime) (hQu : ¬ Seen k Q) : ∀ x ∈ terms k, x < Q * Q := by
  induction k with
  | zero =>
    intro x hx
    simp [terms] at hx
    have := hQ.two_le
    rcases hx with rfl | rfl <;> nlinarith
  | succ k ih =>
    have hQu' : ¬ Seen k Q := fun h => hQu (seen_mono h)
    intro x hx
    rw [terms_succ] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨-, -, r, hr, hr0, hr1⟩ := inv_terms k
      have hrs : Seen k r := ⟨_, getD0_mem k, hr0⟩
      have hrQ : r < Q := by
        rcases lt_trichotomy r Q with h | rfl | h
        · exact h
        · exact absurd hrs hQu'
        · exact absurd (seen_down k r Q hr hQ h hrs) hQu'
      have h1 : next (terms k) ≤ r * Q := Nat.sInf_le (cand_mem k r Q hr hr0 hr1 hQ hQu')
      have : r * Q < Q * Q := Nat.mul_lt_mul_of_pos_right hrQ hQ.pos
      show next (terms k) < Q * Q
      omega
    · exact ih hQu' x hx

lemma length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

/-- Every prime divides some term of the Enots Wolley sequence. -/
theorem every_prime_seen (p : ℕ) (hp : p.Prime) : ∃ k, Seen k p := by
  by_contra h
  simp only [not_exists] at h
  have hb := bound_of_unseen (p * p) p hp (h _)
  have hsub : (terms (p * p)).toFinset ⊆ Finset.range (p * p) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hb x hx)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (nodup_terms _), length_terms, Finset.card_range] at this
  omega

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-! ## Indexed view: `x k` is the newest term of `terms k` (so `x k = a_{k+2}` in OEIS offset 1). -/

noncomputable def x (k : ℕ) : ℕ := (terms k).getD 0 0

lemma x_succ (k : ℕ) : x (k + 1) = next (terms k) := rfl

lemma getD1_succ (k : ℕ) : (terms (k + 1)).getD 1 0 = x k := by
  rw [terms_succ]; rfl

lemma x_zero : x 0 = 2 := rfl

lemma getD1_zero : (terms 0).getD 1 0 = 1 := rfl

lemma mem_terms (k y : ℕ) : y ∈ terms k ↔ y = 1 ∨ ∃ j ≤ k, y = x j := by
  induction k with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false, Nat.le_zero, exists_eq_left]
    rw [x_zero]; tauto
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih, ← x_succ]
    constructor
    · rintro (h | h | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, rfl⟩
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_or_ge j (k + 1) with h | h
        · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
        · left; have : j = k + 1 := by omega
          subst this; rfl

lemma x_mem (j k : ℕ) (h : j ≤ k) : x j ∈ terms k := (mem_terms k _).2 (Or.inr ⟨j, h, rfl⟩)

lemma x_pos (k : ℕ) : 0 < x k := pos_of_mem (x_mem k k le_rfl)

lemma x_ne_of_lt {i j : ℕ} (h : j < i) : x i ≠ x j := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  intro he
  have := (next_spec _ (inv_terms i)).2.1
  rw [← x_succ, he] at this
  exact this (x_mem j i (by omega))

lemma x_injective : Function.Injective x := by
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h.symm (x_ne_of_lt hij)
  · rfl
  · exact absurd h (x_ne_of_lt hij)

/-- The admissible-candidate set at prefix `L`. -/
def Adm (L : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0) ∧ Nat.gcd m (L.getD 1 0) = 1 ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ L.getD 0 0

lemma x_succ_le (k m : ℕ) (h : Adm (terms k) m) : x (k + 1) ≤ m := Nat.sInf_le h

lemma x_succ_adm (k : ℕ) : Adm (terms k) (x (k + 1)) := next_spec _ (inv_terms k)

lemma bound_terms (K : ℕ) : ∃ M, ∀ y ∈ terms K, y ≤ M :=
  ⟨(terms K).sum, fun _ hy => List.le_sum_of_mem hy⟩

lemma unseen_of_big (K Q M : ℕ) (hM : ∀ y ∈ terms K, y ≤ M) (hQ : M < Q) : ¬ Seen K Q := by
  rintro ⟨y, hy, hd⟩
  have := Nat.le_of_dvd (pos_of_mem hy) hd
  have := hM y hy
  omega

/-- Nichols Lemma 2.3: a debut term is `b * Q` with `b` a prime of the predecessor avoiding the
term before it. -/
theorem debut_shape (k Q : ℕ) (hQ : Q.Prime) (hQd : Q ∣ x (k + 1)) (hQu : ¬ Seen k Q) :
    ∃ b, b.Prime ∧ b ∣ x k ∧ ¬ b ∣ (terms k).getD 1 0 ∧ x (k + 1) = b * Q := by
  obtain ⟨hpos, -, hg0, hg1, -⟩ := x_succ_adm k
  obtain ⟨b, hb, hbd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg0)
  have hbn : b ∣ x (k + 1) := hbd.trans (Nat.gcd_dvd_left _ _)
  have hb0 : b ∣ x k := hbd.trans (Nat.gcd_dvd_right _ _)
  have hb1 : ¬ b ∣ (terms k).getD 1 0 := by
    intro h
    have := Nat.dvd_gcd hbn h
    rw [hg1] at this
    exact hb.one_lt.ne' (Nat.dvd_one.mp this)
  have hle : x (k + 1) ≤ b * Q := x_succ_le k _ (cand_mem k b Q hb hb0 hb1 hQ hQu)
  have hbQ : b ≠ Q := by
    rintro rfl; exact hQu ⟨_, getD0_mem k, hb0⟩
  have hdiv : b * Q ∣ x (k + 1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hb hQ).mpr hbQ) hbn hQd
  exact ⟨b, hb, hb0, hb1, le_antisymm hle (Nat.le_of_dvd hpos hdiv)⟩

/-- Infinitely many debuts, with arbitrarily large debut primes. -/
theorem debut_exists (K B : ℕ) : ∃ k ≥ K, ∃ Q, Q.Prime ∧ B < Q ∧ Q ∣ x (k + 1) ∧ ¬ Seen k Q := by
  obtain ⟨M, hM⟩ := bound_terms K
  obtain ⟨Q, hQge, hQ⟩ := Nat.exists_infinite_primes (M + B + 1)
  have hu : ¬ Seen K Q := unseen_of_big K Q M hM (by omega)
  have hex : ∃ k, Seen k Q := every_prime_seen Q hQ
  classical
  let k' := Nat.find hex
  have hk' : Seen k' Q := Nat.find_spec hex
  have hmin : ∀ j < k', ¬ Seen j Q := fun j hj => Nat.find_min hex hj
  have hK : K < k' := by
    by_contra h
    exact hu (seen_mono' (by omega) hk')
  obtain ⟨k, hk⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
  have hku : ¬ Seen k Q := hmin k (by omega)
  refine ⟨k, by omega, Q, hQ, by omega, ?_, hku⟩
  obtain ⟨y, hy, hd⟩ := hk'
  rw [hk, terms_succ] at hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hd
  · exact absurd ⟨y, hy, hd⟩ hku

/-- Bounded values occur only finitely often (terms are distinct). -/
lemma not_frequently_bounded (B : ℕ) : ¬ ∀ K, ∃ k ≥ K, x k < B := by
  intro h
  have hinf : {k | x k < B}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun K => ?_
    obtain ⟨k, hk, hb⟩ := h (K + 1)
    exact ⟨k, hb, by omega⟩
  have himg : (x '' {k | x k < B}).Infinite := hinf.image (x_injective.injOn)
  apply himg
  apply (Set.finite_Iio B).subset
  rintro _ ⟨k, hk, rfl⟩
  exact hk

/-- Nichols Lemma 4.1 (Shannon–Sloane Theorem 6): every prime divides infinitely many terms. -/
theorem prime_recurs (p : ℕ) (hp : p.Prime) : ∀ K, ∃ k ≥ K, p ∣ x k := by
  by_contra hcon
  simp only [not_forall, not_exists, not_and] at hcon
  obtain ⟨K, hK⟩ := hcon
  obtain ⟨M, hM⟩ := bound_terms K
  set J := M + 1 with hJ
  have hpJ : M < p ^ J := lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.lt_pow_self hp.one_lt).le
  apply not_frequently_bounded (p ^ (J + 1))
  intro K'
  obtain ⟨k, hk, Q, hQ, hQp, hQd, hQu⟩ := debut_exists (K + K') p
  obtain ⟨b, hb, hbk, -, hbQ⟩ := debut_shape k Q hQ hQd hQu
  refine ⟨k + 3, by omega, ?_⟩
  have hp0 : ¬ p ∣ x k := hK k (by omega)
  have hp1 : ¬ p ∣ x (k + 1) := hK (k + 1) (by omega)
  have hp2 : ¬ p ∣ x (k + 2) := hK (k + 2) (by omega)
  have hQk : ¬ Q ∣ x k := fun h => hQu ⟨_, x_mem k k le_rfl, h⟩
  -- the term W = x (k+2)
  obtain ⟨hWpos, -, hWg0, hWg1, r, hr, hrW, hrn⟩ := x_succ_adm (k + 1)
  rw [getD1_succ] at hWg1
  change 1 < Nat.gcd (x (k + 2)) (x (k + 1)) at hWg0
  change ¬ r ∣ x (k + 1) at hrn
  -- p * Q is admissible at W
  have hadm : Adm (terms (k + 1)) (p * Q) := by
    refine ⟨Nat.mul_pos hp.pos hQ.pos, ?_, ?_, ?_, p, hp, dvd_mul_right _ _, hp1⟩
    · intro hm
      rcases (mem_terms _ _).1 hm with h1 | ⟨j, hj, hjx⟩
      · have := Nat.mul_le_mul hp.two_le hQ.two_le; omega
      · rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
        · exact hQu ⟨x j, x_mem j k (by omega), hjx ▸ dvd_mul_left _ _⟩
        · have : j = k + 1 := by omega
          subst this
          exact hp1 (hjx ▸ dvd_mul_right _ _)
    · change 1 < Nat.gcd (p * Q) (x (k + 1))
      have hd : Q ∣ Nat.gcd (p * Q) (x (k + 1)) := Nat.dvd_gcd (dvd_mul_left _ _) hQd
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (x_pos _)) hd
      have := hQ.two_le; omega
    · rw [getD1_succ]
      exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).mpr hp0)
        ((Nat.Prime.coprime_iff_not_dvd hQ).mpr hQk)
  have hWle : x (k + 2) ≤ p * Q := x_succ_le (k + 1) _ hadm
  have hWne : x (k + 2) ≠ p * Q := fun h => hp2 (h ▸ dvd_mul_right _ _)
  have hWlt : x (k + 2) < p * Q := lt_of_le_of_ne hWle hWne
  -- Q ∣ W
  obtain ⟨c, hc, hcd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hWg0)
  have hcW : c ∣ x (k + 2) := hcd.trans (Nat.gcd_dvd_left _ _)
  have hc1 : c ∣ x (k + 1) := hcd.trans (Nat.gcd_dvd_right _ _)
  have hbW : ¬ b ∣ x (k + 2) := by
    intro h
    have := Nat.dvd_gcd h hbk
    rw [hWg1] at this
    exact hb.one_lt.ne' (Nat.dvd_one.mp this)
  have hQW : Q ∣ x (k + 2) := by
    rw [hbQ] at hc1
    rcases (Nat.Prime.dvd_mul hc).1 hc1 with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hc hb).1 h] at hcW; exact absurd hcW hbW
    · rwa [(Nat.prime_dvd_prime_iff_eq hc hQ).1 h] at hcW
  obtain ⟨v, hv⟩ := hQW
  have hvp : v < p := by
    rw [hv] at hWlt
    rw [mul_comm p Q] at hWlt
    exact Nat.lt_of_mul_lt_mul_left hWlt
  have hrQ : r ≠ Q := by rintro rfl; exact hrn (hbQ ▸ dvd_mul_left _ _)
  have hrv : r ∣ v := by
    rw [hv] at hrW
    rcases (Nat.Prime.dvd_mul hr).1 hrW with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hQ).1 h) hrQ
    · exact h
  have hvpos : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hv; have := x_pos (k + 2); omega
    · exact h
  have hv2 : 2 ≤ v := le_trans hr.two_le (Nat.le_of_dvd hvpos hrv)
  have hbv : ¬ b ∣ v := fun h => hbW (hv ▸ Dvd.dvd.mul_left h Q)
  have hQv : ¬ Q ∣ v := fun h => by have := Nat.le_of_dvd hvpos h; omega
  -- the candidate m = p^J * v at C = x (k+3)
  have hJpos : 0 < J := by omega
  have hadm2 : Adm (terms (k + 2)) (p ^ J * v) := by
    refine ⟨Nat.mul_pos (pow_pos hp.pos _) hvpos, ?_, ?_, ?_, p, hp,
      dvd_mul_of_dvd_left (dvd_pow_self p hJpos.ne') _, hp2⟩
    · intro hm
      rcases (mem_terms _ _).1 hm with h1 | ⟨j, hj, hjx⟩
      · have : 2 ≤ p ^ J * v := le_trans hv2 (Nat.le_mul_of_pos_left v (pow_pos hp.pos _))
        omega
      · have hpj : p ∣ x j := hjx ▸ dvd_mul_of_dvd_left (dvd_pow_self p hJpos.ne') _
        rcases Nat.lt_or_ge j K with hjK | hjK
        · have := hM _ (x_mem j K hjK.le)
          have : p ^ J ≤ p ^ J * v := Nat.le_mul_of_pos_right _ hvpos
          omega
        · exact hK j hjK hpj
    · change 1 < Nat.gcd (p ^ J * v) (x (k + 2))
      have hd : v ∣ Nat.gcd (p ^ J * v) (x (k + 2)) :=
        Nat.dvd_gcd (dvd_mul_left _ _) (hv ▸ dvd_mul_left _ _)
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (x_pos _)) hd
      omega
    · rw [getD1_succ, hbQ]
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.pow_left
        rw [← hbQ]
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hp1
      · exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hb).mpr hbv).symm
          ((Nat.Prime.coprime_iff_not_dvd hQ).mpr hQv).symm
  have hC := x_succ_le (k + 2) _ hadm2
  calc x (k + 3) ≤ p ^ J * v := hC
    _ < p ^ J * p := Nat.mul_lt_mul_of_pos_left hvp (pow_pos hp.pos _)
    _ = p ^ (J + 1) := (pow_succ p J).symm

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-! ## Reduction: Nichols' episode-exclusion theorem (Thm 8.5) ⇒ surjectivity ⇒ A337276 -/

/-- `y` is free of the prime support of `m`. -/
def Free (m y : ℕ) : Prop := ∀ q, q.Prime → q ∣ m → ¬ q ∣ y

/-- `m` occurs in the (corrected) Enots Wolley sequence. -/
def Appears (m : ℕ) : Prop := ∃ k, m ∈ terms k

/-- `m` has at least two distinct prime divisors. -/
def TwoPrimes (m : ℕ) : Prop := ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m

/-- **Named hypothesis** (Nichols, arXiv:2609.18054, Theorem 8.5, "episode exclusion after a
¬Sat-cutoff", the analytic heart of the paper, proved there with the prime number theorem and
Mertens' estimate). If an integer `m` with two distinct prime factors never occurs (so its exact
support `T = P(m)` is not saturated), then only finitely many `T`-covered episodes begin, i.e.
from some index on a `T`-free term is always followed by a `T`-free term. -/
def EpisodeExclusion : Prop :=
  ∀ m : ℕ, 0 < m → TwoPrimes m → ¬ Appears m →
    ∃ N, ∀ k ≥ N, Free m (x k) → Free m (x (k + 1))

/-- Nichols Lemma 9.1: under episode exclusion, an omitted `m` makes `P(m)` an eventual prime
cover (every late term shares a prime with `m`). Uses `prime_recurs` (Lemma 4.1). -/
theorem eventual_cover (hE : EpisodeExclusion) (m : ℕ) (hm : 0 < m) (h2 : TwoPrimes m)
    (hna : ¬ Appears m) : ∃ N, ∀ k ≥ N, ¬ Free m (x k) := by
  obtain ⟨N, hN⟩ := hE m hm h2 hna
  obtain ⟨p, -, hp, -, -, hpm, -⟩ := h2
  refine ⟨N, fun k0 hk0 hfree => ?_⟩
  have hall : ∀ j, Free m (x (k0 + j)) := by
    intro j
    induction j with
    | zero => simpa using hfree
    | succ j ih => exact hN (k0 + j) (by omega) ih
  obtain ⟨k, hk, hpk⟩ := prime_recurs p hp k0
  have := hall (k - k0)
  rw [show k0 + (k - k0) = k by omega] at this
  exact this p hp hpm hpk

lemma prime_dvd_two_primes {q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h : q ∣ r * s) : q = r ∨ q = s := by
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hr).1 h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hs).1 h)

/-- Nichols Theorem 1.1 (surjectivity onto integers with ≥ 2 distinct prime factors),
conditional on `EpisodeExclusion`; includes Nichols Lemma 9.2 (disjoint eventual covers are
impossible). -/
theorem surjective_of_episodeExclusion (hE : EpisodeExclusion) (m : ℕ) (hm : 0 < m)
    (h2 : TwoPrimes m) : Appears m := by
  by_contra hna
  obtain ⟨N, hN⟩ := eventual_cover hE m hm h2 hna
  obtain ⟨M, hM⟩ := bound_terms N
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (M + m + 1)
  obtain ⟨s, hs1, hs⟩ := Nat.exists_infinite_primes (r + 1)
  have hrm : ¬ r ∣ m := fun h => by have := Nat.le_of_dvd hm h; omega
  have hsm : ¬ s ∣ m := fun h => by have := Nat.le_of_dvd hm h; omega
  have hrs_ge : r ≤ r * s := Nat.le_mul_of_pos_right r hs.pos
  have hu2 : TwoPrimes (r * s) :=
    ⟨r, s, hr, hs, by omega, dvd_mul_right _ _, dvd_mul_left _ _⟩
  have hupos : 0 < r * s := Nat.mul_pos hr.pos hs.pos
  have huna : ¬ Appears (r * s) := by
    rintro ⟨k, hk⟩
    rcases (mem_terms k _).1 hk with h1 | ⟨j, -, hj⟩
    · have := hr.two_le; omega
    · rcases Nat.lt_or_ge j N with hjN | hjN
      · have := hM _ (x_mem j N hjN.le); omega
      · apply hN j hjN
        intro q hq hqm hqx
        rw [← hj] at hqx
        rcases prime_dvd_two_primes hq hr hs hqx with rfl | rfl
        · exact hrm hqm
        · exact hsm hqm
  obtain ⟨N', hN'⟩ := eventual_cover hE (r * s) hupos hu2 huna
  obtain ⟨k, hk, Q, hQ, hQB, hQd, hQu⟩ := debut_exists (N + N') (s + m)
  obtain ⟨b, hb, -, -, hbQ⟩ := debut_shape k Q hQ hQd hQu
  -- covered by P(m): the old prime b divides m
  have hbm : b ∣ m := by
    by_contra hbm
    apply hN (k + 1) (by omega)
    intro q hq hqm hqx
    rw [hbQ] at hqx
    rcases prime_dvd_two_primes hq hb hQ hqx with rfl | rfl
    · exact hbm hqm
    · have := Nat.le_of_dvd hm hqm; omega
  -- covered by {r, s}: b ∈ {r, s}
  apply hN' (k + 1) (by omega)
  intro q hq hqu hqx
  rw [hbQ] at hqx
  rcases prime_dvd_two_primes hq hb hQ hqx with rfl | rfl
  · rcases prime_dvd_two_primes hq hr hs hqu with rfl | rfl
    · exact hrm hbm
    · exact hsm hbm
  · have := Nat.le_of_dvd hupos hqu
    have : s ≤ s := le_rfl
    rcases prime_dvd_two_primes hq hr hs hqu with h | h <;> omega

lemma rev_getD (k j : ℕ) (h : j ≤ k) : (terms k).reverse.getD (j + 1) 0 = x j := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ k ih =>
    have hlen : (terms k).reverse.length = k + 2 := by rw [List.length_reverse, length_terms]
    rw [terms_succ, List.reverse_cons, ← x_succ]
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · rw [← ih (by omega)]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · have : j = k + 1 := by omega
      subst this
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen]
      simp

/-- From an occurrence in some prefix to an OEIS index of `wolley`. -/
lemma wolley_of_appears (m : ℕ) (h : Appears m) (h1 : m ≠ 1) : ∃ k, 1 ≤ k ∧ wolley k = m := by
  obtain ⟨k, hk⟩ := h
  rcases (mem_terms k m).1 hk with h | ⟨j, -, rfl⟩
  · exact absurd h h1
  · refine ⟨j + 2, by omega, ?_⟩
    show (terms (j + 2)).reverse.getD (j + 2 - 1) 0 = x j
    rw [show j + 2 - 1 = j + 1 by omega]
    exact rev_getD (j + 2) j (by omega)

/-- **Conditional A337276** (the corrected `main`): if Nichols' episode-exclusion theorem holds,
then for every odd `n`, `2 n` occurs in the Enots Wolley sequence. -/
theorem main_of_episodeExclusion (hE : EpisodeExclusion) :
    ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ wolley k = 2 * n := by
  intro n hn
  have hn0 : 0 < n := hn.pos
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨2, by norm_num, rfl⟩
  apply wolley_of_appears _ _ (by omega)
  apply surjective_of_episodeExclusion hE _ (by omega)
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hqn)
  exact ⟨2, q, Nat.prime_two, hq, hq2.symm, dvd_mul_right _ _, Dvd.dvd.mul_left hqn 2⟩

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

example (hE : EpisodeExclusion) :
    ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ wolley k = 2 * n := main_of_episodeExclusion hE

/-! ## Elementary lemmas of Nichols §2.1–2.4 (cutoff, full-return rule, episode grammar) -/

/-- `y` contains every prime of `m` (`P(m)`-full). -/
def Full (m y : ℕ) : Prop := ∀ q, q.Prime → q ∣ m → q ∣ y

/-- Nichols Lemma 2.2 / 2.7(3): an omitted `m` is admissible only finitely often
(each such selection is a distinct smaller value). -/
theorem cutoff_exists (m : ℕ) (hna : ¬ Appears m) : ∃ n0, ∀ k ≥ n0, ¬ Adm (terms k) m := by
  by_contra h
  simp only [not_exists, not_forall, not_not] at h
  apply not_frequently_bounded m
  intro K
  obtain ⟨k, hk, hadm⟩ := h K
  refine ⟨k + 1, by omega, lt_of_le_of_ne (x_succ_le k m hadm) ?_⟩
  intro he
  exact hna ⟨k + 1, he ▸ x_mem (k + 1) (k + 1) le_rfl⟩

lemma coprime_of_free {m y : ℕ} (h : Free m y) : Nat.Coprime m y :=
  Nat.coprime_of_dvd fun q hq hqm hqy => h q hq hqm hqy

/-- Nichols Lemma 2.11 (full-return rule): after a cutoff for an omitted `m`, a covered term
that follows a `P(m)`-free term is `P(m)`-full. -/
theorem full_return (m : ℕ) (hm : 0 < m) (hna : ¬ Appears m) (n0 : ℕ)
    (hcut : ∀ k ≥ n0, ¬ Adm (terms k) m) (k : ℕ) (hk : n0 ≤ k + 1)
    (hfree : Free m (x k)) (hcov : ¬ Free m (x (k + 1))) : Full m (x (k + 1)) := by
  by_contra hnf
  apply hcut (k + 1) hk
  simp only [Free, not_forall, not_not] at hcov
  obtain ⟨q, hq, hqm, hqx⟩ := hcov
  simp only [Full, not_forall] at hnf
  obtain ⟨t, ht, htm, htx⟩ := hnf
  refine ⟨hm, fun h => hna ⟨k + 1, h⟩, ?_, ?_, t, ht, htm, htx⟩
  · change 1 < Nat.gcd m (x (k + 1))
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hqm hqx)
    have := hq.two_le; omega
  · rw [getD1_succ]; exact coprime_of_free hfree

/-- Lag-two disjointness: the term two after a `P(m)`-full term is `P(m)`-free. -/
theorem free_after_full (m k : ℕ) (hfull : Full m (x (k + 1))) : Free m (x (k + 3)) := by
  intro q hq hqm hqx
  obtain ⟨-, -, -, hg1, -⟩ := x_succ_adm (k + 2)
  rw [getD1_succ] at hg1
  have := Nat.dvd_gcd hqx (hfull q hq hqm)
  rw [hg1] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

/-- Nichols Corollary 2.12 (episode grammar): after a cutoff, a covered episode starts with a
full term and has length at most two; in particular a proper term right after the start is
preceded by a full term. -/
theorem episode_grammar (m : ℕ) (hm : 0 < m) (hna : ¬ Appears m) (n0 : ℕ)
    (hcut : ∀ k ≥ n0, ¬ Adm (terms k) m) (k : ℕ) (hk : n0 ≤ k + 1)
    (hfree : Free m (x k)) (hcov : ¬ Free m (x (k + 1))) :
    Full m (x (k + 1)) ∧ Free m (x (k + 3)) :=
  let h := full_return m hm hna n0 hcut k hk hfree hcov
  ⟨h, free_after_full m k h⟩

/-- **Weaker named hypothesis**: for an omitted `m` with two distinct prime factors, only
finitely many times does a `P(m)`-free term get followed by a `P(m)`-full term ("full starts").
This is exactly what Nichols' weighted prime-exchange argument (§§4.2–8) rules out. -/
def FullStartFinite : Prop :=
  ∀ m : ℕ, 0 < m → TwoPrimes m → ¬ Appears m →
    ∃ N, ∀ k ≥ N, Free m (x k) → ¬ Full m (x (k + 1))

theorem episodeExclusion_of_fullStartFinite (h : FullStartFinite) : EpisodeExclusion := by
  intro m hm h2 hna
  obtain ⟨n0, hcut⟩ := cutoff_exists m hna
  obtain ⟨N, hN⟩ := h m hm h2 hna
  refine ⟨N + n0, fun k hk hfree => ?_⟩
  by_contra hcov
  exact hN k (by omega) hfree (full_return m hm hna n0 hcut k (by omega) hfree hcov)

/-- Conditional A337276 from the weaker hypothesis. -/
theorem main_of_fullStartFinite (h : FullStartFinite) :
    ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ wolley k = 2 * n :=
  main_of_episodeExclusion (episodeExclusion_of_fullStartFinite h)

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

open Classical in
/-- `cnt P N` = number of indices `i ≤ N` with `P i`. -/
noncomputable def cnt (P : ℕ → Prop) : ℕ → ℕ
  | 0 => if P 0 then 1 else 0
  | N + 1 => cnt P N + if P (N + 1) then 1 else 0

open Classical in
lemma cnt_eq_card (P : ℕ → Prop) (N : ℕ) :
    cnt P N = ((Finset.range (N + 1)).filter P).card := by
  induction N with
  | zero => by_cases h : P 0 <;> simp [cnt, h, Finset.filter_singleton]
  | succ N ih =>
    rw [cnt, ih, Finset.range_add_one (n := N + 1), Finset.filter_insert]
    by_cases h : P (N + 1)
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h]; rfl

lemma cnt_mono (P : ℕ → Prop) {a b : ℕ} (h : a ≤ b) : cnt P a ≤ cnt P b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (by rw [cnt]; omega)

/-- `y` is `P(m)`-proper: shares some but not all primes of `m`. -/
def Proper (m y : ℕ) : Prop := ¬ Free m y ∧ ¬ Full m y

/-- `F_N` and `P_N` of Nichols (Definition 2.9), counted over `x 0, …, x N`. -/
noncomputable def Fcount (m N : ℕ) : ℕ := cnt (fun i => Full m (x i)) N
noncomputable def Pcount (m N : ℕ) : ℕ := cnt (fun i => Proper m (x i)) N

/-- Lag-two disjointness, general index. -/
theorem free_two_after_full (m N : ℕ) (hfull : Full m (x N)) : Free m (x (N + 2)) := by
  intro q hq hqm hqx
  obtain ⟨-, -, -, hg1, -⟩ := x_succ_adm (N + 1)
  rw [getD1_succ] at hg1
  have := Nat.dvd_gcd hqx (hfull q hq hqm)
  rw [hg1] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

/-- Corollary 2.12, run form: after a free term at index `j ≥ n0`, the predecessor of any covered
term is free or full. -/
theorem pred_free_or_full (m : ℕ) (hm : 0 < m) (hna : ¬ Appears m) (n0 : ℕ)
    (hcut : ∀ k ≥ n0, ¬ Adm (terms k) m) (j : ℕ) (hj : n0 ≤ j) (hfj : Free m (x j)) :
    ∀ N ≥ j, ¬ Free m (x (N + 1)) → Free m (x N) ∨ Full m (x N) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro _; exact Or.inl hfj
  | succ N hN ih =>
    intro hcov
    by_cases hf : Free m (x (N + 1))
    · exact Or.inl hf
    · rcases ih hf with h | h
      · exact Or.inr (full_return m hm hna n0 hcut N (by omega) h hf)
      · exact absurd (free_two_after_full m N h) hcov

/-- Every proper term after such a free term is immediately preceded by a full term. -/
theorem proper_pred_full (m : ℕ) (hm : 0 < m) (hna : ¬ Appears m) (n0 : ℕ)
    (hcut : ∀ k ≥ n0, ¬ Adm (terms k) m) (j : ℕ) (hj : n0 ≤ j) (hfj : Free m (x j))
    (N : ℕ) (hN : j ≤ N) (hp : Proper m (x (N + 1))) : Full m (x N) := by
  rcases pred_free_or_full m hm hna n0 hcut j hj hfj N hN hp.1 with h | h
  · exact absurd (full_return m hm hna n0 hcut N (by omega) h hp.1) hp.2
  · exact h

/-- Nichols (3.1): after a cutoff, `P_N ≤ F_N + C₀`. -/
theorem proper_le_full_add (m : ℕ) (hm : 0 < m) (hna : ¬ Appears m) (n0 : ℕ)
    (hcut : ∀ k ≥ n0, ¬ Adm (terms k) m) (j : ℕ) (hj : n0 ≤ j) (hfj : Free m (x j)) :
    ∀ N, Pcount m N ≤ Fcount m N + (Pcount m j + 1) := by
  classical
  have key : ∀ N ≥ j, Pcount m N + (if Full m (x N) then 1 else 0) ≤
      Fcount m N + (Pcount m j + 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => split_ifs <;> omega
    | succ N hN ih =>
      have hP : Pcount m (N + 1) = Pcount m N + if Proper m (x (N + 1)) then 1 else 0 := rfl
      have hF : Fcount m (N + 1) = Fcount m N + if Full m (x (N + 1)) then 1 else 0 := rfl
      rw [hP, hF]
      by_cases hpr : Proper m (x (N + 1))
      · have hfN := proper_pred_full m hm hna n0 hcut j hj hfj N hN hpr
        rw [if_pos hfN] at ih
        simp only [if_pos hpr, if_neg hpr.2]
        omega
      · rw [if_neg hpr]
        split_ifs at ih ⊢ <;> omega
  intro N
  rcases Nat.lt_or_ge N j with h | h
  · have := cnt_mono (fun i => Proper m (x i)) h.le
    change Pcount m N ≤ Pcount m j at this
    omega
  · have := key N h
    split_ifs at this <;> omega

/-- **Counting hypothesis** (what Nichols §§4.2–8 prove analytically, (8.6) with δ_T > 0 together
with F_N → ∞ from Lemma 5.4): for an omitted `m` with two distinct prime factors, if
`P(m)`-full starts (a free term followed by a full term) recur forever, then the number of
`P(m)`-proper terms eventually exceeds the number of `P(m)`-full terms by any constant. -/
def ProperExcess : Prop :=
  ∀ m : ℕ, 0 < m → TwoPrimes m → ¬ Appears m →
    (∀ K, ∃ k ≥ K, Free m (x k) ∧ Full m (x (k + 1))) →
    ∀ C, ∃ N, Fcount m N + C < Pcount m N

theorem fullStartFinite_of_properExcess (h : ProperExcess) : FullStartFinite := by
  intro m hm h2 hna
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  have hinf : ∀ K, ∃ k ≥ K, Free m (x k) ∧ Full m (x (k + 1)) := by
    intro K
    obtain ⟨k, hk, hf, hfull⟩ := hcon K
    exact ⟨k, hk, hf, hfull⟩
  obtain ⟨n0, hcut⟩ := cutoff_exists m hna
  obtain ⟨j, hj, hfj, -⟩ := hinf n0
  obtain ⟨N, hN⟩ := h m hm h2 hna hinf (Pcount m j + 1)
  have := proper_le_full_add m hm hna n0 hcut j hj hfj N
  omega

/-- **Conditional A337276 from the counting hypothesis alone.** -/
theorem main_of_properExcess (h : ProperExcess) :
    ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ wolley k = 2 * n :=
  main_of_fullStartFinite (fullStartFinite_of_properExcess h)

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- Downward `p`-rescaling (Nichols Def. 4.2 / Lemma 4.3, the case used in Lemma 5.1): if
`p * h < f` and `f` is not of the form `p^(i+1) * h`, there is `i ≥ 1` with
`p^i * h < f < p * (p^i * h)`. -/
lemma rescale_down (p h f : ℕ) (hp : p.Prime) (hh : 0 < h) (hph : p * h < f)
    (hne : ∀ i, f ≠ p ^ (i + 1) * h) : ∃ i, 1 ≤ i ∧ p ^ i * h < f ∧ f < p * (p ^ i * h) := by
  classical
  have h1 : (fun i => p ^ i * h < f) 1 := by simpa using hph
  have hf1 : 1 ≤ f := by omega
  have hi1 := Nat.le_findGreatest (P := fun i => p ^ i * h < f) hf1 h1
  have hspec := Nat.findGreatest_spec (P := fun i => p ^ i * h < f) hf1 h1
  have hgr : ∀ k, Nat.findGreatest (fun i => p ^ i * h < f) f < k → k ≤ f → ¬ p ^ k * h < f :=
    fun k hk hkf => Nat.findGreatest_is_greatest (P := fun i => p ^ i * h < f) hk hkf
  have hfle := Nat.findGreatest_le (P := fun i => p ^ i * h < f) f
  generalize Nat.findGreatest (fun i => p ^ i * h < f) f = i at hi1 hspec hgr hfle
  refine ⟨i, hi1, hspec, ?_⟩
  have hnext : ¬ p ^ (i + 1) * h < f := by
    by_cases hif : i + 1 ≤ f
    · exact hgr (i + 1) (Nat.lt_succ_self i) hif
    · intro _
      have hif' : i = f := by omega
      have hlt : i < p ^ i := Nat.lt_pow_self hp.one_lt
      have : p ^ i ≤ p ^ i * h := Nat.le_mul_of_pos_right _ hh
      omega
  have := hne i
  rw [pow_succ, mul_comm (p ^ i) p, mul_assoc] at hnext this
  omega

/-- **Nichols Lemma 5.1 (near-height proper replacement).** Let `p ≠ q` be primes dividing `m`.
If `f = x (k+2)` is `P(m)`-full and its predecessor `x (k+1)` is `P(m)`-free or `P(m)`-full,
then some earlier term `w = x j` (`j ≤ k+1`) is `P(m)`-proper with `f < p * w` and `w < f`. -/
theorem near_height_replacement (m p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m) (k : ℕ) (hf : Full m (x (k + 2)))
    (hB : Free m (x (k + 1)) ∨ Full m (x (k + 1))) :
    ∃ j ≤ k + 1, Proper m (x j) ∧ x (k + 2) < p * x j ∧ x j < x (k + 2) := by
  obtain ⟨hfpos, -, hg0, hg1, r, hr, hrf, hrn⟩ := x_succ_adm (k + 1)
  rw [getD1_succ] at hg1
  change 1 < Nat.gcd (x (k + 2)) (x (k + 1)) at hg0
  change ¬ r ∣ x (k + 1) at hrn
  have hnotA : ∀ t, t.Prime → t ∣ x (k + 2) → ¬ t ∣ x k := by
    intro t ht htf htA
    have := Nat.dvd_gcd htf htA
    rw [hg1] at this
    exact ht.one_lt.ne' (Nat.dvd_one.mp this)
  -- protected outside prime h
  obtain ⟨h, hh, hhf, hhT, hhB⟩ : ∃ h, h.Prime ∧ h ∣ x (k + 2) ∧ ¬ h ∣ m ∧
      ((Free m (x (k + 1)) ∧ h ∣ x (k + 1)) ∨ (Full m (x (k + 1)) ∧ ¬ h ∣ x (k + 1))) := by
    rcases hB with hfr | hfu
    · obtain ⟨h, hh, hhd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg0)
      have hB' : h ∣ x (k + 1) := hhd.trans (Nat.gcd_dvd_right _ _)
      exact ⟨h, hh, hhd.trans (Nat.gcd_dvd_left _ _), fun hm => hfr h hh hm hB',
        Or.inl ⟨hfr, hB'⟩⟩
    · exact ⟨r, hr, hrf, fun hm => hrn (hfu r hr hm), Or.inr ⟨hfu, hrn⟩⟩
  have hhp : h ≠ p := by rintro rfl; exact hhT hpm
  have hhq : h ≠ q := by rintro rfl; exact hhT hqm
  have hpf := hf p hp hpm
  have hqf := hf q hq hqm
  -- p * q * h ∣ f, so p * h < f
  have hcop1 : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpqf : p * q ∣ x (k + 2) := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop1 hpf hqf
  have hcop2 : Nat.Coprime (p * q) h :=
    Nat.Coprime.mul ((Nat.coprime_primes hp hh).mpr hhp.symm) ((Nat.coprime_primes hq hh).mpr hhq.symm)
  have hpqhf : p * q * h ∣ x (k + 2) := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 hpqf hhf
  have hle := Nat.le_of_dvd hfpos hpqhf
  have hph : p * h < x (k + 2) := by
    have : p * h * 2 ≤ p * h * q := Nat.mul_le_mul_left _ hq.two_le
    have : 0 < p * h := Nat.mul_pos hp.pos hh.pos
    nlinarith [mul_comm q h, mul_assoc p q h, mul_assoc p h q]
  have hne : ∀ i, x (k + 2) ≠ p ^ (i + 1) * h := by
    intro i he
    rw [he] at hqf
    rcases (Nat.Prime.dvd_mul hq).1 hqf with h1 | h1
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1)).symm
    · exact hhq ((Nat.prime_dvd_prime_iff_eq hq hh).1 h1).symm
  obtain ⟨i, hi1, hwlt, hwgt⟩ := rescale_down p h _ hp hh.pos hph hne
  set w := p ^ i * h with hw
  have hpw : p ∣ w := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hhw : h ∣ w := dvd_mul_left _ _
  have hwpos : 0 < w := Nat.mul_pos (pow_pos hp.pos _) hh.pos
  -- w is not new (otherwise it would be a smaller admissible candidate)
  have hmem : w ∈ terms (k + 1) := by
    by_contra hnm
    have hadm : Adm (terms (k + 1)) w := by
      refine ⟨hwpos, hnm, ?_, ?_, ?_⟩
      · change 1 < Nat.gcd w (x (k + 1))
        rcases hhB with ⟨-, hd⟩ | ⟨hfu, -⟩
        · have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hwpos) (Nat.dvd_gcd hhw hd)
          have := hh.two_le; omega
        · have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hwpos) (Nat.dvd_gcd hpw (hfu p hp hpm))
          have := hp.two_le; omega
      · rw [getD1_succ]
        exact Nat.Coprime.mul (Nat.Coprime.pow_left _
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr (hnotA p hp hpf)))
          ((Nat.Prime.coprime_iff_not_dvd hh).mpr (hnotA h hh hhf))
      · rcases hhB with ⟨hfr, -⟩ | ⟨-, hnd⟩
        · exact ⟨p, hp, hpw, hfr p hp hpm⟩
        · exact ⟨h, hh, hhw, hnd⟩
    have := x_succ_le (k + 1) w hadm
    change x (k + 2) ≤ w at this
    omega
  rcases (mem_terms _ _).1 hmem with h1 | ⟨j, hj, hjw⟩
  · have := Nat.le_of_dvd hwpos hpw; have := hp.two_le
    have := Nat.le_of_dvd hwpos hhw; have := hh.two_le
    have : p * h ≤ w := by
      rw [hw]
      exact Nat.mul_le_mul_right _ (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi1)
    nlinarith
  refine ⟨j, hj, ⟨fun hfr => hfr p hp hpm (hjw ▸ hpw), fun hfu => ?_⟩, hjw ▸ hwgt, hjw ▸ hwlt⟩
  have hqw : q ∣ w := hjw ▸ hfu q hq hqm
  rcases (Nat.Prime.dvd_mul hq).1 hqw with h1 | h1
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1)).symm
  · exact hhq ((Nat.prime_dvd_prime_iff_eq hq hh).1 h1).symm

/-- **Nichols Corollary 5.2, first part (5.1)**: after a cutoff and a free term at `j ≥ n0`, every
later full term `f` lies below `p` times some earlier proper value. -/
theorem full_envelope (m p q : ℕ) (hm : 0 < m) (hna : ¬ Appears m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) (n0 : ℕ) (hcut : ∀ k ≥ n0, ¬ Adm (terms k) m)
    (j : ℕ) (hj : n0 ≤ j) (hfj : Free m (x j)) (k : ℕ) (hk : j ≤ k + 1)
    (hf : Full m (x (k + 2))) : ∃ i ≤ k + 1, Proper m (x i) ∧ x (k + 2) < p * x i := by
  have hcov : ¬ Free m (x (k + 2)) := fun hfr => hfr p hp hpm (hf p hp hpm)
  have hB := pred_free_or_full m hm hna n0 hcut j hj hfj (k + 1) hk hcov
  obtain ⟨i, hi, hpr, hlt, -⟩ := near_height_replacement m p q hp hq hpq hpm hqm k hf hB
  exact ⟨i, hi, hpr, hlt⟩

/-- **Nichols Corollary 5.2, second part**: if full starts recur forever, proper values are
unbounded (so there are arbitrarily large proper records). -/
theorem proper_unbounded (m p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m) (hinf : ∀ K, ∃ k ≥ K, Free m (x k) ∧ Full m (x (k + 1))) :
    ∀ B, ∃ i, Proper m (x i) ∧ B < x i := by
  intro B
  have : ∃ k, Free m (x (k + 1)) ∧ Full m (x (k + 2)) ∧ p * B < x (k + 2) := by
    by_contra hc
    simp only [not_exists, not_and, not_lt] at hc
    apply not_frequently_bounded (p * B + 1)
    intro K
    obtain ⟨k, hk, hfr, hfu⟩ := hinf (K + 1)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨k' + 2, by omega, by have := hc k' hfr hfu; omega⟩
  obtain ⟨k, hfr, hfu, hbig⟩ := this
  obtain ⟨i, -, hpr, hlt, -⟩ := near_height_replacement m p q hp hq hpq hpm hqm k hfu (Or.inl hfr)
  refine ⟨i, hpr, ?_⟩
  by_contra hle
  have : p * x i ≤ p * B := Nat.mul_le_mul_left _ (by omega)
  omega

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-! ## More elementary lemmas: range, historical values (Lemma 2.2), Lemma 5.4 family, Lemma 7.3 -/

/-- Every term after the seeds has two distinct prime factors (the easy half of Theorem 1.1). -/
theorem twoPrimes_x_succ (k : ℕ) : TwoPrimes (x (k + 1)) := by
  obtain ⟨-, -, hg0, -, r, hr, hrd, hrn⟩ := x_succ_adm k
  change 1 < Nat.gcd (x (k + 1)) (x k) at hg0
  change ¬ r ∣ x k at hrn
  obtain ⟨b, hb, hbd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg0)
  have hbk : b ∣ x k := hbd.trans (Nat.gcd_dvd_right _ _)
  exact ⟨b, r, hb, hr, by rintro rfl; exact hrn hbk, hbd.trans (Nat.gcd_dvd_left _ _), hrd⟩

/-- Lemma 2.2 (first part): a locally admissible value below the selected term was already used. -/
theorem historical (k w : ℕ) (hw : 0 < w) (hov : 1 < Nat.gcd w (x k))
    (hlag : Nat.gcd w ((terms k).getD 1 0) = 1)
    (hnov : ∃ p, p.Prime ∧ p ∣ w ∧ ¬ p ∣ x k) (hlt : w < x (k + 1)) : w ∈ terms k := by
  by_contra hn
  have := x_succ_le k w ⟨hw, hn, hov, hlag, hnov⟩
  omega

lemma coprime_of_dvd_coprime {d f a : ℕ} (hd : d ∣ f) (h : Nat.gcd f a = 1) : Nat.Coprime d a :=
  Nat.Coprime.coprime_dvd_left hd h

/-- **Nichols Lemma 7.3 (local core)**: let `f = x (k+2)` be `P(m)`-full with predecessor
`B = x (k+1)` free or full, `h` a protected outside prime (`h ∣ f`, `h ∤ m`, and `h ∣ B` if `B`
is free, `h ∤ B` if `B` is full), `t ≠ q` primes of `m`, `d ∣ f` with `h ∣ d` and `d` coprime to
`m`, and `ℓ` a prime not dividing `m` nor `A = x k`. Then `w = t * d * ℓ < f` is an earlier
`P(m)`-proper term. -/
theorem exchange_historical (m t q : ℕ) (ht : t.Prime) (hq : q.Prime) (htq : t ≠ q)
    (htm : t ∣ m) (hqm : q ∣ m) (k : ℕ) (hf : Full m (x (k + 2))) (h d l : ℕ) (hh : h.Prime)
    (hhB : (Free m (x (k + 1)) ∧ h ∣ x (k + 1)) ∨ (Full m (x (k + 1)) ∧ ¬ h ∣ x (k + 1)))
    (hhd : h ∣ d) (hdf : d ∣ x (k + 2)) (hdm : Nat.Coprime d m) (hl : l.Prime) (hlm : ¬ l ∣ m)
    (hlA : ¬ l ∣ x k) (hlt : t * d * l < x (k + 2)) :
    ∃ j ≤ k + 1, x j = t * d * l ∧ Proper m (x j) := by
  obtain ⟨hfpos, -, -, hg1, -⟩ := x_succ_adm (k + 1)
  rw [getD1_succ] at hg1
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdf hfpos
  have hwpos : 0 < t * d * l := Nat.mul_pos (Nat.mul_pos ht.pos hdpos) hl.pos
  have htw : t ∣ t * d * l := Dvd.dvd.mul_right (dvd_mul_right t d) l
  have hhw : h ∣ t * d * l := Dvd.dvd.mul_right (Dvd.dvd.mul_left hhd t) l
  have htA : ¬ t ∣ x k := fun h1 => by
    have := Nat.dvd_gcd (hf t ht htm) h1; rw [hg1] at this
    exact ht.one_lt.ne' (Nat.dvd_one.mp this)
  have hmem : t * d * l ∈ terms (k + 1) := by
    apply historical (k + 1) _ hwpos
    · rcases hhB with ⟨-, hd⟩ | ⟨hfu, -⟩
      · have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hwpos) (Nat.dvd_gcd hhw hd)
        have := hh.two_le; omega
      · have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hwpos) (Nat.dvd_gcd htw (hfu t ht htm))
        have := ht.two_le; omega
    · rw [getD1_succ]
      exact Nat.Coprime.mul (Nat.Coprime.mul ((Nat.Prime.coprime_iff_not_dvd ht).mpr htA)
        (coprime_of_dvd_coprime hdf hg1)) ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlA)
    · rcases hhB with ⟨hfr, -⟩ | ⟨-, hnd⟩
      · exact ⟨t, ht, htw, hfr t ht htm⟩
      · exact ⟨h, hh, hhw, hnd⟩
    · exact hlt
  rcases (mem_terms _ _).1 hmem with h1 | ⟨j, hj, hjw⟩
  · have := Nat.le_of_dvd hwpos htw; have := ht.two_le; omega
  refine ⟨j, hj, hjw.symm, ⟨fun hfr => hfr t ht htm (hjw ▸ htw), fun hfu => ?_⟩⟩
  have hqw : q ∣ t * d * l := hjw ▸ hfu q hq hqm
  rcases (Nat.Prime.dvd_mul hq).1 hqw with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · exact htq ((Nat.prime_dvd_prime_iff_eq hq ht).1 h2).symm
    · exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h2 hdm) hqm)
        hq.one_lt.ne'
  · rw [(Nat.prime_dvd_prime_iff_eq hq hl).1 h1] at hqm; exact hlm hqm

/-- **Nichols Lemma 5.4 (combinatorial core)**: at `H = x (k+2)` with `V = x (k+1)` `P(m)`-full and
`A = x k` `P(m)`-free, every `z = t * u < H` with `t` a prime of `m`, `u > 1`, `u` coprime to
`m * A * V`, is an earlier `P(m)`-proper term (given a second prime `q ≠ t` of `m`). -/
theorem sieve_family_historical (m t q : ℕ) (ht : t.Prime) (hq : q.Prime) (htq : t ≠ q)
    (htm : t ∣ m) (hqm : q ∣ m) (k : ℕ) (hV : Full m (x (k + 1))) (hA : Free m (x k))
    (u : ℕ) (hu : 1 < u) (hcop : Nat.Coprime u (m * x k * x (k + 1))) (hlt : t * u < x (k + 2)) :
    ∃ j ≤ k + 1, x j = t * u ∧ Proper m (x j) := by
  have hwpos : 0 < t * u := Nat.mul_pos ht.pos (by omega)
  have htw : t ∣ t * u := dvd_mul_right _ _
  have hum : Nat.Coprime u m := Nat.Coprime.coprime_dvd_right
    (Dvd.dvd.mul_right (dvd_mul_right m (x k)) _) hcop
  have huA : Nat.Coprime u (x k) := Nat.Coprime.coprime_dvd_right
    (Dvd.dvd.mul_right (dvd_mul_left (x k) m) _) hcop
  have huV : Nat.Coprime u (x (k + 1)) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop
  obtain ⟨s, hs, hsu⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  have hmem : t * u ∈ terms (k + 1) := by
    apply historical (k + 1) _ hwpos
    · have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hwpos) (Nat.dvd_gcd htw (hV t ht htm))
      have := ht.two_le; omega
    · rw [getD1_succ]
      exact Nat.Coprime.mul ((Nat.Prime.coprime_iff_not_dvd ht).mpr (hA t ht htm)) huA
    · refine ⟨s, hs, Dvd.dvd.mul_left hsu t, fun hsV => ?_⟩
      exact hs.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hsu huV) hsV)
    · exact hlt
  rcases (mem_terms _ _).1 hmem with h1 | ⟨j, hj, hjw⟩
  · have := Nat.mul_le_mul ht.two_le (show 2 ≤ u by omega); omega
  refine ⟨j, hj, hjw.symm, ⟨fun hfr => hfr t ht htm (hjw ▸ htw), fun hfu => ?_⟩⟩
  have hqw : q ∣ t * u := hjw ▸ hfu q hq hqm
  rcases (Nat.Prime.dvd_mul hq).1 hqw with h1 | h1
  · exact htq ((Nat.prime_dvd_prime_iff_eq hq ht).1 h1).symm
  · exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hum) hqm)

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- If full starts recur forever, `F_N → ∞`. -/
theorem fcount_unbounded (m : ℕ) (hinf : ∀ K, ∃ k ≥ K, Free m (x k) ∧ Full m (x (k + 1))) :
    ∀ c, ∃ K, ∀ N ≥ K, c ≤ Fcount m N := by
  intro c
  induction c with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ c ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨k, hk, -, hfu⟩ := hinf K
    refine ⟨k + 1, fun N hN => ?_⟩
    have h1 : Fcount m (k + 1) = Fcount m k + 1 := by
      show cnt _ (k + 1) = cnt _ k + 1
      rw [cnt, if_pos hfu]
    have h2 := cnt_mono (fun i => Full m (x i)) hN
    change Fcount m (k + 1) ≤ Fcount m N at h2
    have := hK k hk
    omega

/-- **Ratio hypothesis** = Nichols (8.6) with `δ_T = 1/a`: for an omitted `m` with two distinct
prime factors, if full starts recur forever, then for some `a ≥ 1` there are arbitrarily late
indices `N` with `a * P_N ≥ (a + 1) * F_N`, i.e. `P_N ≥ (1 + 1/a) F_N`. In Nichols' paper this is
the output of §§6–8 (weighted prime-exchange multigraph, PNT and Mertens). -/
def ProperRatio : Prop :=
  ∀ m : ℕ, 0 < m → TwoPrimes m → ¬ Appears m →
    (∀ K, ∃ k ≥ K, Free m (x k) ∧ Full m (x (k + 1))) →
    ∃ a, 0 < a ∧ ∀ K, ∃ N ≥ K, (a + 1) * Fcount m N ≤ a * Pcount m N

/-- (8.6) + (3.1) + `F_N → ∞` give the contradiction of Nichols' Theorem 8.5. -/
theorem fullStartFinite_of_properRatio (h : ProperRatio) : FullStartFinite := by
  intro m hm h2 hna
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  have hinf : ∀ K, ∃ k ≥ K, Free m (x k) ∧ Full m (x (k + 1)) := by
    intro K
    obtain ⟨k, hk, hf, hfull⟩ := hcon K
    exact ⟨k, hk, hf, hfull⟩
  obtain ⟨n0, hcut⟩ := cutoff_exists m hna
  obtain ⟨j, hj, hfj, -⟩ := hinf n0
  obtain ⟨a, ha, hratio⟩ := h m hm h2 hna hinf
  set C := Pcount m j + 1
  obtain ⟨K, hK⟩ := fcount_unbounded m hinf (a * C + 1)
  obtain ⟨N, hN, hNr⟩ := hratio K
  have hF := hK N hN
  have hP := proper_le_full_add m hm hna n0 hcut j hj hfj N
  -- (a+1) F ≤ a P ≤ a (F + C)  ⇒  F ≤ a C
  have : (a + 1) * Fcount m N ≤ a * (Fcount m N + C) :=
    le_trans hNr (Nat.mul_le_mul_left a hP)
  nlinarith

/-- **Conditional A337276 from Nichols' inequality (8.6) alone.** -/
theorem main_of_properRatio (h : ProperRatio) :
    ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ wolley k = 2 * n :=
  main_of_fullStartFinite (fullStartFinite_of_properRatio h)

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- Upward `p`-rescaling (Nichols Def. 4.2 / Lemma 4.3): for `0 < u ≤ U` there is `j ≥ 1` with
`U < p^j * u ≤ p * U`. -/
lemma rescale_up (p u U : ℕ) (hp : p.Prime) (hu : 0 < u) (huU : u ≤ U) :
    ∃ j, 1 ≤ j ∧ U < p ^ j * u ∧ p ^ j * u ≤ p * U := by
  classical
  have hex : ∃ j, U < p ^ j * u := ⟨U, lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt)
    (Nat.le_mul_of_pos_right _ hu)⟩
  let j := Nat.find hex
  have hj : U < p ^ j * u := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    have : U < p ^ 0 * u := h0 ▸ hj
    simp at this; omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hmin : ¬ U < p ^ i * u := Nat.find_min hex (by omega)
  refine ⟨j, by omega, hj, ?_⟩
  rw [hi, pow_succ, mul_comm (p ^ i) p, mul_assoc]
  exact Nat.mul_le_mul_left p (by omega)

/-- **Nichols Lemma 4.4, Steps 1–3**: let `U` bound every `p`-multiple among `x 0, …, x N`
(`p ≤ U`). If a prime `Q > U` debuts at index `k + 1` with `k + 3 ≤ N`, then the term two
steps after the debut satisfies `x (k+3) ≤ p * U`. -/
theorem large_debut_bounded (p U N k Q : ℕ) (hp : p.Prime) (hpU : p ≤ U)
    (hU : ∀ j ≤ N, p ∣ x j → x j ≤ U) (hkN : k + 3 ≤ N) (hQ : Q.Prime) (hQU : U < Q)
    (hQd : Q ∣ x (k + 1)) (hQu : ¬ Seen k Q) : x (k + 3) ≤ p * U := by
  obtain ⟨b, hb, hbk, -, hbQ⟩ := debut_shape k Q hQ hQd hQu
  have hQk : ¬ Q ∣ x k := fun h => hQu ⟨_, x_mem k k le_rfl, h⟩
  have hpQ : p ≠ Q := by omega
  -- Step 1
  have hpb : p ≠ b := by
    rintro rfl
    have := hU (k + 1) (by omega) (hbQ ▸ dvd_mul_right _ _)
    rw [hbQ] at this
    have := Nat.mul_le_mul_right Q hp.two_le
    omega
  have hp1 : ¬ p ∣ x (k + 1) := by
    rw [hbQ]; intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · exact hpb ((Nat.prime_dvd_prime_iff_eq hp hb).1 h1)
    · exact hpQ ((Nat.prime_dvd_prime_iff_eq hp hQ).1 h1)
  obtain ⟨hWpos, -, hWg0, hWg1, r0, hr0, hr0W, hr0n⟩ := x_succ_adm (k + 1)
  rw [getD1_succ] at hWg1
  change 1 < Nat.gcd (x (k + 2)) (x (k + 1)) at hWg0
  change ¬ r0 ∣ x (k + 1) at hr0n
  change 0 < x (k + 2) at hWpos
  have hbW : ¬ b ∣ x (k + 2) := by
    intro h
    have := Nat.dvd_gcd h hbk
    rw [hWg1] at this
    exact hb.one_lt.ne' (Nat.dvd_one.mp this)
  have hQW : Q ∣ x (k + 2) := by
    obtain ⟨c, hc, hcd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hWg0)
    have hcW : c ∣ x (k + 2) := hcd.trans (Nat.gcd_dvd_left _ _)
    have hc1 : c ∣ x (k + 1) := hcd.trans (Nat.gcd_dvd_right _ _)
    rw [hbQ] at hc1
    rcases (Nat.Prime.dvd_mul hc).1 hc1 with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hc hb).1 h] at hcW; exact absurd hcW hbW
    · rwa [(Nat.prime_dvd_prime_iff_eq hc hQ).1 h] at hcW
  have hp2 : ¬ p ∣ x (k + 2) := by
    intro h
    have := hU (k + 2) (by omega) h
    have := Nat.le_of_dvd hWpos hQW
    omega
  obtain ⟨v, hv⟩ := hQW
  have hvpos : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hv; omega
    · exact h
  have hr0Q : r0 ≠ Q := by rintro rfl; exact hr0n (hbQ ▸ dvd_mul_left _ _)
  have hr0v : r0 ∣ v := by
    rw [hv] at hr0W
    rcases (Nat.Prime.dvd_mul hr0).1 hr0W with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr0 hQ).1 h) hr0Q
    · exact h
  have hv1 : v ≠ 1 := by rintro rfl; exact hr0.one_lt.ne' (Nat.dvd_one.mp hr0v)
  -- Step 2: v ≤ U
  have hvU : v ≤ U := by
    by_cases hpA : p ∣ x k
    · have hA := hU k (by omega) hpA
      have hApos := x_pos k
      have hA2 : x k ≠ 2 := by
        intro h2
        rw [h2] at hbk hpA
        have := (Nat.prime_dvd_prime_iff_eq hb Nat.prime_two).1 hbk
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hpA
        exact hpb (by omega)
      have hA1 : x k ≠ 1 := by rintro h1; rw [h1] at hpA; exact hp.one_lt.ne' (Nat.dvd_one.mp hpA)
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show x k - 1 ≠ 1 by omega)
      have hrle : r ≤ x k - 1 := Nat.le_of_dvd (by omega) hrd
      have hrA : ¬ r ∣ x k := by
        intro h
        have : r ∣ x k - (x k - 1) := Nat.dvd_sub h hrd
        rw [show x k - (x k - 1) = 1 by omega] at this
        exact hr.one_lt.ne' (Nat.dvd_one.mp this)
      have hrb : r ≠ b := by rintro rfl; exact hrA hbk
      have hrQ : r ≠ Q := by omega
      have hadm : Adm (terms (k + 1)) (Q * r) := by
        refine ⟨Nat.mul_pos hQ.pos hr.pos, ?_, ?_, ?_, r, hr, dvd_mul_left _ _, ?_⟩
        · intro hm
          rcases (mem_terms _ _).1 hm with h1 | ⟨j, hj, hjx⟩
          · have := Nat.mul_le_mul hQ.two_le hr.two_le; omega
          · rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
            · exact hQu ⟨x j, x_mem j k (by omega), hjx ▸ dvd_mul_right _ _⟩
            · have : j = k + 1 := by omega
              subst this
              rw [hbQ, mul_comm b Q] at hjx
              exact hrb (Nat.eq_of_mul_eq_mul_left hQ.pos hjx)
        · change 1 < Nat.gcd (Q * r) (x (k + 1))
          have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (x_pos _))
            (Nat.dvd_gcd (dvd_mul_right Q r) (hbQ ▸ dvd_mul_left Q b))
          have := hQ.two_le; omega
        · rw [getD1_succ]
          exact Nat.Coprime.mul ((Nat.Prime.coprime_iff_not_dvd hQ).mpr hQk)
            ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrA)
        · change ¬ r ∣ x (k + 1)
          rw [hbQ]; intro h
          rcases (Nat.Prime.dvd_mul hr).1 h with h1 | h1
          · exact hrb ((Nat.prime_dvd_prime_iff_eq hr hb).1 h1)
          · exact hrQ ((Nat.prime_dvd_prime_iff_eq hr hQ).1 h1)
      have hle := x_succ_le (k + 1) _ hadm
      change x (k + 2) ≤ Q * r at hle
      rw [hv] at hle
      have := Nat.le_of_mul_le_mul_left hle hQ.pos
      omega
    · have hadm : Adm (terms (k + 1)) (p * Q) := by
        refine ⟨Nat.mul_pos hp.pos hQ.pos, ?_, ?_, ?_, p, hp, dvd_mul_right _ _, hp1⟩
        · intro hm
          rcases (mem_terms _ _).1 hm with h1 | ⟨j, hj, hjx⟩
          · have := Nat.mul_le_mul hp.two_le hQ.two_le; omega
          · rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
            · exact hQu ⟨x j, x_mem j k (by omega), hjx ▸ dvd_mul_left _ _⟩
            · have : j = k + 1 := by omega
              subst this
              exact hp1 (hjx ▸ dvd_mul_right _ _)
        · change 1 < Nat.gcd (p * Q) (x (k + 1))
          have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (x_pos _))
            (Nat.dvd_gcd (dvd_mul_left Q p) hQd)
          have := hQ.two_le; omega
        · rw [getD1_succ]
          exact Nat.Coprime.mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpA)
            ((Nat.Prime.coprime_iff_not_dvd hQ).mpr hQk)
      have hle := x_succ_le (k + 1) _ hadm
      change x (k + 2) ≤ p * Q at hle
      rw [hv, mul_comm p Q] at hle
      have := Nat.le_of_mul_le_mul_left hle hQ.pos
      omega
  -- Step 3
  obtain ⟨u, hu, huv⟩ := Nat.exists_prime_and_dvd hv1
  have huU : u ≤ U := le_trans (Nat.le_of_dvd hvpos huv) hvU
  have huW : u ∣ x (k + 2) := hv ▸ Dvd.dvd.mul_left huv Q
  have hub : u ≠ b := by rintro rfl; exact hbW huW
  have huQ : u ≠ Q := by omega
  obtain ⟨j, hj1, hjU, hjpU⟩ := rescale_up p u U hp hu.pos huU
  have hmpos : 0 < p ^ j * u := Nat.mul_pos (pow_pos hp.pos _) hu.pos
  have hpm : p ∣ p ^ j * u := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hadm : Adm (terms (k + 2)) (p ^ j * u) := by
    refine ⟨hmpos, ?_, ?_, ?_, p, hp, hpm, hp2⟩
    · intro hm
      rcases (mem_terms _ _).1 hm with h1 | ⟨i, hi, hix⟩
      · have := Nat.le_of_dvd hmpos hpm; have := hp.two_le; omega
      · have := hU i (by omega) (hix ▸ hpm); omega
    · change 1 < Nat.gcd (p ^ j * u) (x (k + 2))
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (x_pos _))
        (Nat.dvd_gcd (dvd_mul_left u (p ^ j)) huW)
      have := hu.two_le; omega
    · rw [getD1_succ, hbQ]
      apply Nat.Coprime.mul
      · apply Nat.Coprime.pow_left
        rw [← hbQ]; exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hp1
      · exact Nat.Coprime.mul_right ((Nat.coprime_primes hu hb).mpr hub)
          ((Nat.coprime_primes hu hQ).mpr huQ)
  have := x_succ_le (k + 2) _ hadm
  change x (k + 3) ≤ p ^ j * u at this
  omega

open Classical in
/-- **Nichols Lemma 4.4, Step 4**: the number of debut indices `k` (`k + 3 ≤ N`) whose debut prime
exceeds `U` is at most `p * U` (the map `k ↦ x (k+3)` is injective into `[1, p U]`). -/
theorem large_debuts_card (p U N : ℕ) (hp : p.Prime) (hpU : p ≤ U)
    (hU : ∀ j ≤ N, p ∣ x j → x j ≤ U) :
    ((Finset.range N).filter (fun k => k + 3 ≤ N ∧
      ∃ Q, Q.Prime ∧ U < Q ∧ Q ∣ x (k + 1) ∧ ¬ Seen k Q)).card ≤ p * U := by
  calc _ ≤ (Finset.Icc 1 (p * U)).card := by
        apply Finset.card_le_card_of_injOn (fun k => x (k + 3))
        · intro k hk
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk
          obtain ⟨-, hkN, Q, hQ, hQU, hQd, hQu⟩ := hk
          simp only [Finset.coe_Icc, Set.mem_Icc]
          exact ⟨x_pos _, large_debut_bounded p U N k Q hp hpU hU hkN hQ hQU hQd hQu⟩
        · intro a _ b _ hab
          have := x_injective hab
          simpa using this
    _ = p * U := by simp

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- Every seen prime other than 2 has a debut index `k + 1 ≤ N`. -/
lemma debut_index (N R : ℕ) (_hR : R.Prime) (hs : Seen N R) (h0 : ¬ Seen 0 R) :
    ∃ k < N, R ∣ x (k + 1) ∧ ¬ Seen k R := by
  classical
  have hex : ∃ k, Seen k R := ⟨N, hs⟩
  have hk' : Seen (Nat.find hex) R := Nat.find_spec hex
  have hle : Nat.find hex ≤ N := Nat.find_min' hex hs
  have hne : Nat.find hex ≠ 0 := by intro h; rw [h] at hk'; exact h0 hk'
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hku : ¬ Seen k R := Nat.find_min hex (by omega)
  refine ⟨k, by omega, ?_, hku⟩
  rw [hk] at hk'
  obtain ⟨y, hy, hd⟩ := hk'
  rw [terms_succ] at hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hd
  · exact absurd ⟨y, hy, hd⟩ hku

/-- At most one prime debuts at each step (Lemma 2.3). -/
lemma debut_unique (k R S : ℕ) (hR : R.Prime) (hS : S.Prime) (hRd : R ∣ x (k + 1))
    (hRu : ¬ Seen k R) (hSd : S ∣ x (k + 1)) (hSu : ¬ Seen k S) : R = S := by
  obtain ⟨b, hb, hbk, -, hbR⟩ := debut_shape k R hR hRd hRu
  rw [hbR] at hSd
  rcases (Nat.Prime.dvd_mul hS).1 hSd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hS hb).1 h] at hSu
    exact absurd ⟨_, x_mem k k le_rfl, hbk⟩ hSu
  · exact ((Nat.prime_dvd_prime_iff_eq hS hR).1 h).symm

lemma seen_zero (R : ℕ) (hR : R.Prime) (h : Seen 0 R) : R = 2 := by
  obtain ⟨y, hy, hd⟩ := h
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact (Nat.prime_dvd_prime_iff_eq hR Nat.prime_two).1 hd
  · exact absurd (Nat.dvd_one.mp hd) hR.one_lt.ne'

open Classical in
/-- **Nichols Lemma 4.4, inequality (4.2)** (prime-count form). If `U ≥ p` bounds every
`p`-multiple among `x 0, …, x N` and every prime below `Q` divides one of `x 0, …, x N`
(e.g. `Q = Q_N`, the least unseen prime), then
`#{primes < Q} ≤ #{primes ≤ U} + p * U + 2`, i.e. `π(Q_N) ≤ π(U) + p U + 3`. -/
theorem prime_frontier_count (p U N Q : ℕ) (hp : p.Prime) (hpU : p ≤ U)
    (hU : ∀ j ≤ N, p ∣ x j → x j ≤ U) (hall : ∀ R, R.Prime → R < Q → Seen N R) :
    ((Finset.range Q).filter Nat.Prime).card ≤
      ((Finset.range (U + 1)).filter Nat.Prime).card + p * U + 2 := by
  set S := (Finset.range Q).filter Nat.Prime
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun R => R ≤ U)
  have h1 : (S.filter (fun R => R ≤ U)).card ≤ ((Finset.range (U + 1)).filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro R hR
    simp only [S, Finset.mem_filter, Finset.mem_range] at hR ⊢
    exact ⟨by omega, hR.1.2⟩
  set D := (Finset.range N).filter (fun k => ∃ R, R.Prime ∧ U < R ∧ R ∣ x (k + 1) ∧ ¬ Seen k R)
  set D3 := (Finset.range N).filter (fun k => k + 3 ≤ N ∧
      ∃ R, R.Prime ∧ U < R ∧ R ∣ x (k + 1) ∧ ¬ Seen k R)
  have h2 : (S.filter (fun R => ¬ R ≤ U)).card ≤ D.card := by
    let f : ℕ → ℕ := fun R =>
      if h : ∃ k < N, R ∣ x (k + 1) ∧ ¬ Seen k R then Classical.choose h else 0
    have hf : ∀ R, R.Prime → U < R → R < Q →
        f R < N ∧ R ∣ x (f R + 1) ∧ ¬ Seen (f R) R := by
      intro R hR hRU hRQ
      have h0 : ¬ Seen 0 R := by
        intro h; have := seen_zero R hR h; have := hp.two_le; omega
      have hex := debut_index N R hR (hall R hR hRQ) h0
      simp only [f, dif_pos hex]
      exact Classical.choose_spec hex
    apply Finset.card_le_card_of_injOn f
    · intro R hR
      simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq] at hR
      obtain ⟨⟨hRQ, hR⟩, hRU⟩ := hR
      obtain ⟨a, b, c⟩ := hf R hR (by omega) hRQ
      simp only [D, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨a, R, hR, by omega, b, c⟩
    · intro R hR R' hR' he
      simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq] at hR hR'
      obtain ⟨-, b, c⟩ := hf R hR.1.2 (by omega) hR.1.1
      obtain ⟨-, b', c'⟩ := hf R' hR'.1.2 (by omega) hR'.1.1
      rw [he] at b c
      exact debut_unique _ R R' hR.1.2 hR'.1.2 b c b' c'
  have h3 : D.card ≤ D3.card + 2 := by
    have hsub : D ⊆ D3 ∪ Finset.Ico (N - 2) N := by
      intro k hk
      simp only [D, D3, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hk ⊢
      by_cases h : k + 3 ≤ N
      · exact Or.inl ⟨hk.1, h, hk.2⟩
      · exact Or.inr ⟨by omega, hk.1⟩
    calc D.card ≤ (D3 ∪ Finset.Ico (N - 2) N).card := Finset.card_le_card hsub
      _ ≤ D3.card + (Finset.Ico (N - 2) N).card := Finset.card_union_le _ _
      _ ≤ D3.card + 2 := by simp only [Nat.card_Ico]; omega
  have h4 : D3.card ≤ p * U := large_debuts_card p U N hp hpU hU
  omega

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

lemma primeCounting_eq_card (n : ℕ) :
    Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- **Nichols Lemma 4.4, (4.2) with π**: `π(Q) ≤ π(U) + p U + 3` when `Q` is unseen-or-not but
every smaller prime is seen by `N`. -/
theorem primeCounting_frontier (p U N Q : ℕ) (hp : p.Prime) (hpU : p ≤ U)
    (hU : ∀ j ≤ N, p ∣ x j → x j ≤ U) (hall : ∀ R, R.Prime → R < Q → Seen N R) :
    Nat.primeCounting Q ≤ Nat.primeCounting U + p * U + 3 := by
  have h := prime_frontier_count p U N Q hp hpU hU hall
  rw [primeCounting_eq_card, primeCounting_eq_card]
  have hsub : (Finset.range (Q + 1)).filter Nat.Prime ⊆
      insert Q ((Finset.range Q).filter Nat.Prime) := by
    intro R hR
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hR ⊢
    by_cases hRQ : R = Q
    · exact Or.inl hRQ
    · exact Or.inr ⟨by omega, hR.2⟩
  have := Finset.card_le_card hsub
  have := Finset.card_insert_le Q ((Finset.range Q).filter Nat.Prime)
  omega

/-- **Nichols Lemma 4.4, (4.3) in explicit Chebyshev form** (Mathlib's `Chebyshev.psi_ge` and
`psi_le_primeCounting_mul_log`): with `U ≥ p` bounding the `p`-multiples among `x 0..x N` and
every prime below `Q` seen by `N`,
`Q log 2 − log (Q + 1) ≤ ((p + 1) U + 4) · log Q`, so `Q ≪_p U log U`. -/
theorem frontier_chebyshev (p U N Q : ℕ) (hp : p.Prime) (hpU : p ≤ U)
    (hU : ∀ j ≤ N, p ∣ x j → x j ≤ U) (hall : ∀ R, R.Prime → R < Q → Seen N R) :
    (Q : ℝ) * Real.log 2 - Real.log (Q + 1) ≤ (((p + 1) * U + 4 : ℕ) : ℝ) * Real.log Q := by
  have h1 := primeCounting_frontier p U N Q hp hpU hU hall
  have h2 : Nat.primeCounting U ≤ U + 1 := by
    rw [primeCounting_eq_card]
    calc _ ≤ (Finset.range (U + 1)).card := Finset.card_filter_le _ _
      _ = U + 1 := Finset.card_range _
  have h3 : Nat.primeCounting Q ≤ (p + 1) * U + 4 := by nlinarith
  have hlog : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
  calc (Q : ℝ) * Real.log 2 - Real.log (Q + 1) ≤ Chebyshev.psi Q := Chebyshev.psi_ge Q
    _ ≤ (Nat.primeCounting Q : ℝ) * Real.log Q := Chebyshev.psi_le_primeCounting_mul_log Q
    _ ≤ (((p + 1) * U + 4 : ℕ) : ℝ) * Real.log Q :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hlog

/-- **Nichols Lemma 4.4, (4.4) input**: if `Q` is prime and unseen by `N`, every term of the
prefix is below `Q²` (Lemma 2.4, already in `bound_of_unseen`). Combined with
`frontier_chebyshev` this gives `M_N ≪_p U² log² U`. -/
theorem prefix_bound_of_frontier (N Q : ℕ) (hQ : Q.Prime) (hQu : ¬ Seen N Q) :
    ∀ y ∈ terms N, y < Q * Q := bound_of_unseen N Q hQ hQu

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- `Σ_T = ∏_{t∈T} 1/(t-1)` (Nichols (8.1)). -/
noncomputable def SigmaT (T : Finset ℕ) : ℝ := ∏ t ∈ T, (1 / ((t : ℝ) - 1))

/-- `α_T = (3/16)(1/p + 1/q)` and `β_T = Σ_T log(4/3)` (Nichols (8.2)). -/
noncomputable def alphaT (p q : ℕ) : ℝ := 3 / 16 * (1 / (p : ℝ) + 1 / (q : ℝ))
noncomputable def betaT (T : Finset ℕ) : ℝ := SigmaT T * Real.log (4 / 3)

lemma log_four_thirds_lt : Real.log (4 / 3) < 5 / 16 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 16 by norm_num)
  norm_num at this ⊢
  linarith

/-- **Nichols Lemma 8.4**: for a finite set `T` of primes containing `p < q`, `α_T > β_T`
(only `p, q ∈ T` and `p < q` are used; every other factor of `Σ_T` is at most 1). -/
theorem alpha_gt_beta (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime) (p q : ℕ) (hp : p ∈ T) (hq : q ∈ T)
    (hpq : p < q) : betaT T < alphaT p q := by
  classical
  have hp2 : 2 ≤ p := (hT p hp).two_le
  have hq3 : 3 ≤ q := by have := (hT q hq).two_le; omega
  have hsub : ({p, q} : Finset ℕ) ⊆ T := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hfac : ∀ t ∈ T, 0 < 1 / ((t : ℝ) - 1) ∧ 1 / ((t : ℝ) - 1) ≤ 1 := by
    intro t ht
    have : (2 : ℝ) ≤ t := by exact_mod_cast (hT t ht).two_le
    constructor
    · apply div_pos one_pos; linarith
    · rw [div_le_one (by linarith)]; linarith
  have hrest : ∏ t ∈ T \ {p, q}, (1 / ((t : ℝ) - 1)) ≤ 1 :=
    Finset.prod_le_one (fun t ht => (hfac t (Finset.mem_sdiff.1 ht).1).1.le)
      (fun t ht => (hfac t (Finset.mem_sdiff.1 ht).1).2)
  have hpos : 0 < ∏ t ∈ T, (1 / ((t : ℝ) - 1)) := Finset.prod_pos (fun t ht => (hfac t ht).1)
  have hpqprod : ∏ t ∈ ({p, q} : Finset ℕ), (1 / ((t : ℝ) - 1)) =
      1 / ((p : ℝ) - 1) * (1 / ((q : ℝ) - 1)) := by
    rw [Finset.prod_pair (by omega)]
  have hSigma : SigmaT T ≤ 1 / ((p : ℝ) - 1) * (1 / ((q : ℝ) - 1)) := by
    unfold SigmaT
    rw [← Finset.prod_sdiff hsub, hpqprod]
    have h0 : 0 ≤ 1 / ((p : ℝ) - 1) * (1 / ((q : ℝ) - 1)) := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith))
    calc _ ≤ 1 * (1 / ((p : ℝ) - 1) * (1 / ((q : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_right hrest h0
      _ = _ := one_mul _
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hQ : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hPQ : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have hlog := log_four_thirds_lt
  have hlog0 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hSpos : 0 < SigmaT T := hpos
  unfold betaT alphaT
  -- β < Σ · 5/16 ≤ 5 / (16 (p-1)(q-1)) ≤ (3/16)(1/p + 1/q)
  have step1 : SigmaT T * Real.log (4 / 3) < SigmaT T * (5 / 16) :=
    mul_lt_mul_of_pos_left hlog hSpos
  have step2 : SigmaT T * (5 / 16) ≤ 1 / ((p : ℝ) - 1) * (1 / ((q : ℝ) - 1)) * (5 / 16) :=
    mul_le_mul_of_nonneg_right hSigma (by norm_num)
  have step3 : 1 / ((p : ℝ) - 1) * (1 / ((q : ℝ) - 1)) * (5 / 16) ≤
      3 / 16 * (1 / (p : ℝ) + 1 / (q : ℝ)) := by
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hq1 : 0 < (q : ℝ) - 1 := by linarith
    have hp0 : 0 < (p : ℝ) := by linarith
    have hq0 : 0 < (q : ℝ) := by linarith
    rw [div_mul_div_comm, one_mul, div_add_div _ _ hp0.ne' hq0.ne', one_mul, mul_one,
      div_mul_eq_mul_div, one_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hp1 hq1, mul_le_mul hP hQ (by norm_num) (by linarith)]
  linarith

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- Same prime support. -/
def SameSupport (a b : ℕ) : Prop := ∀ q, q.Prime → (q ∣ a ↔ q ∣ b)

lemma one_lt_gcd_iff {m y : ℕ} (hy : 0 < y) :
    1 < Nat.gcd m y ↔ ∃ q, q.Prime ∧ q ∣ m ∧ q ∣ y := by
  constructor
  · intro h
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
    exact ⟨q, hq, hqd.trans (Nat.gcd_dvd_left _ _), hqd.trans (Nat.gcd_dvd_right _ _)⟩
  · rintro ⟨q, hq, hqm, hqy⟩
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hy) (Nat.dvd_gcd hqm hqy)
    have := hq.two_le; omega

lemma coprime_iff_primes {m y : ℕ} : Nat.Coprime m y ↔ ∀ q, q.Prime → q ∣ m → ¬ q ∣ y := by
  constructor
  · intro h q hq hqm hqy
    have := Nat.dvd_gcd hqm hqy
    rw [h] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  · intro h; exact Nat.coprime_of_dvd fun q hq hqm hqy => h q hq hqm hqy

/-- Local admissibility depends only on prime support. -/
lemma adm_of_sameSupport (k a b : ℕ) (hab : SameSupport a b) (_ha : 0 < a) (hb : b ∉ terms k)
    (hadm : Adm (terms k) a) : Adm (terms k) b ∨ b = 0 := by
  rcases Nat.eq_zero_or_pos b with h0 | hbpos
  · exact Or.inr h0
  left
  obtain ⟨-, -, hg0, hg1, r, hr, hra, hrn⟩ := hadm
  have hy0 : 0 < (terms k).getD 0 0 := pos_of_mem (getD0_mem k)
  refine ⟨hbpos, hb, ?_, ?_, r, hr, (hab r hr).1 hra, hrn⟩
  · obtain ⟨q, hq, hqa, hqy⟩ := (one_lt_gcd_iff hy0).1 hg0
    exact (one_lt_gcd_iff hy0).2 ⟨q, hq, (hab q hq).1 hqa, hqy⟩
  · have h1 : Nat.Coprime a ((terms k).getD 1 0) := hg1
    show Nat.Coprime b ((terms k).getD 1 0)
    rw [coprime_iff_primes] at h1 ⊢
    intro q hq hqb
    exact h1 q hq ((hab q hq).2 hqb)

/-- **Nichols Lemma 2.7(1) (exact-support FIFO)**: if `m₁ < m₂` have the same prime support and
`m₂` is selected at index `k + 1`, then `m₁` was selected earlier. -/
theorem fifo (k m1 m2 : ℕ) (h12 : m1 < m2) (hsup : SameSupport m1 m2) (hm1 : 0 < m1)
    (hsel : x (k + 1) = m2) : ∃ j ≤ k, x j = m1 := by
  have hadm2 : Adm (terms k) m2 := hsel ▸ x_succ_adm k
  by_cases hmem : m1 ∈ terms k
  · rcases (mem_terms k m1).1 hmem with h1 | ⟨j, hj, hjx⟩
    · -- m1 = 1 has empty support, but m2 has a prime factor
      obtain ⟨-, -, -, -, r, hr, hrd, -⟩ := hadm2
      have := (hsup r hr).2 hrd
      rw [h1] at this
      exact absurd (Nat.dvd_one.mp this) hr.one_lt.ne'
    · exact ⟨j, hj, hjx.symm⟩
  · have hsup' : SameSupport m2 m1 := fun q hq => (hsup q hq).symm
    rcases adm_of_sameSupport k m2 m1 hsup' (by omega) hmem hadm2 with hadm1 | h0
    · have := x_succ_le k m1 hadm1; omega
    · omega

/-- **Nichols Lemma 2.7(2)**: if terms with the exact support of `m` are selected infinitely
often, then `m` itself occurs. -/
theorem appears_of_frequent_support (m : ℕ) (hm : 0 < m)
    (hinf : ∀ K, ∃ k ≥ K, SameSupport m (x (k + 1))) : Appears m := by
  by_contra hna
  apply not_frequently_bounded (m + 1)
  intro K
  obtain ⟨k, hk, hs⟩ := hinf K
  refine ⟨k + 1, by omega, ?_⟩
  by_contra hle
  rcases Nat.lt_or_ge m (x (k + 1)) with hlt | hge
  · obtain ⟨j, -, hj⟩ := fifo k m (x (k + 1)) hlt hs hm rfl
    exact hna ⟨j, hj ▸ x_mem j j le_rfl⟩
  · have : x (k + 1) = m := by omega
    exact hna ⟨k + 1, this ▸ x_mem (k + 1) (k + 1) le_rfl⟩

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- **Nichols Corollary 5.3, elementary part**: after a cutoff and a free term at `j ≥ n0`, if
every `P(m)`-proper term among `x 0..x N` is at most `H` and `B0` bounds `x 0..x (j+1)`, then
every `p`-multiple among `x 0..x N` is at most `max B0 (p * H)` (so `U_{p,N} ≤ p H_N + O(1)`). -/
theorem pmultiple_bound (m p q : ℕ) (hm : 0 < m) (hna : ¬ Appears m) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) (n0 : ℕ)
    (hcut : ∀ k ≥ n0, ¬ Adm (terms k) m) (j : ℕ) (hj : n0 ≤ j) (hfj : Free m (x j))
    (N H B0 : ℕ) (hH : ∀ i ≤ N, Proper m (x i) → x i ≤ H) (hB0 : ∀ i ≤ j + 1, x i ≤ B0) :
    ∀ i ≤ N, p ∣ x i → x i ≤ max B0 (p * H) := by
  intro i hi hpi
  by_cases hij : i ≤ j + 1
  · exact le_trans (hB0 i hij) (le_max_left _ _)
  by_cases hfu : Full m (x i)
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    obtain ⟨i', hi', hpr, hlt⟩ :=
      full_envelope m p q hm hna hp hq hpq hpm hqm n0 hcut j hj hfj k (by omega) hfu
    have := hH i' (by omega) hpr
    have : p * x i' ≤ p * H := Nat.mul_le_mul_left p this
    exact le_trans (by omega) (le_max_right _ _)
  · have hpr : Proper m (x i) := ⟨fun hfr => hfr p hp hpm hpi, hfu⟩
    have := hH i hi hpr
    have : H ≤ p * H := Nat.le_mul_of_pos_left H hp.pos
    exact le_trans (by omega) (le_max_right _ _)

/-- **Nichols (5.2) in explicit form**: in the same setting, if every prime below `Q` divides
some term among `x 0..x N`, then with `U = max B0 (p H) + p`,
`Q log 2 − log (Q + 1) ≤ ((p + 1) U + 4) log Q` (so `Q_N ≪_T H_N log H_N`). -/
theorem frontier_of_proper_bound (m p q : ℕ) (hm : 0 < m) (hna : ¬ Appears m) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) (n0 : ℕ)
    (hcut : ∀ k ≥ n0, ¬ Adm (terms k) m) (j : ℕ) (hj : n0 ≤ j) (hfj : Free m (x j))
    (N H B0 Q : ℕ) (hH : ∀ i ≤ N, Proper m (x i) → x i ≤ H) (hB0 : ∀ i ≤ j + 1, x i ≤ B0)
    (hall : ∀ R, R.Prime → R < Q → Seen N R) :
    (Q : ℝ) * Real.log 2 - Real.log (Q + 1) ≤
      (((p + 1) * (max B0 (p * H) + p) + 4 : ℕ) : ℝ) * Real.log Q := by
  apply frontier_chebyshev p (max B0 (p * H) + p) N Q hp (by omega)
  · intro i hi hpi
    have := pmultiple_bound m p q hm hna hp hq hpq hpm hqm n0 hcut j hj hfj N H B0 hH hB0 i hi hpi
    omega
  · exact hall

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-! ## Faithfulness: the formal sequence is the lexicographically earliest infinite sequence -/

/-- An infinite Enots Wolley-type sequence (0-indexed): starts `1, 2`, distinct positive terms,
each term shares a prime with its predecessor and is coprime to the term two before. -/
def ValidSeq (b : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧ b 1 = 2 ∧ Function.Injective b ∧ (∀ n, 0 < b n) ∧
    ∀ n, 1 < Nat.gcd (b (n + 2)) (b (n + 1)) ∧ Nat.gcd (b (n + 2)) (b n) = 1

/-- **Nichols Lemma 2.1, "only if"**: in any infinite valid sequence every later term has a prime
not dividing its predecessor (novelty is forced by infinite continuation). -/
theorem novelty_forced (b : ℕ → ℕ) (hb : ValidSeq b) (n : ℕ) :
    ∃ r, r.Prime ∧ r ∣ b (n + 2) ∧ ¬ r ∣ b (n + 1) := by
  obtain ⟨-, -, -, -, h⟩ := hb
  obtain ⟨hg0, -⟩ := h (n + 1)
  obtain ⟨-, hg1⟩ := h n
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg0)
  refine ⟨r, hr, hrd.trans (Nat.gcd_dvd_right _ _), fun h1 => ?_⟩
  have h2 : r ∣ Nat.gcd (b (n + 1 + 2)) (b (n + 1)) := Nat.dvd_gcd (hrd.trans (Nat.gcd_dvd_left _ _)) h1
  have := (h (n + 1)).2
  rw [this] at h2
  exact hr.one_lt.ne' (Nat.dvd_one.mp h2)

/-- The formal sequence, 0-indexed: `seqA 0 = 1`, `seqA (n+1) = x n` (so `seqA i = A336957(i+1)`). -/
noncomputable def seqA : ℕ → ℕ
  | 0 => 1
  | n + 1 => x n

lemma x_ne_one (j : ℕ) : x j ≠ 1 := by
  rcases j with _ | k
  · rw [x_zero]; omega
  · intro h
    have := (x_succ_adm k).2.1
    rw [h] at this
    exact this ((mem_terms k 1).2 (Or.inl rfl))

lemma getD1_terms (n : ℕ) : (terms n).getD 1 0 = seqA n := by
  rcases n with _ | k
  · rfl
  · exact getD1_succ k

lemma mem_terms_seqA (n y : ℕ) : y ∈ terms n ↔ ∃ i ≤ n + 1, y = seqA i := by
  rw [mem_terms]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨j + 1, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases i with _ | j
    · exact Or.inl rfl
    · exact Or.inr ⟨j, by omega, rfl⟩

theorem seqA_valid : ValidSeq seqA := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro i j h
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exact absurd h.symm (x_ne_one j)
    · exact absurd h (x_ne_one i)
    · exact congrArg (· + 1) (x_injective h)
  · intro n; rcases n with _ | n
    · exact Nat.one_pos
    · exact x_pos n
  · intro n
    obtain ⟨-, -, hg0, hg1, -⟩ := x_succ_adm n
    rw [getD1_terms] at hg1
    exact ⟨hg0, hg1⟩

/-- **Faithfulness of the corrected statement**: the formal sequence is valid, and among all valid
infinite sequences agreeing with it on the first `n + 2` terms, its next term is the least. Hence
it is the lexicographically earliest infinite sequence of A336957's definition. -/
theorem seqA_lex_least (b : ℕ → ℕ) (hb : ValidSeq b) (n : ℕ)
    (hagree : ∀ i ≤ n + 1, b i = seqA i) : seqA (n + 2) ≤ b (n + 2) := by
  show x (n + 1) ≤ b (n + 2)
  apply x_succ_le
  obtain ⟨r, hr, hrd, hrn⟩ := novelty_forced b hb n
  obtain ⟨-, -, hinj, hpos, hcond⟩ := hb
  obtain ⟨hg0, hg1⟩ := hcond n
  have h1 : b (n + 1) = x n := hagree (n + 1) le_rfl
  have h0 : b n = seqA n := hagree n (by omega)
  refine ⟨hpos _, ?_, ?_, ?_, r, hr, hrd, ?_⟩
  · intro hm
    obtain ⟨i, hi, he⟩ := (mem_terms_seqA n _).1 hm
    rw [← hagree i hi] at he
    have := hinj he
    omega
  · change 1 < Nat.gcd (b (n + 2)) (x n); rwa [← h1]
  · rw [getD1_terms, ← h0]; exact hg1
  · change ¬ r ∣ x n; rwa [← h1]

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- `wolley` (OEIS offset 1) agrees with `seqA` (offset 0). -/
theorem wolley_eq_seqA (k : ℕ) (hk : 1 ≤ k) : wolley k = seqA (k - 1) := by
  rcases k with _ | _ | j
  · omega
  · show (terms 1).reverse.getD 0 0 = 1
    simp [terms]
  · show (terms (j + 2)).reverse.getD (j + 2 - 1) 0 = x j
    rw [show j + 2 - 1 = j + 1 by omega]
    exact rev_getD (j + 2) j (by omega)

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

lemma telescope (Y : ℕ) (hY : 1 ≤ Y) (n : ℕ) :
    ∑ r ∈ Finset.Ioc Y (Y + n), (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) = 1 / (Y : ℝ) - 1 / ((Y + n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Y + (n + 1) = (Y + n) + 1 by omega, Finset.sum_Ioc_succ_top (by omega), ih]
    rw [show (((Y + n + 1 : ℕ)) : ℝ) = ((Y + n : ℕ) : ℝ) + 1 by push_cast; ring]
    have ha : (0 : ℝ) < ((Y + n : ℕ) : ℝ) := by
      have : 1 ≤ Y + n := by omega
      exact_mod_cast (show 0 < Y + n by omega)
    generalize ((Y + n : ℕ) : ℝ) = a at *
    rw [show a + 1 - 1 = a by ring]
    field_simp
    ring

open Classical in
/-- **Nichols Lemma 6.3 (explicit form)**: the number of `n ∈ [1, X]` divisible by `r²` for some
prime `r > Y` is at most `X / Y`. (With `Y = (log X)^3` this is `o(X / (log log X)^2)`.) -/
theorem repeated_large_primes (X Y : ℕ) (hY : 1 ≤ Y) :
    ((((Finset.Icc 1 X).filter (fun n => ∃ r : ℕ, r.Prime ∧ Y < r ∧ r ^ 2 ∣ n)).card : ℕ) : ℝ) ≤
      (X : ℝ) / (Y : ℝ) := by
  classical
  by_cases hXY : X ≤ Y
  · -- then no such n exists: r > Y ≥ X ≥ n ≥ r²
    have : (Finset.Icc 1 X).filter (fun n => ∃ r : ℕ, r.Prime ∧ Y < r ∧ r ^ 2 ∣ n) = ∅ := by
      apply Finset.filter_false_of_mem
      rintro n hn ⟨r, hr, hYr, hd⟩
      simp only [Finset.mem_Icc] at hn
      have := Nat.le_of_dvd (by omega) hd
      have : r ≤ r ^ 2 := by nlinarith [hr.two_le]
      omega
    rw [this, Finset.card_empty, Nat.cast_zero]
    positivity
  replace hXY : Y < X := by omega
  have hsub : (Finset.Icc 1 X).filter (fun n => ∃ r : ℕ, r.Prime ∧ Y < r ∧ r ^ 2 ∣ n) ⊆
      (Finset.Ioc Y X).biUnion (fun r => (Finset.Ioc 0 X).filter (fun n => r ^ 2 ∣ n)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, r, hr, hYr, hd⟩ := hn
    have := Nat.le_of_dvd (by omega) hd
    have : r ≤ r ^ 2 := by nlinarith [hr.two_le]
    simp only [Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_filter]
    exact ⟨r, ⟨hYr, by omega⟩, ⟨by omega, hnX⟩, hd⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at hcard
  have hcardR : (((Finset.Icc 1 X).filter (fun n => ∃ r : ℕ, r.Prime ∧ Y < r ∧ r ^ 2 ∣ n)).card : ℝ) ≤
      ∑ r ∈ Finset.Ioc Y X, ((X / r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
  have hterm : ∀ r ∈ Finset.Ioc Y X, ((X / r ^ 2 : ℕ) : ℝ) ≤
      (X : ℝ) * (1 / ((r : ℝ) * ((r : ℝ) - 1))) := by
    intro r hr
    simp only [Finset.mem_Ioc] at hr
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    calc ((X / r ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((r : ℝ) ^ 2) := by
          have := (Nat.cast_div_le : ((X / r ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((r ^ 2 : ℕ) : ℝ))
          push_cast at this; exact this
      _ ≤ (X : ℝ) * (1 / ((r : ℝ) * ((r : ℝ) - 1))) := by
        rw [mul_one_div]
        apply div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  obtain ⟨n, rfl⟩ : ∃ n, X = Y + n := ⟨X - Y, by omega⟩
  rw [telescope Y hY n] at hsum
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have : (0 : ℝ) ≤ 1 / ((Y + n : ℕ) : ℝ) := by positivity
  have hX0 : (0 : ℝ) ≤ ((Y + n : ℕ) : ℝ) := by positivity
  calc _ ≤ _ := hcardR
    _ ≤ ((Y + n : ℕ) : ℝ) * (1 / (Y : ℝ) - 1 / ((Y + n : ℕ) : ℝ)) := hsum
    _ ≤ ((Y + n : ℕ) : ℝ) * (1 / (Y : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hX0; linarith
    _ = _ := by rw [mul_one_div]

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

open Classical in
/-- **Nichols Lemma 5.4, counting form of the combinatorial core**: in the setting of
`sieve_family_historical` (`V = x (k+1)` full, `A = x k` free, `H = x (k+2)`), the number of
`P(m)`-proper terms among `x 0..x (k+1)` is at least `#{u : 1 < u, t u < H, gcd(u, m A V) = 1}`.
(Nichols then lower-bounds this sieve count by `H/(p log log H)` using Mertens; not done here.) -/
theorem pcount_ge_sieve (m t q : ℕ) (ht : t.Prime) (hq : q.Prime) (htq : t ≠ q)
    (htm : t ∣ m) (hqm : q ∣ m) (k : ℕ) (hV : Full m (x (k + 1))) (hA : Free m (x k)) :
    ((Finset.range (x (k + 2))).filter (fun u => 1 < u ∧ t * u < x (k + 2) ∧
        Nat.Coprime u (m * x k * x (k + 1)))).card ≤ Pcount m (k + 1) := by
  rw [Pcount, cnt_eq_card]
  have hfam : ∀ u, (1 < u ∧ t * u < x (k + 2) ∧ Nat.Coprime u (m * x k * x (k + 1))) →
      ∃ j ≤ k + 1, x j = t * u ∧ Proper m (x j) := fun u hu =>
    sieve_family_historical m t q ht hq htq htm hqm k hV hA u hu.1 hu.2.2 hu.2.1
  let f : ℕ → ℕ := fun u =>
    if h : (1 < u ∧ t * u < x (k + 2) ∧ Nat.Coprime u (m * x k * x (k + 1))) then
      Classical.choose (hfam u h) else 0
  have hf : ∀ u, (h : 1 < u ∧ t * u < x (k + 2) ∧ Nat.Coprime u (m * x k * x (k + 1))) →
      f u ≤ k + 1 ∧ x (f u) = t * u ∧ Proper m (x (f u)) := by
    intro u h
    simp only [f, dif_pos h]
    exact Classical.choose_spec (hfam u h)
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hu
    obtain ⟨a, -, c⟩ := hf u hu.2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    exact ⟨by omega, c⟩
  · intro u hu u' hu' he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hu hu'
    obtain ⟨-, b, -⟩ := hf u hu.2
    obtain ⟨-, b', -⟩ := hf u' hu'.2
    have he' : f u = f u' := he
    rw [he', b'] at b
    exact (Nat.eq_of_mul_eq_mul_left ht.pos b).symm

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- Primes above `M`: `bigP M i` is the `(M+1+i)`-th prime; strictly increasing, all `> M`. -/
noncomputable def bigP (M i : ℕ) : ℕ := Nat.nth Nat.Prime (M + 1 + i)

lemma bigP_prime (M i : ℕ) : (bigP M i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

lemma bigP_strictMono (M : ℕ) : StrictMono (bigP M) := fun _ _ h =>
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

lemma bigP_gt (M i : ℕ) : M < bigP M i :=
  lt_of_lt_of_le (by omega) (Nat.le_nth fun hf => absurd hf Nat.infinite_setOfPred_prime)

/-- The tail `r·P₀, P₀P₁, P₁P₂, …` of Nichols' Lemma 2.1 construction. -/
noncomputable def tailT (M r : ℕ) : ℕ → ℕ
  | 0 => r * bigP M 0
  | a + 1 => bigP M a * bigP M (a + 1)

lemma tailT_factor (M r : ℕ) (hr : r.Prime) (a q : ℕ) (hq : q.Prime) (hd : q ∣ tailT M r a) :
    q = r ∨ ∃ i ≤ a, q = bigP M i := by
  rcases a with _ | a
  · rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hr).1 h)
    · exact Or.inr ⟨0, le_rfl, (Nat.prime_dvd_prime_iff_eq hq (bigP_prime M 0)).1 h⟩
  · rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
    · exact Or.inr ⟨a, by omega, (Nat.prime_dvd_prime_iff_eq hq (bigP_prime M a)).1 h⟩
    · exact Or.inr ⟨a + 1, le_rfl, (Nat.prime_dvd_prime_iff_eq hq (bigP_prime M (a + 1))).1 h⟩

lemma bigP_dvd_tailT (M r a : ℕ) : bigP M a ∣ tailT M r a := by
  rcases a with _ | a
  · exact dvd_mul_left _ _
  · exact dvd_mul_left _ _

lemma tailT_pos (M r : ℕ) (hr : r.Prime) (a : ℕ) : 0 < tailT M r a := by
  rcases a with _ | a
  · exact Nat.mul_pos hr.pos (bigP_prime M 0).pos
  · exact Nat.mul_pos (bigP_prime M a).pos (bigP_prime M (a + 1)).pos

lemma bigP_not_dvd_tailT (M r : ℕ) (hr : r.Prime) (hrM : r ≤ M) {a a' : ℕ} (h : a < a') :
    ¬ bigP M a' ∣ tailT M r a := by
  intro hd
  rcases tailT_factor M r hr a _ (bigP_prime M a') hd with h1 | ⟨i, hi, h1⟩
  · have := bigP_gt M a'; omega
  · have := bigP_strictMono M (show i < a' by omega); omega

lemma tailT_injective (M r : ℕ) (hr : r.Prime) (hrM : r ≤ M) : Function.Injective (tailT M r) := by
  intro a a' he
  rcases lt_trichotomy a a' with h | h | h
  · exact absurd (he ▸ bigP_dvd_tailT M r a') (bigP_not_dvd_tailT M r hr hrM h)
  · exact h
  · exact absurd (he.symm ▸ bigP_dvd_tailT M r a) (bigP_not_dvd_tailT M r hr hrM h)

/-- **Nichols Lemma 2.1, "if" direction**: a finite valid prefix `b 0..b (n+2)` (starting `1, 2`,
distinct positive terms, overlap and lag-two coprimality) whose last term has a prime `r` not
dividing the previous term extends to an infinite valid sequence. -/
theorem continuation_exists (b : ℕ → ℕ) (n : ℕ) (hb0 : b 0 = 1) (hb1 : b 1 = 2)
    (hinj : ∀ i ≤ n + 2, ∀ j ≤ n + 2, b i = b j → i = j) (hpos : ∀ i ≤ n + 2, 0 < b i)
    (hcond : ∀ i ≤ n, 1 < Nat.gcd (b (i + 2)) (b (i + 1)) ∧ Nat.gcd (b (i + 2)) (b i) = 1)
    (r : ℕ) (hr : r.Prime) (hrd : r ∣ b (n + 2)) (hrn : ¬ r ∣ b (n + 1)) :
    ∃ c : ℕ → ℕ, ValidSeq c ∧ ∀ i ≤ n + 2, c i = b i := by
  classical
  -- bound M for the prefix and r
  let M := r + ∑ i ∈ Finset.range (n + 3), b i
  have hbM : ∀ i ≤ n + 2, b i ≤ M := fun i hi =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega)))
      (Nat.le_add_left _ _)
  have hrM : r ≤ M := Nat.le_add_right _ _
  have hPb : ∀ a, ∀ i ≤ n + 2, ¬ bigP M a ∣ b i := fun a i hi hd => by
    have := Nat.le_of_dvd (hpos i hi) hd; have := hbM i hi; have := bigP_gt M a; omega
  let c : ℕ → ℕ := fun i => if i ≤ n + 2 then b i else tailT M r (i - (n + 3))
  have hc_pre : ∀ i ≤ n + 2, c i = b i := fun i hi => if_pos hi
  have hc_tail : ∀ a, c (n + 3 + a) = tailT M r a := fun a => by
    simp only [c, if_neg (show ¬ n + 3 + a ≤ n + 2 by omega)]; congr 1; omega
  refine ⟨c, ⟨?_, ?_, ?_, ?_, ?_⟩, hc_pre⟩
  · rw [hc_pre 0 (by omega)]; exact hb0
  · rw [hc_pre 1 (by omega)]; exact hb1
  · intro i j he
    rcases Nat.lt_or_ge i (n + 3) with hi | hi <;> rcases Nat.lt_or_ge j (n + 3) with hj | hj
    · rw [hc_pre i (by omega), hc_pre j (by omega)] at he; exact hinj i (by omega) j (by omega) he
    · obtain ⟨a, rfl⟩ : ∃ a, j = n + 3 + a := ⟨j - (n + 3), by omega⟩
      rw [hc_pre i (by omega), hc_tail] at he
      exact absurd (he ▸ bigP_dvd_tailT M r a) (hPb a i (by omega))
    · obtain ⟨a, rfl⟩ : ∃ a, i = n + 3 + a := ⟨i - (n + 3), by omega⟩
      rw [hc_pre j (by omega), hc_tail] at he
      exact absurd (he.symm ▸ bigP_dvd_tailT M r a) (hPb a j (by omega))
    · obtain ⟨a, rfl⟩ : ∃ a, i = n + 3 + a := ⟨i - (n + 3), by omega⟩
      obtain ⟨a', rfl⟩ : ∃ a', j = n + 3 + a' := ⟨j - (n + 3), by omega⟩
      rw [hc_tail, hc_tail] at he
      rw [tailT_injective M r hr hrM he]
  · intro i
    rcases Nat.lt_or_ge i (n + 3) with hi | hi
    · rw [hc_pre i (by omega)]; exact hpos i (by omega)
    · obtain ⟨a, rfl⟩ : ∃ a, i = n + 3 + a := ⟨i - (n + 3), by omega⟩
      rw [hc_tail]; exact tailT_pos M r hr a
  · intro i
    have gcd_gt : ∀ {u v w : ℕ}, w.Prime → w ∣ u → w ∣ v → 0 < v → 1 < Nat.gcd u v :=
      fun hw hu hv hv0 => by
        have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hv0) (Nat.dvd_gcd hu hv)
        have := hw.two_le; omega
    rcases Nat.lt_or_ge i (n + 1) with hi | hi
    · rw [hc_pre (i + 2) (by omega), hc_pre (i + 1) (by omega), hc_pre i (by omega)]
      exact hcond i (by omega)
    rcases Nat.lt_or_ge i (n + 2) with hi2 | hi2
    · -- i = n + 1
      have : i = n + 1 := by omega
      subst this
      rw [show n + 1 + 2 = n + 3 + 0 by omega, hc_tail, hc_pre (n + 1 + 1) (by omega),
        hc_pre (n + 1) (by omega)]
      refine ⟨gcd_gt hr (dvd_mul_right _ _) hrd (hpos _ (by omega)), ?_⟩
      exact Nat.Coprime.mul ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrn)
        ((Nat.Prime.coprime_iff_not_dvd (bigP_prime M 0)).mpr (hPb 0 (n + 1) (by omega)))
    rcases Nat.lt_or_ge i (n + 3) with hi3 | hi3
    · -- i = n + 2
      have : i = n + 2 := by omega
      subst this
      rw [show n + 2 + 2 = n + 3 + 1 by omega, show n + 2 + 1 = n + 3 + 0 by omega, hc_tail,
        hc_tail, hc_pre (n + 2) le_rfl]
      refine ⟨gcd_gt (bigP_prime M 0) (dvd_mul_right _ _) (dvd_mul_left _ _)
        (tailT_pos M r hr 0), ?_⟩
      exact Nat.Coprime.mul
        ((Nat.Prime.coprime_iff_not_dvd (bigP_prime M 0)).mpr (hPb 0 (n + 2) le_rfl))
        ((Nat.Prime.coprime_iff_not_dvd (bigP_prime M 1)).mpr (hPb 1 (n + 2) le_rfl))
    · obtain ⟨a, rfl⟩ : ∃ a, i = n + 3 + a := ⟨i - (n + 3), by omega⟩
      rw [show n + 3 + a + 2 = n + 3 + (a + 2) by omega,
        show n + 3 + a + 1 = n + 3 + (a + 1) by omega, hc_tail, hc_tail, hc_tail]
      refine ⟨gcd_gt (bigP_prime M (a + 1)) (dvd_mul_right _ _) (dvd_mul_left _ _)
        (tailT_pos M r hr (a + 1)), ?_⟩
      show Nat.Coprime (tailT M r (a + 2)) (tailT M r a)
      rw [coprime_iff_primes]
      intro q hq hq1 hq2
      have hq1' : q ∣ bigP M (a + 1) * bigP M (a + 2) := hq1
      rcases (Nat.Prime.dvd_mul hq).1 hq1' with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (bigP_prime M (a + 1))).1 h] at hq2
        exact bigP_not_dvd_tailT M r hr hrM (show a < a + 1 by omega) hq2
      · rw [(Nat.prime_dvd_prime_iff_eq hq (bigP_prime M (a + 2))).1 h] at hq2
        exact bigP_not_dvd_tailT M r hr hrM (show a < a + 2 by omega) hq2

end OMA.S_oeis_a337276


namespace OMA.S_oeis_a337276

/-- **Nichols Theorem 1.1, full range statement, conditional on `ProperRatio`**: a positive
integer occurs in the sequence iff it is `1`, `2`, or has two distinct prime factors. -/
theorem range_of_properRatio (h : ProperRatio) (m : ℕ) (hm : 0 < m) :
    Appears m ↔ (m = 1 ∨ m = 2 ∨ TwoPrimes m) := by
  constructor
  · rintro ⟨k, hk⟩
    rcases (mem_terms k m).1 hk with h1 | ⟨j, -, rfl⟩
    · exact Or.inl h1
    · rcases j with _ | j
      · exact Or.inr (Or.inl x_zero)
      · exact Or.inr (Or.inr (twoPrimes_x_succ j))
  · rintro (rfl | rfl | h2)
    · exact ⟨0, by simp [terms]⟩
    · exact ⟨0, by simp [terms]⟩
    · exact surjective_of_episodeExclusion
        (episodeExclusion_of_fullStartFinite (fullStartFinite_of_properRatio h)) m hm h2

end OMA.S_oeis_a337276


#print axioms OMA.S_oeis_a337276.terms_succ_spec
#print axioms OMA.S_oeis_a337276.every_prime_seen
#print axioms OMA.S_oeis_a337276.debut_shape
#print axioms OMA.S_oeis_a337276.debut_exists
#print axioms OMA.S_oeis_a337276.prime_recurs
#print axioms OMA.S_oeis_a337276.eventual_cover
#print axioms OMA.S_oeis_a337276.surjective_of_episodeExclusion
#print axioms OMA.S_oeis_a337276.main_of_episodeExclusion
#print axioms OMA.S_oeis_a337276.cutoff_exists
#print axioms OMA.S_oeis_a337276.full_return
#print axioms OMA.S_oeis_a337276.episode_grammar
#print axioms OMA.S_oeis_a337276.episodeExclusion_of_fullStartFinite
#print axioms OMA.S_oeis_a337276.main_of_fullStartFinite
#print axioms OMA.S_oeis_a337276.cnt_eq_card
#print axioms OMA.S_oeis_a337276.proper_le_full_add
#print axioms OMA.S_oeis_a337276.fullStartFinite_of_properExcess
#print axioms OMA.S_oeis_a337276.main_of_properExcess
#print axioms OMA.S_oeis_a337276.near_height_replacement
#print axioms OMA.S_oeis_a337276.full_envelope
#print axioms OMA.S_oeis_a337276.proper_unbounded
#print axioms OMA.S_oeis_a337276.twoPrimes_x_succ
#print axioms OMA.S_oeis_a337276.historical
#print axioms OMA.S_oeis_a337276.exchange_historical
#print axioms OMA.S_oeis_a337276.sieve_family_historical
#print axioms OMA.S_oeis_a337276.fcount_unbounded
#print axioms OMA.S_oeis_a337276.fullStartFinite_of_properRatio
#print axioms OMA.S_oeis_a337276.main_of_properRatio
#print axioms OMA.S_oeis_a337276.large_debut_bounded
#print axioms OMA.S_oeis_a337276.large_debuts_card
#print axioms OMA.S_oeis_a337276.prime_frontier_count
#print axioms OMA.S_oeis_a337276.primeCounting_frontier
#print axioms OMA.S_oeis_a337276.frontier_chebyshev
#print axioms OMA.S_oeis_a337276.alpha_gt_beta
#print axioms OMA.S_oeis_a337276.fifo
#print axioms OMA.S_oeis_a337276.appears_of_frequent_support
#print axioms OMA.S_oeis_a337276.pmultiple_bound
#print axioms OMA.S_oeis_a337276.frontier_of_proper_bound
#print axioms OMA.S_oeis_a337276.novelty_forced
#print axioms OMA.S_oeis_a337276.seqA_valid
#print axioms OMA.S_oeis_a337276.seqA_lex_least
#print axioms OMA.S_oeis_a337276.wolley_eq_seqA
#print axioms OMA.S_oeis_a337276.repeated_large_primes
#print axioms OMA.S_oeis_a337276.pcount_ge_sieve
#print axioms OMA.S_oeis_a337276.continuation_exists
#print axioms OMA.S_oeis_a337276.range_of_properRatio
