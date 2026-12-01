import OMAStatements.S_oeis_a337276_fixed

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

#print axioms OMA.S_oeis_a337276.terms_succ_spec
#print axioms OMA.S_oeis_a337276.every_prime_seen
