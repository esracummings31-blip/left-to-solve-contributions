import OMAStatements.S_oeis_a374446

namespace OMA.P374446
open OMA.S_oeis_a374446 Polynomial

/-! ## Run lemmas -/

def E (L : List ℕ) : Prop := ∀ r ∈ L.splitBy (· == ·), Even r.length

lemma sb_cons_head (a : ℕ) (l : List ℕ) (G : List ℕ) (T : List (List ℕ))
    (hGT : l.splitBy (· == ·) = G :: T) (ha : l.head? = some a) :
    (a :: l).splitBy (· == ·) = (a :: G) :: T := by
  have hl : l ≠ [] := by rintro rfl; simp at ha
  have hGmem : G ∈ l.splitBy (· == ·) := by rw [hGT]; simp
  have hGne : G ≠ [] := List.ne_nil_of_mem_splitBy hGmem
  have hGhead : G.head hGne = a := by
    have := List.head_head_splitBy (· == ·) hl
    simp only [hGT, List.head_cons] at this
    rw [this]
    cases l with
    | nil => exact absurd rfl hl
    | cons x l => simpa using ha
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := List.flatten_splitBy (· == ·) l
    rw [hGT] at this
    simp [← this]
  · have := List.nil_notMem_splitBy (· == ·) l
    rw [hGT] at this
    simp only [List.mem_cons, not_or] at this ⊢
    exact ⟨by simp, this.2⟩
  · intro m hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · have hc := List.isChain_of_mem_splitBy hGmem
      cases G with
      | nil => exact absurd rfl hGne
      | cons g G' =>
        simp only [List.head_cons] at hGhead
        subst hGhead
        exact List.IsChain.cons hc (by simp)
    · exact List.isChain_of_mem_splitBy (by rw [hGT]; simp [hm])
  · have hc := List.isChain_getLast_head_splitBy (· == ·) l
    rw [hGT] at hc
    cases T with
    | nil => simp
    | cons T1 T' =>
      rw [List.isChain_cons_cons] at hc ⊢
      refine ⟨?_, hc.2⟩
      obtain ⟨_, hb, h⟩ := hc.1
      refine ⟨by simp, hb, ?_⟩
      rwa [List.getLast_cons hGne]

lemma sb_single (a : ℕ) : [a].splitBy (· == ·) = [[a]] :=
  List.splitBy_of_isChain (by simp) (by simp)

lemma sb_pair (a : ℕ) : [a, a].splitBy (· == ·) = [[a, a]] :=
  List.splitBy_of_isChain (by simp) (by simp)

lemma E_nil : E [] := by simp [E]

lemma not_E_single (a : ℕ) : ¬ E [a] := by
  intro h; have := h [a] (by simp [sb_single]); simp at this

lemma not_E_ne (a b : ℕ) (L : List ℕ) (hab : a ≠ b) : ¬ E (a :: b :: L) := by
  intro h
  have : (a :: b :: L).splitBy (· == ·) = [a].splitBy (· == ·) ++ (b :: L).splitBy (· == ·) :=
    List.splitBy_append_cons (l := [a]) (a := b) L (by simpa using hab)
  have := h [a] (by rw [this, sb_single]; simp)
  simp at this

lemma E_pair (a : ℕ) (L : List ℕ) : E (a :: a :: L) ↔ E L := by
  rcases L with _ | ⟨b, L'⟩
  · simp [E, sb_pair]
  by_cases hb : b = a
  · subst hb
    have hS : (b :: L').splitBy (· == ·) ≠ [] := by simp
    obtain ⟨G, T, hGT⟩ : ∃ G T, (b :: L').splitBy (· == ·) = G :: T := by
      cases h : (b :: L').splitBy (· == ·) with
      | nil => exact absurd h hS
      | cons G T => exact ⟨G, T, rfl⟩
    have h1 := sb_cons_head b (b :: L') G T hGT rfl
    have h2 := sb_cons_head b (b :: b :: L') (b :: G) T h1 rfl
    simp only [E, h2, hGT, List.mem_cons, forall_eq_or_imp, List.length_cons]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨by simpa [Nat.even_add_one, parity_simps] using h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨by simpa [Nat.even_add_one, parity_simps] using h, h'⟩
  · have : ([a, a] ++ b :: L').splitBy (· == ·) =
        [a, a].splitBy (· == ·) ++ (b :: L').splitBy (· == ·) :=
      List.splitBy_append_cons (l := [a, a]) (a := b) L' (by
        intro x hx; simp at hx; subst hx; simpa using Ne.symm hb)
    simp only [List.cons_append, List.nil_append] at this
    simp only [E, this, sb_pair, List.singleton_append, List.mem_cons, forall_eq_or_imp,
      List.length_cons, List.length_nil]
    simp

/-! ## Binary digits -/

lemma digits_4 (k r : ℕ) (hr : r < 4) (hpos : 0 < 4 * k + r) (hk : 0 < 2 * k + r / 2) :
    Nat.digits 2 (4 * k + r) = (r % 2) :: (r / 2) :: Nat.digits 2 k := by
  rw [Nat.digits_def' (by norm_num) hpos]
  have e1 : (4 * k + r) % 2 = r % 2 := by omega
  have e2 : (4 * k + r) / 2 = 2 * k + r / 2 := by omega
  rw [e1, e2, Nat.digits_def' (by norm_num) hk]
  have e3 : (2 * k + r / 2) % 2 = r / 2 := by omega
  have e4 : (2 * k + r / 2) / 2 = k := by omega
  rw [e3, e4]

lemma ER0 (k : ℕ) (hk : 0 < k) : EvenRuns (4 * k) ↔ EvenRuns k := by
  have := digits_4 k 0 (by norm_num) (by omega) (by omega)
  simp only [add_zero] at this
  show E _ ↔ E _
  rw [this]; exact E_pair 0 _

lemma ER3 (k : ℕ) : EvenRuns (4 * k + 3) ↔ EvenRuns k := by
  have := digits_4 k 3 (by norm_num) (by omega) (by omega)
  show E _ ↔ E _
  rw [this]; exact E_pair 1 _

lemma ER1 (k : ℕ) : ¬ EvenRuns (4 * k + 1) := by
  show ¬ E _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using not_E_single 1
  · rw [digits_4 k 1 (by norm_num) (by omega) (by omega)]
    exact not_E_ne 1 0 _ (by norm_num)

lemma ER2 (k : ℕ) : ¬ EvenRuns (4 * k + 2) := by
  show ¬ E _
  rw [digits_4 k 2 (by norm_num) (by omega) (by omega)]
  exact not_E_ne 0 1 _ (by norm_num)

lemma ER_zero : EvenRuns 0 := by
  show E _; simp [E]

/-! ## The recursion, abstractly -/

section Abs
variable (g : ℕ → ℤ) (h0 : g 0 = 0) (h1 : g 1 = 1)
  (R1 : ∀ M, g (2 * M + 2) = -3 * g (M + 1) - g M)
  (R2 : ∀ M, g (2 * M + 1) = g (M + 1) + 3 * g M)
include h0 h1 R1 R2

lemma g4_0 (k : ℕ) : g (4 * k) = 8 * g k := by
  rcases k with _ | j
  · simp [h0]
  have a := R1 (2 * j + 1)
  have b := R1 j
  have c := R2 j
  rw [show 2 * (2 * j + 1) + 2 = 4 * (j + 1) by ring, show 2 * j + 1 + 1 = 2 * j + 2 by ring] at a
  rw [a, b, c]; ring

lemma g4_3 (k : ℕ) : g (4 * k + 3) = 8 * g k := by
  have a := R2 (2 * k + 1)
  rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring, show 2 * k + 1 + 1 = 2 * k + 2 by ring] at a
  rw [a, R1 k, R2 k]; ring

lemma g4_1 (j : ℕ) : g (4 * (j + 1) + 1) = g (j + 2) - 6 * g (j + 1) - 3 * g j := by
  have a := R2 (2 * (j + 1))
  rw [show 2 * (2 * (j + 1)) + 1 = 4 * (j + 1) + 1 by ring,
    show 2 * (j + 1) + 1 = 2 * (j + 1) + 1 from rfl] at a
  rw [a, R2 (j + 1), show 2 * (j + 1) = 2 * j + 2 by ring, R1 j]; ring

lemma g4_2 (j : ℕ) : g (4 * (j + 1) + 2) = -3 * g (j + 2) - 6 * g (j + 1) + g j := by
  have a := R1 (2 * (j + 1))
  rw [show 2 * (2 * (j + 1)) + 2 = 4 * (j + 1) + 2 by ring] at a
  rw [a, show 2 * (j + 1) + 1 = 2 * (j + 1) + 1 from rfl, R2 (j + 1),
    show 2 * (j + 1) = 2 * j + 2 by ring, R1 j]; ring

lemma g_par (N : ℕ) : (g N % 2 = 1 ↔ N % 4 = 1 ∨ N % 4 = 2) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ N = 4 * k + r := ⟨N / 4, N % 4, by omega, by omega⟩
  interval_cases r
  · rw [add_zero, g4_0 g h0 h1 R1 R2]; omega
  · rcases k with _ | j
    · simp [h1]
    · rw [g4_1 g h0 h1 R1 R2]
      have i1 := ih (j + 2) (by omega)
      have i2 := ih j (by omega)
      omega
  · rcases k with _ | j
    · have := R1 0; simp [h0, h1] at this; simp [this]
    · rw [g4_2 g h0 h1 R1 R2]
      have i1 := ih (j + 2) (by omega)
      have i2 := ih j (by omega)
      omega
  · rw [g4_3 g h0 h1 R1 R2]; omega

lemma g_zero (N : ℕ) : g N = 0 ↔ EvenRuns N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ N = 4 * k + r := ⟨N / 4, N % 4, by omega, by omega⟩
  interval_cases r
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [h0, ER_zero]
    · rw [add_zero, g4_0 g h0 h1 R1 R2, ER0 k hk, ← ih k (by omega)]; omega
  · have := g_par g h0 h1 R1 R2 (4 * k + 1)
    simp only [ER1, iff_false]; omega
  · have := g_par g h0 h1 R1 R2 (4 * k + 2)
    simp only [ER2, iff_false]; omega
  · rw [g4_3 g h0 h1 R1 R2, ER3, ← ih k (by omega)]; omega

end Abs


/-! ## Coefficients -/

lemma P_succ (K : ℕ) : P (K + 1) = (1 - X) ^ 3 * expand ℤ 2 (P K) := by
  rw [P, P, Finset.prod_range_succ', map_prod, pow_zero, pow_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_pow, map_sub, map_one, map_pow, expand_X, ← pow_mul, Nat.pow_succ, mul_comm (2 ^ k) 2]

lemma coeff_main (p : ℤ[X]) (n : ℕ) : ((1 - X) ^ 3 * expand ℤ 2 p).coeff n =
    (expand ℤ 2 p).coeff n - 3 * (X ^ 1 * expand ℤ 2 p).coeff n
      + 3 * (X ^ 2 * expand ℤ 2 p).coeff n - (X ^ 3 * expand ℤ 2 p).coeff n := by
  have : (1 - X : ℤ[X]) ^ 3 * expand ℤ 2 p = expand ℤ 2 p - C 3 * (X ^ 1 * expand ℤ 2 p)
      + C 3 * (X ^ 2 * expand ℤ 2 p) - X ^ 3 * expand ℤ 2 p := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [coeff_sub, coeff_add, coeff_C_mul]

lemma cE0 (K : ℕ) : (P (K + 1)).coeff 0 = (P K).coeff 0 := by
  rw [P_succ, coeff_main]
  simp [coeff_X_pow_mul', coeff_expand]

lemma cE1 (K : ℕ) : (P (K + 1)).coeff 1 = -3 * (P K).coeff 0 := by
  rw [P_succ, coeff_main]
  simp [coeff_X_pow_mul', coeff_expand]

lemma cE2 (K m : ℕ) : (P (K + 1)).coeff (2 * m + 2) = (P K).coeff (m + 1) + 3 * (P K).coeff m := by
  rw [P_succ, coeff_main]
  rw [coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul', coeff_expand two_pos,
    coeff_expand two_pos, coeff_expand two_pos, coeff_expand two_pos]
  have d1 : (2:ℕ) ∣ 2 * m + 2 := ⟨m + 1, by ring⟩
  have d2 : ¬ (2:ℕ) ∣ 2 * m + 2 - 1 := by omega
  have d3 : (2:ℕ) ∣ 2 * m + 2 - 2 := by omega
  by_cases hm : 1 ≤ m
  · have d4 : ¬ (2:ℕ) ∣ 2 * m + 2 - 3 := by omega
    simp only [d1, d2, d3, d4, if_true, if_false, show 1 ≤ 2 * m + 2 by omega,
      show 2 ≤ 2 * m + 2 by omega, show 3 ≤ 2 * m + 2 by omega]
    rw [show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m + 2 - 2) / 2 = m by omega]
    ring
  · simp only [d1, d2, d3, if_true, if_false, show 1 ≤ 2 * m + 2 by omega,
      show 2 ≤ 2 * m + 2 by omega, show ¬ 3 ≤ 2 * m + 2 by omega]
    rw [show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m + 2 - 2) / 2 = m by omega]
    ring

lemma cE3 (K m : ℕ) : (P (K + 1)).coeff (2 * m + 3) = -3 * (P K).coeff (m + 1) - (P K).coeff m := by
  rw [P_succ, coeff_main]
  rw [coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul', coeff_expand two_pos,
    coeff_expand two_pos, coeff_expand two_pos, coeff_expand two_pos]
  rw [if_neg (by omega), if_pos (by omega), if_pos ⟨m + 1, by omega⟩, if_pos (by omega),
    if_neg (by omega), if_pos (by omega), if_pos ⟨m, by omega⟩]
  rw [show (2 * m + 3 - 1) / 2 = m + 1 by omega, show (2 * m + 3 - 3) / 2 = m by omega]
  ring

lemma c0 (K : ℕ) : (P K).coeff 0 = 1 := by
  induction K with
  | zero => simp [P]
  | succ K ih => rw [cE0, ih]

lemma stab (n : ℕ) : ∀ K K', n < 2 ^ K → n < 2 ^ K' → (P K).coeff n = (P K').coeff n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K K' hK hK'
  rcases n with _ | _ | m
  · rw [c0, c0]
  · rcases K with _ | J
    · simp at hK
    rcases K' with _ | J'
    · simp at hK'
    rw [cE1, cE1, c0, c0]
  · rcases K with _ | J
    · simp at hK
    rcases K' with _ | J'
    · simp at hK'
    rw [pow_succ] at hK hK'
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show q + q + 1 + 1 = 2 * q + 2 by ring, cE2, cE2,
        ih (q + 1) (by omega) J J' (by omega) (by omega), ih q (by omega) J J' (by omega) (by omega)]
    · rw [show 2 * q + 1 + 1 + 1 = 2 * q + 3 by ring, cE3, cE3,
        ih (q + 1) (by omega) J J' (by omega) (by omega), ih q (by omega) J J' (by omega) (by omega)]

lemma A_eq (n K : ℕ) (hK : n < 2 ^ K) : A373308 n = (P K).coeff n :=
  stab n (n + 1) K (by
    have := Nat.lt_two_pow_self (n := n); rw [pow_succ]; omega) hK

lemma big (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self

lemma A0 : A373308 0 = 1 := by rw [A373308, c0]

lemma A1 : A373308 1 = -3 := by rw [A373308, cE1, c0]; ring

lemma A2 (m : ℕ) : A373308 (2 * m + 2) = A373308 (m + 1) + 3 * A373308 m := by
  have h := big (2 * m + 2)
  rw [A_eq _ (2 * m + 3) (by rw [pow_succ]; omega), cE2,
    ← A_eq _ _ (by omega), ← A_eq _ _ (by omega)]

lemma A3 (m : ℕ) : A373308 (2 * m + 3) = -3 * A373308 (m + 1) - A373308 m := by
  have h := big (2 * m + 3)
  rw [A_eq _ (2 * m + 4) (by rw [pow_succ]; omega), cE3,
    ← A_eq _ _ (by omega), ← A_eq _ _ (by omega)]

noncomputable def gg : ℕ → ℤ
  | 0 => 0
  | n + 1 => A373308 n

lemma A_zero_iff (n : ℕ) : A373308 n = 0 ↔ EvenRuns (n + 1) := by
  have := g_zero gg rfl (by simp [gg, A0])
    (by
      intro M
      rcases M with _ | m
      · simp [gg, A1, A0]
      · show A373308 (2 * (m + 1) + 1) = -3 * A373308 (m + 1) - A373308 m
        rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, A3])
    (by
      intro M
      rcases M with _ | m
      · simp [gg, A0]
      · show A373308 (2 * (m + 1)) = A373308 (m + 1) + 3 * A373308 m
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, A2]) (n + 1)
  simpa [gg] using this

lemma ER_3pow (a : ℕ) : EvenRuns (3 * 4 ^ a) := by
  induction a with
  | zero => simpa using (ER3 0).2 ER_zero
  | succ a ih =>
    rw [pow_succ, show 3 * (4 ^ a * 4) = 4 * (3 * 4 ^ a) by ring, ER0 _ (by positivity)]
    exact ih

open Classical in
lemma final (j : ℕ) : Nat.nth (fun m => A373308 m = 0) j = Nat.nth EvenRuns (j + 1) - 1 := by
  have hinf : (Set.ofPred fun m => A373308 m = 0).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ⟨3 * 4 ^ a - 1, ?_, ?_⟩
    · show A373308 _ = 0
      rw [A_zero_iff, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))]
      exact ER_3pow a
    · have : a < 4 ^ a := Nat.lt_pow_self (by norm_num)
      omega
  set m := Nat.nth (fun m => A373308 m = 0) j with hmdef
  have hm : A373308 m = 0 := Nat.nth_mem_of_infinite hinf j
  have hc : Nat.count (fun m => A373308 m = 0) m = j := Nat.count_nth_of_infinite hinf j
  have hfun : (fun k => EvenRuns (k + 1)) = (fun m => A373308 m = 0) := by
    funext k; exact propext (A_zero_iff k).symm
  have hc2 : Nat.count EvenRuns (m + 1) = j + 1 := by
    rw [Nat.count_succ']
    simp only [ER_zero, if_true]
    rw [← hc]
    congr 1
    simp_rw [hfun]
  have := Nat.nth_count (p := EvenRuns) ((A_zero_iff m).1 hm)
  rw [hc2] at this
  omega

end OMA.P374446

open OMA.P374446 OMA.S_oeis_a374446 in
theorem OMA.solution : type_of% @OMA.S_oeis_a374446.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp only [a, A001196, Nat.add_sub_cancel]
  exact final j
