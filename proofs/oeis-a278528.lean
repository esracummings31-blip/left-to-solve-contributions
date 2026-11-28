import OMAStatements.S_oeis_a278528

namespace OMA.P278528
open OMA.S_oeis_a278528

lemma dropEvery_append (k c : ℕ) (l : List ℕ) (x : ℕ) :
    dropEvery k c (l ++ [x]) =
      dropEvery k c l ++ (if (c + l.length) % k = 0 then [] else [x]) := by
  induction l generalizing c with
  | nil => simp [dropEvery]
  | cons y l ih =>
    simp only [List.cons_append, dropEvery, ih, List.length_cons]
    rw [show c + 1 + l.length = c + (l.length + 1) by ring]
    split_ifs <;> simp

lemma dropEvery_sublist (k c : ℕ) (l : List ℕ) : (dropEvery k c l).Sublist l := by
  induction l generalizing c with
  | nil => simp [dropEvery]
  | cons y l ih =>
    simp only [dropEvery]
    split_ifs
    · exact (ih _).cons y
    · exact (ih _).cons_cons y

lemma dropEvery_length (k : ℕ) (hk : 1 ≤ k) (l : List ℕ) :
    (dropEvery k 1 l).length = l.length - l.length / k := by
  induction l using List.reverseRecOn with
  | nil => simp [dropEvery]
  | append_singleton l x ih =>
    rw [dropEvery_append, List.length_append, ih, List.length_append, List.length_singleton]
    rw [Nat.succ_div]
    have h1 : l.length / k ≤ l.length := Nat.div_le_self _ _
    by_cases hd : k ∣ l.length + 1
    · have : (1 + l.length) % k = 0 := by rw [add_comm]; exact Nat.mod_eq_zero_of_dvd hd
      simp [this, hd]
      try omega
    · have : (1 + l.length) % k ≠ 0 := by rw [add_comm]; exact fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [this, hd]
      try omega

abbrev L (x j : ℕ) : ℕ := (survivors x j).length

lemma L_zero (x : ℕ) : L x 0 = x := by simp [L, survivors]

lemma L_succ (x j : ℕ) : L x (j + 1) = L x j - L x j / (j + 2) := by
  simp only [L, survivors]; exact dropEvery_length _ (by omega) _

lemma L_le (x j : ℕ) : L x (j + 1) ≤ L x j := by rw [L_succ]; exact Nat.sub_le _ _

lemma L_anti (x : ℕ) {i j : ℕ} (h : i ≤ j) : L x j ≤ L x i := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact (L_le _ _).trans ih

/-! ## The loop -/

lemma ediv_key (m : ℕ) (r : ℤ) :
    ((m : ℤ) * (r - m)) / (m + 1) - 1 = (r - r / (m + 1)) - (m + 1) := by
  have hpos : (0 : ℤ) < m + 1 := by positivity
  have hr := Int.mul_ediv_add_emod r (m + 1)
  set q := r / (m + 1)
  set s := r % (m + 1)
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by positivity)
  have hs1 : s < m + 1 := Int.emod_lt_of_pos _ hpos
  have e : (m : ℤ) * (r - m) = (m - s) + (m * q + s - m) * (m + 1) := by rw [← hr]; ring
  rw [e, Int.add_mul_ediv_right _ _ hpos.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  rw [← hr]; ring


lemma alg_step (x : ℤ) (m : ℕ) (r : ℤ) (h : alg x m = m * (r - m)) :
    alg x (m + 1) = |((m : ℤ) + 1) * ((r - r / (m + 1)) - (m + 1))| := by
  simp only [alg]
  rw [h]
  have e := Int.mul_ediv_add_emod ((m : ℤ) * (r - m)) (m + 1)
  have : (m : ℤ) * (r - m) - (m + 1) - (m : ℤ) * (r - m) % (m + 1) =
      ((m : ℤ) + 1) * ((m : ℤ) * (r - m) / (m + 1) - 1) := by linarith
  push_cast
  rw [this, ediv_key]

lemma L_succ' (x m : ℕ) (hm : 1 ≤ m) :
    (L x m : ℤ) = (L x (m - 1) : ℤ) - (L x (m - 1) : ℤ) / (m + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [L_succ, Nat.add_sub_cancel, Nat.cast_sub (Nat.div_le_self _ _), Int.natCast_div]
  push_cast; ring_nf

lemma alg_eq (x : ℕ) (m : ℕ) (hm : 1 ≤ m) (h : ∀ j, 1 ≤ j → j < m → j ≤ L x (j - 1)) :
    alg x m = |(m : ℤ) * ((L x (m - 1) : ℤ) - m)| := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [alg, L_zero]
  | succ m hm ih =>
    have ih' := ih (fun j h1 h2 => h j h1 (by omega))
    have hmL : m ≤ L x (m - 1) := h m hm (by omega)
    have hnn : 0 ≤ (m : ℤ) * ((L x (m - 1) : ℤ) - m) := by
      apply mul_nonneg (by positivity); have : (m : ℤ) ≤ L x (m - 1) := by exact_mod_cast hmL
      linarith
    rw [abs_of_nonneg hnn] at ih'
    rw [alg_step _ _ _ ih', Nat.add_sub_cancel, L_succ' x m hm]
    push_cast; ring_nf

/-! ## Structure of the survivors of `n` versus `n - 1` -/

def al (n : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => al n j && (L n j % (j + 2) != 0)

lemma surv_sub (x j : ℕ) : (survivors x j).Sublist (List.range' 1 x) := by
  induction j with
  | zero => simp [survivors]
  | succ j ih => exact (dropEvery_sublist _ _ _).trans ih

lemma notmem (n j : ℕ) (hn : 1 ≤ n) : n ∉ survivors (n - 1) j := by
  intro h
  have := (surv_sub _ _).subset h
  simp [List.mem_range'] at this
  omega

lemma struct (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    survivors n j = survivors (n - 1) j ++ (if al n j then [n] else []) := by
  induction j with
  | zero =>
    simp only [survivors, al, if_true]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [List.range'_concat]; simp; ring
  | succ j ih =>
    have hL : L n j = L (n - 1) j + (if al n j then 1 else 0) := by
      simp only [L]; rw [ih]; split_ifs <;> simp
    simp only [survivors]
    rw [ih]
    by_cases ha : al n j
    · simp only [ha, if_true]
      rw [dropEvery_append]
      have : al n (j + 1) = (L n j % (j + 2) != 0) := by simp [al, ha]
      rw [this, hL]
      simp only [ha, if_true]
      rw [show 1 + (survivors (n - 1) j).length = L (n - 1) j + 1 by simp [L]; ring]
      by_cases hd : (L (n - 1) j + 1) % (j + 2) = 0 <;> simp [hd]
    · have : al n (j + 1) = false := by simp [al, ha]
      simp [ha, this]

lemma mem_iff (n : ℕ) (hn : 1 ≤ n) (j : ℕ) : n ∈ survivors n j ↔ al n j = true := by
  rw [struct n hn j]
  have := notmem n j hn
  split_ifs with h <;> simp [h, this]

lemma L_rel (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    L n j = L (n - 1) j + (if al n j then 1 else 0) := by
  simp only [L]; rw [struct n hn j]; split_ifs <;> simp

lemma al_succ (n j : ℕ) : al n (j + 1) = true ↔ al n j = true ∧ L n j % (j + 2) ≠ 0 := by
  simp [al]

lemma al_anti (n : ℕ) {i j : ℕ} (h : i ≤ j) (hj : al n j = true) : al n i = true := by
  induction h with
  | refl => exact hj
  | step _ ih => exact ih ((al_succ _ _).1 ‹_›).1


lemma diffm (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h1 : ∀ j, 1 ≤ j → j < m → j ≤ L n (j - 1))
    (h2 : ∀ j, 1 ≤ j → j < m → j ≤ L (n - 1) (j - 1))
    (hal : al n (m - 1) = true) (hle : m ≤ L (n - 1) (m - 1)) :
    alg n m - alg ((n - 1 : ℕ) : ℤ) m = m := by
  rw [alg_eq n m hm h1, alg_eq (n - 1) m hm h2, L_rel n hn (m - 1)]
  simp only [hal, if_true]
  have hle' : (m : ℤ) ≤ L (n - 1) (m - 1) := by exact_mod_cast hle
  rw [abs_of_nonneg (by push_cast; apply mul_nonneg (by positivity); linarith),
    abs_of_nonneg (by apply mul_nonneg (by positivity); linarith)]
  push_cast; ring

lemma kq (x k : ℕ) (hk : 2 ≤ k) (hx : k ≤ x) (hmod : x % k ≠ 0) (hle : x - x / k ≤ k) :
    x = k + 1 := by
  have h1 := Nat.div_add_mod x k
  have hq : 1 ≤ x / k := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hs : x % k < k := Nat.mod_lt _ (by omega)
  by_cases hq2 : 2 ≤ x / k
  · have : k * 2 ≤ k * (x / k) := Nat.mul_le_mul_left _ hq2
    have : 2 * (x / k) ≤ k * (x / k) := Nat.mul_le_mul_right _ hk
    omega
  · have hq1 : x / k = 1 := by omega
    rw [hq1] at h1 hle
    omega

open Classical in
theorem final (n : ℕ) (hn : 1 ≤ n) :
    ∃ M : ℕ, 1 ≤ M ∧ alg n M = alg ((n : ℤ) - 1) M ∧
      (∀ m < M, alg n m ≠ alg ((n : ℤ) - 1) m) ∧
      (a n : ℤ) = max (alg n (M - 1) - alg ((n : ℤ) - 1) (M - 1)) 0 := by
  have hc : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hc]
  have h0 : alg n 0 ≠ alg ((n - 1 : ℕ) : ℤ) 0 := by simp only [alg]; omega
  by_cases hR : ∃ m, RemovedIn n m
  · obtain ⟨hR1, hRa, hRb⟩ := Nat.find_spec hR
    have haR : a n = Nat.find hR := by simp [a, hR]
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hR = k + 1 := ⟨Nat.find hR - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, mem_iff n hn] at hRa
    rw [hk, mem_iff n hn] at hRb
    have hmod : L n k % (k + 2) = 0 := by
      by_contra hne; exact hRb ((al_succ n k).2 ⟨hRa, hne⟩)
    have hLk : L n k = L (n - 1) k + 1 := by rw [L_rel n hn k]; simp [hRa]
    have hbig : k + 2 ≤ L n k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
    have hj : ∀ j ≤ k, k + 2 ≤ L n j ∧ L n j = L (n - 1) j + 1 ∧ al n j = true := by
      intro j hj
      have ha := al_anti n hj hRa
      refine ⟨(L_anti n hj).trans' hbig, by rw [L_rel n hn j]; simp [ha], ha⟩
    have c1 : ∀ j, 1 ≤ j → j < k + 2 → j ≤ L n (j - 1) := fun j h1 h2 => by
      have := hj (j - 1) (by omega); omega
    have c2 : ∀ j, 1 ≤ j → j < k + 2 → j ≤ L (n - 1) (j - 1) := fun j h1 h2 => by
      have := hj (j - 1) (by omega); omega
    refine ⟨k + 2, by omega, ?_, ?_, ?_⟩
    · rw [alg_eq n (k + 2) (by omega) c1, alg_eq (n - 1) (k + 2) (by omega) c2,
        show k + 2 - 1 = k + 1 by omega, L_rel n hn (k + 1)]
      simp [hRb]
    · intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · exact h0
      · have := diffm n m hn hm1 (fun j a b => c1 j a (by omega)) (fun j a b => c2 j a (by omega))
          (hj (m - 1) (by omega)).2.2 (by have := hj (m - 1) (by omega); omega)
        intro he; rw [he] at this; simp at this; omega
    · have := diffm n (k + 1) hn (by omega) (fun j a b => c1 j a (by omega))
        (fun j a b => c2 j a (by omega)) (by simpa using hRa)
        (by have := hj k le_rfl; simp at this ⊢; omega)
      rw [show k + 2 - 1 = k + 1 by omega, this, haR, hk]
      push_cast
      exact (max_eq_left (by positivity)).symm
  · have haR : a n = 0 := by simp [a, hR]
    have hal : ∀ j, al n j = true := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        by_contra hne
        exact hR ⟨j + 1, by omega, by simpa [mem_iff n hn] using ih,
          by simpa [mem_iff n hn] using hne⟩
    have hrel : ∀ j, L n j = L (n - 1) j + 1 := fun j => by rw [L_rel n hn j]; simp [hal j]
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      refine ⟨2, by omega, ?_, ?_, ?_⟩
      · simp [alg]
      · intro m hm
        interval_cases m
        · exact h0
        · simp [alg]
      · rw [haR]; simp [alg]
    · let P : ℕ → Prop := fun m => 1 ≤ m ∧ m + 1 ≤ L n (m - 1)
      have P1 : P 1 := ⟨le_rfl, by simp [L_zero]; omega⟩
      set m1 := Nat.findGreatest P n with hm1
      have hP : P m1 := Nat.findGreatest_spec (P := P) (m := 1) (by omega) P1
      have hnot : ¬ P (m1 + 1) := by
        intro h
        by_cases hle : m1 + 1 ≤ n
        · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle h
        · have := h.2; have := L_anti n (Nat.zero_le (m1 + 1 - 1)); rw [L_zero] at this; omega
      obtain ⟨hm1a, hm1b⟩ := hP
      have hnb : L n m1 + 2 ≤ m1 + 2 ∨ L n m1 < m1 + 2 := by
        right; by_contra hh; exact hnot ⟨by omega, by simp; omega⟩
      have hmod : L n (m1 - 1) % (m1 + 1) ≠ 0 := by
        have := (al_succ n (m1 - 1)).1 (by simpa [Nat.sub_add_cancel hm1a] using hal m1)
        rw [show m1 - 1 + 2 = m1 + 1 by omega] at this; exact this.2
      have hsucc : L n m1 = L n (m1 - 1) - L n (m1 - 1) / (m1 + 1) := by
        have := L_succ n (m1 - 1)
        rw [Nat.sub_add_cancel hm1a, show m1 - 1 + 2 = m1 + 1 by omega] at this; exact this
      have hx : L n (m1 - 1) = m1 + 2 :=
        kq _ _ (by omega) (by omega) hmod (by rw [← hsucc]; omega)
      have hLm1 : L n m1 = m1 + 1 := by
        rw [hsucc, hx, show (m1 + 2) / (m1 + 1) = 1 from
          (Nat.div_eq_iff (by omega)).2 ⟨by omega, by omega⟩]; omega
      have hjj : ∀ j, j ≤ m1 - 1 → m1 + 2 ≤ L n j := fun j hj => (L_anti n hj).trans' hx.ge
      have c1 : ∀ j, 1 ≤ j → j < m1 + 1 → j ≤ L n (j - 1) := fun j h1 h2 => by
        have := hjj (j - 1) (by omega); omega
      have c2 : ∀ j, 1 ≤ j → j < m1 + 1 → j ≤ L (n - 1) (j - 1) := fun j h1 h2 => by
        have := hjj (j - 1) (by omega); have := hrel (j - 1); omega
      have hA : alg n (m1 + 1) = 0 := by
        rw [alg_eq n (m1 + 1) (by omega) c1, Nat.add_sub_cancel, hLm1]; simp
      have hB : alg ((n - 1 : ℕ) : ℤ) (m1 + 1) = m1 + 1 := by
        rw [alg_eq (n - 1) (m1 + 1) (by omega) c2, Nat.add_sub_cancel]
        have := hrel m1; rw [hLm1] at this
        rw [show L (n - 1) m1 = m1 by omega]
        push_cast
        rw [show ((m1 : ℤ) + 1) * (m1 - (m1 + 1)) = -(m1 + 1) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      refine ⟨m1 + 2, by omega, ?_, ?_, ?_⟩
      · show alg n (m1 + 1 + 1) = alg ((n - 1 : ℕ) : ℤ) (m1 + 1 + 1)
        simp only [alg] at hA hB ⊢
        rw [hA, hB]
        push_cast
        rw [Int.emod_eq_of_lt (a := (m1 : ℤ) + 1) (by positivity) (by omega)]
        rw [show ((m1 : ℤ) + 1) - (m1 + 1 + 1) - (m1 + 1) = 0 - (m1 + 1 + 1) - 0 % (m1 + 1 + 1) by
          simp; ring]
      · intro m hm
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact h0
        rcases Nat.lt_or_ge m (m1 + 1) with hlt | hge
        · have := diffm n m hn hmpos (fun j a b => c1 j a (by omega))
            (fun j a b => c2 j a (by omega)) (hal _)
            (by have := hjj (m - 1) (by omega); have := hrel (m - 1); omega)
          intro he; rw [he] at this; simp at this; omega
        · obtain rfl : m = m1 + 1 := by omega
          rw [hA, hB]; intro h; omega
      · rw [show m1 + 2 - 1 = m1 + 1 by omega, hA, hB, haR]
        simp only [Nat.cast_zero]
        rw [max_eq_right (by omega)]

end OMA.P278528

open OMA.P278528 OMA.S_oeis_a278528 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278528.main := fun n hn => final n hn
