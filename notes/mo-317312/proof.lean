import OMAStatements.S_mo_317312

open Filter Topology

namespace OMA.Sol317312
open OMA.S_mo_317312

variable {n : ℕ}

lemma part1 (C : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ C) (hf : ConvexOn ℝ C f) :
    IsLocalMinOn f C x ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ constrainedSubdiff f C x := by
  constructor
  · intro h y hy
    have hm := IsMinOn.of_isLocalMinOn_of_convexOn hx h hf
    simpa using hm hy
  · intro h
    unfold IsLocalMinOn IsMinFilter
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using h y hy

lemma part2 (C : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) (hg : g ∈ constrainedSubdiff f C x)
    (d : EuclideanSpace ℝ (Fin n)) : (0 : EReal) ≤ secondSubderiv f C x g d := by
  unfold secondSubderiv
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  rw [Filter.eventually_inf_principal]
  have h1 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d,
      0 < p.1 := Filter.Eventually.prod_inl self_mem_nhdsWithin _
  filter_upwards [h1] with p hp hC
  have key := hg _ hC
  rw [add_sub_cancel_left, inner_smul_right] at key
  exact EReal.coe_nonneg.mpr (div_nonneg (by linarith) (by positivity))

lemma part3a (C : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : HasQuadraticGrowthOn f C x)
    (d : EuclideanSpace ℝ (Fin n)) (hd : d ≠ 0) : (0 : EReal) < secondSubderiv f C x 0 d := by
  obtain ⟨α, hα, δ, hδ, hg⟩ := h
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  set c : ℝ := α * (‖d‖ / 2) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hle : ((c : ℝ) : EReal) ≤ secondSubderiv f C x 0 d := by
    unfold secondSubderiv
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    rw [Filter.eventually_inf_principal]
    have h1 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d,
        0 < p.1 := Filter.Eventually.prod_inl self_mem_nhdsWithin _
    have hε : 0 < δ / (2 * ‖d‖) := by positivity
    have h2 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d,
        p.1 < δ / (2 * ‖d‖) :=
      Filter.Eventually.prod_inl (nhdsWithin_le_nhds (Iio_mem_nhds hε)) _
    have h3 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d,
        dist p.2 d < ‖d‖ / 2 :=
      Filter.Eventually.prod_inr (Metric.ball_mem_nhds d (by positivity)) _
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 hC
    have hw1 : ‖d‖ / 2 ≤ ‖p.2‖ := by
      have := norm_sub_norm_le d p.2
      rw [dist_eq_norm, ← norm_neg, neg_sub] at hp3
      linarith
    have hw2 : ‖p.2‖ ≤ 2 * ‖d‖ := by
      have := norm_sub_norm_le p.2 d
      rw [dist_eq_norm] at hp3
      linarith
    have hnorm : ‖x + p.1 • p.2 - x‖ < δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp1.le]
      calc p.1 * ‖p.2‖ ≤ p.1 * (2 * ‖d‖) := by gcongr
        _ < δ / (2 * ‖d‖) * (2 * ‖d‖) := by gcongr
        _ = δ := by field_simp
    have key := hg _ hC hnorm
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp1.le] at key
    rw [EReal.coe_le_coe_iff, inner_zero_left, mul_zero, sub_zero, le_div_iff₀ (by positivity)]
    have : c * (p.1 ^ 2 / 2) ≤ α / 2 * (p.1 * ‖p.2‖) ^ 2 := by
      have h4 : (‖d‖ / 2) ^ 2 ≤ ‖p.2‖ ^ 2 := by gcongr
      have e1 : α / 2 * (p.1 * ‖p.2‖) ^ 2 = (α / 2 * p.1 ^ 2) * ‖p.2‖ ^ 2 := by ring
      have e2 : c * (p.1 ^ 2 / 2) = (α / 2 * p.1 ^ 2) * (‖d‖ / 2) ^ 2 := by rw [hc]; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hcpos) hle

lemma part3b (C : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ constrainedSubdiff f C x)
    (h : ∀ d ≠ 0, (0 : EReal) < secondSubderiv f C x 0 d) : HasQuadraticGrowthOn f C x := by
  by_contra hng
  unfold HasQuadraticGrowthOn at hng
  push_neg at hng
  have hk : ∀ k : ℕ, ∃ y ∈ C, ‖y - x‖ < 1 / ((k : ℝ) + 1) ∧
      f y < f x + (1 / ((k : ℝ) + 1) / 2) * ‖y - x‖ ^ 2 := by
    intro k
    obtain ⟨y, hy, h1, h2⟩ := hng (1 / ((k : ℝ) + 1)) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨y, hy, h1, h2⟩
  choose y hyC hyd hyf using hk
  have hfx : ∀ k, f x ≤ f (y k) := fun k => by simpa using h0 (y k) (hyC k)
  have hne : ∀ k, y k ≠ x := by
    intro k hk
    have := hyf k
    rw [hk, sub_self, norm_zero] at this
    simp at this
  set t : ℕ → ℝ := fun k => ‖y k - x‖ with ht
  have htpos : ∀ k, 0 < t k := fun k => norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
  set w : ℕ → EuclideanSpace ℝ (Fin n) := fun k => (t k)⁻¹ • (y k - x) with hw
  have hwS : ∀ k, w k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, hw]
    simp only
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (htpos k).le]
    exact inv_mul_cancel₀ (htpos k).ne'
  obtain ⟨d, hdS, φ, hφ, hlim⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hwS
  have hd : d ≠ 0 := by
    intro h0'
    rw [h0', mem_sphere_zero_iff_norm, norm_zero] at hdS
    norm_num at hdS
  have hpos := h d hd
  obtain ⟨ε, hε0, hεL⟩ := EReal.lt_iff_exists_real_btwn.mp hpos
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hxyw : ∀ k, x + t k • w k = y k := by
    intro k
    simp only [hw, smul_smul, mul_inv_cancel₀ (htpos k).ne', one_smul, add_sub_cancel]
  have hq : ∀ k, (f (x + t k • w k) - f x - t k * inner ℝ (0 : EuclideanSpace ℝ (Fin n)) (w k)) /
      (t k ^ 2 / 2) < 1 / ((k : ℝ) + 1) := by
    intro k
    rw [hxyw, inner_zero_left, mul_zero, sub_zero, div_lt_iff₀ (by have := htpos k; positivity)]
    have := hyf k
    have e : ‖y k - x‖ = t k := rfl
    rw [e] at this
    nlinarith
  set P : ℕ → ℝ × EuclideanSpace ℝ (Fin n) := fun k => (t (φ k), w (φ k)) with hP
  have htlim : Tendsto (fun k => t (φ k)) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall (fun k => htpos (φ k))⟩
    have hb : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun k => (htpos (φ k)).le) (fun k => ?_) (hb.comp hφ.tendsto_atTop)
    simp only [Function.comp]
    exact (hyd (φ k)).le
  have hPlim : Tendsto P atTop ((nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
      Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}) := by
    refine tendsto_inf.mpr ⟨htlim.prodMk hlim, tendsto_principal.mpr ?_⟩
    exact Filter.Eventually.of_forall (fun k => by
      show x + t (φ k) • w (φ k) ∈ C
      rw [hxyw]; exact hyC (φ k))
  have hfreq : ∃ᶠ p in ((nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
      Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}),
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      (((f (x + p.1 • p.2) - f x - p.1 * inner ℝ (0 : EuclideanSpace ℝ (Fin n)) p.2) /
        (p.1 ^ 2 / 2) : ℝ) : EReal)) p ≤ (ε : EReal) := by
    apply hPlim.frequently
    apply Filter.Eventually.frequently
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε0'
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    simp only [hP]
    rw [EReal.coe_le_coe_iff]
    have h1 := hq (φ k)
    have h2 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      have : (N : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
      gcongr
    linarith
  have hL : secondSubderiv f C x 0 d ≤ (ε : EReal) := by
    unfold secondSubderiv
    exact Filter.liminf_le_of_frequently_le' hfreq
  exact absurd (lt_of_lt_of_le hεL hL) (lt_irrefl _)

end OMA.Sol317312

theorem OMA.solution : type_of% @OMA.S_mo_317312.main := by
  intro n C f x hx hf
  refine ⟨OMA.Sol317312.part1 C f x hx hf, fun g hg d => OMA.Sol317312.part2 C f x g hg d, ?_⟩
  constructor
  · intro h
    refine ⟨(OMA.Sol317312.part1 C f x hx hf).mp ?_, fun d hd => OMA.Sol317312.part3a C f x h d hd⟩
    obtain ⟨α, hα, δ, hδ, hg⟩ := h
    unfold IsLocalMinOn IsMinFilter
    filter_upwards [inter_mem_nhdsWithin C (Metric.ball_mem_nhds x hδ)] with y hy
    have hyx : ‖y - x‖ < δ := by rw [← dist_eq_norm]; exact hy.2
    have := hg y hy.1 hyx
    nlinarith [sq_nonneg ‖y - x‖]
  · rintro ⟨h0, h⟩
    exact OMA.Sol317312.part3b C f x h0 h
