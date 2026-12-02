import FormalConjectures.OEIS.«108866»

namespace CCSmall

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_2 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 2 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 2).num.natAbs := by
  have h : OeisA108866.ratExpression 2 = ((3 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_3 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 3 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 3).num.natAbs := by
  have h : OeisA108866.ratExpression 3 = ((6 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_4 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 4 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 4).num.natAbs := by
  have h : OeisA108866.ratExpression 4 = ((61 : ℤ) : ℚ) / ((6 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_5 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 5 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 5).num.natAbs := by
  have h : OeisA108866.ratExpression 5 = ((50 : ℤ) : ℚ) / ((3 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_6 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 6 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 6).num.natAbs := by
  have h : OeisA108866.ratExpression 6 = ((137 : ℤ) : ℚ) / ((5 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_7 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 7 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 7).num.natAbs := by
  have h : OeisA108866.ratExpression 7 = ((686 : ℤ) : ℚ) / ((15 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_8 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 8 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 8).num.natAbs := by
  have h : OeisA108866.ratExpression 8 = ((32663 : ℤ) : ℚ) / ((420 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_9 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 9 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 9).num.natAbs := by
  have h : OeisA108866.ratExpression 9 = ((4714 : ℤ) : ℚ) / ((35 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_10 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 10 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 10).num.natAbs := by
  have h : OeisA108866.ratExpression 10 = ((74689 : ℤ) : ℚ) / ((315 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_11 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 11 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 11).num.natAbs := by
  have h : OeisA108866.ratExpression 11 = ((133342 : ℤ) : ℚ) / ((315 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_12 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 12 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 12).num.natAbs := by
  have h : OeisA108866.ratExpression 12 = ((5299069 : ℤ) : ℚ) / ((6930 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_13 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 13 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 13).num.natAbs := by
  have h : OeisA108866.ratExpression 13 = ((4833062 : ℤ) : ℚ) / ((3465 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_14 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 14 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 14).num.natAbs := by
  have h : OeisA108866.ratExpression 14 = ((115545821 : ℤ) : ℚ) / ((45045 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_15 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 15 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 15).num.natAbs := by
  have h : OeisA108866.ratExpression 15 = ((213948554 : ℤ) : ℚ) / ((45045 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_16 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 16 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 16).num.natAbs := by
  have h : OeisA108866.ratExpression 16 = ((637525199 : ℤ) : ℚ) / ((72072 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_17 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 17 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 17).num.natAbs := by
  have h : OeisA108866.ratExpression 17 = ((149151166 : ℤ) : ℚ) / ((9009 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_18 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 18 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 18).num.natAbs := by
  have h : OeisA108866.ratExpression 18 = ((1588674349 : ℤ) : ℚ) / ((51051 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_19 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 19 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 19).num.natAbs := by
  have h : OeisA108866.ratExpression 19 = ((8992143946 : ℤ) : ℚ) / ((153153 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_20 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 20 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 20).num.natAbs := by
  have h : OeisA108866.ratExpression 20 = ((3234136824109 : ℤ) : ℚ) / ((29099070 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_21 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 21 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 21).num.natAbs := by
  have h : OeisA108866.ratExpression 21 = ((3070048787258 : ℤ) : ℚ) / ((14549535 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_22 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 22 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 22).num.natAbs := by
  have h : OeisA108866.ratExpression 22 = ((5843920343363 : ℤ) : ℚ) / ((14549535 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_23 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 23 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 23).num.natAbs := by
  have h : OeisA108866.ratExpression 23 = ((11150457170318 : ℤ) : ℚ) / ((14549535 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_24 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 24 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 24).num.natAbs := by
  have h : OeisA108866.ratExpression 24 = ((1961561381531581 : ℤ) : ℚ) / ((1338557220 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_25 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 25 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 25).num.natAbs := by
  have h : OeisA108866.ratExpression 25 = ((187907123732870 : ℤ) : ℚ) / ((66927861 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_26 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 26 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 26).num.natAbs := by
  have h : OeisA108866.ratExpression 26 = ((9016382638527647 : ℤ) : ℚ) / ((1673196525 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_27 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 27 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 27).num.natAbs := by
  have h : OeisA108866.ratExpression 27 = ((5777962561135174 : ℤ) : ℚ) / ((557732175 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_28 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 28 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 28).num.natAbs := by
  have h : OeisA108866.ratExpression 28 = ((200248741591132607 : ℤ) : ℚ) / ((10039179150 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_29 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 29 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 29).num.natAbs := by
  have h : OeisA108866.ratExpression 29 = ((193050978842272666 : ℤ) : ℚ) / ((5019589575 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_30 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 30 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 30).num.natAbs := by
  have h : OeisA108866.ratExpression 30 = ((10808563543886035259 : ℤ) : ℚ) / ((145568097675 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_31 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 31 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 31).num.natAbs := by
  have h : OeisA108866.ratExpression 31 = ((20892599332183901654 : ℤ) : ℚ) / ((145568097675 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_32 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 32 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 32).num.natAbs := by
  have h : OeisA108866.ratExpression 32 = ((20053487661162192188459 : ℤ) : ℚ) / ((72201776446800 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_33 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 33 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 33).num.natAbs := by
  have h : OeisA108866.ratExpression 33 = ((2427980359710384698774 : ℤ) : ℚ) / ((4512611027925 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_34 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 34 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 34).num.natAbs := by
  have h : OeisA108866.ratExpression 34 = ((4708158804954524773499 : ℤ) : ℚ) / ((4512611027925 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_35 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 35 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 35).num.natAbs := by
  have h : OeisA108866.ratExpression 35 = ((9138219784277953048754 : ℤ) : ℚ) / ((4512611027925 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_36 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 36 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 36).num.natAbs := by
  have h : OeisA108866.ratExpression 36 = ((35504454488131847616403 : ℤ) : ℚ) / ((9025222055850 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_37 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 37 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 37).num.natAbs := by
  have h : OeisA108866.ratExpression 37 = ((34514620138781298627614 : ℤ) : ℚ) / ((4512611027925 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_38 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 38 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 38).num.natAbs := by
  have h : OeisA108866.ratExpression 38 = ((2484815464759149355334093 : ℤ) : ℚ) / ((166966608033225 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_39 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 39 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 39).num.natAbs := by
  have h : OeisA108866.ratExpression 39 = ((4838427349154869266530018 : ℤ) : ℚ) / ((166966608033225 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_40 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 40 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 40).num.natAbs := by
  have h : OeisA108866.ratExpression 40 = ((37711882094905191069221387 : ℤ) : ℚ) / ((667866432132900 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_41 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 41 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 41).num.natAbs := by
  have h : OeisA108866.ratExpression 41 = ((18383176718011797855405758 : ℤ) : ℚ) / ((166966608033225 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_42 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 42 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 42).num.natAbs := by
  have h : OeisA108866.ratExpression 42 = ((1470553179371519442222034003 : ℤ) : ℚ) / ((6845630929362225 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_43 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 43 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 43).num.natAbs := by
  have h : OeisA108866.ratExpression 43 = ((2870897515426744080562185178 : ℤ) : ℚ) / ((6845630929362225 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_44 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 44 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 44).num.natAbs := by
  have h : OeisA108866.ratExpression 44 = ((482282338814527553171764739183 : ℤ) : ℚ) / ((588724259925151350 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_45 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 45 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 45).num.natAbs := by
  have h : OeisA108866.ratExpression 45 = ((471295540728694859614403232754 : ℤ) : ℚ) / ((294362129962575675 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_46 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 46 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 46).num.natAbs := by
  have h : OeisA108866.ratExpression 46 = ((921597571574972768204285328259 : ℤ) : ℚ) / ((294362129962575675 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_47 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 47 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 47).num.natAbs := by
  have h : OeisA108866.ratExpression 47 = ((1803039844720878177206412266134 : ℤ) : ℚ) / ((294362129962575675 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_48 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 48 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 48).num.natAbs := by
  have h : OeisA108866.ratExpression 48 = ((1326978308741485108404682667585209 : ℤ) : ℚ) / ((110680160865928453800 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_49 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 49 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 49).num.natAbs := by
  have h : OeisA108866.ratExpression 49 = ((46402816520579634557697354319514 : ℤ) : ℚ) / ((1976431444034436675 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_50 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 50 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 50).num.natAbs := by
  have h : OeisA108866.ratExpression 50 = ((4454496708653223152983083327492149 : ℤ) : ℚ) / ((96845140757687397075 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_51 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 51 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 51).num.natAbs := by
  have h : OeisA108866.ratExpression 51 = ((8730494157956793779133498048145982 : ℤ) : ℚ) / ((96845140757687397075 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_52 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 52 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 52).num.natAbs := by
  have h : OeisA108866.ratExpression 52 = ((34236055232412210632020061406134689 : ℤ) : ℚ) / ((193690281515374794150 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_53 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 53 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 53).num.natAbs := by
  have h : OeisA108866.ratExpression 53 = ((33576583836167018447411449341714482 : ℤ) : ℚ) / ((96845140757687397075 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_54 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 54 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 54).num.natAbs := by
  have h : OeisA108866.ratExpression 54 = ((1163952788783027262762745865434579457 : ℤ) : ℚ) / ((1710930820052477348325 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_55 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 55 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 55).num.natAbs := by
  have h : OeisA108866.ratExpression 55 = ((6854191778848733049104044610637478766 : ℤ) : ℚ) / ((5132792460157432044975 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_56 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 56 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 56).num.natAbs := by
  have h : OeisA108866.ratExpression 56 = ((53835101070749334946143244244502791399 : ℤ) : ℚ) / ((20531169840629728179900 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_57 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 57 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 57).num.natAbs := by
  have h : OeisA108866.ratExpression 57 = ((26436202473826338592717878811766326706 : ℤ) : ℚ) / ((5132792460157432044975 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_58 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 58 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 58).num.natAbs := by
  have h : OeisA108866.ratExpression 58 = ((51943559396237486065445907635262864581 : ℤ) : ℚ) / ((5132792460157432044975 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_59 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 59 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 59).num.natAbs := by
  have h : OeisA108866.ratExpression 59 = ((102093617074198386178212826700737304006 : ℤ) : ℚ) / ((5132792460157432044975 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_60 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 60 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 60).num.natAbs := by
  have h : OeisA108866.ratExpression 60 = ((23685203533220869121511237548240694342053 : ℤ) : ℚ) / ((605669510298576981307050 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_61 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 61 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 61).num.natAbs := by
  have h : OeisA108866.ratExpression 61 = ((23289969030674821005648909952003977274894 : ℤ) : ℚ) / ((302834755149288490653525 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_62 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 62 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 62).num.natAbs := by
  have h : OeisA108866.ratExpression 62 = ((2794741452470634467187648256295384210848609 : ℤ) : ℚ) / ((18472920064106597929865025 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_63 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 63 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 63).num.natAbs := by
  have h : OeisA108866.ratExpression 63 = ((5499227394666417448837244931379537372274434 : ℤ) : ℚ) / ((18472920064106597929865025 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_64 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 64 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 64).num.natAbs := by
  have h : OeisA108866.ratExpression 64 = ((346357890987659686206413748640616117415555263 : ℤ) : ℚ) / ((591133442051411133755680800 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_65 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 65 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 65).num.natAbs := by
  have h : OeisA108866.ratExpression 65 = ((21308768053877246907394922541700683630567934 : ℤ) : ℚ) / ((18472920064106597929865025 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_66 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 66 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 66).num.natAbs := by
  have h : OeisA108866.ratExpression 66 = ((41961206157917771494473678853897854566470879 : ℤ) : ℚ) / ((18472920064106597929865025 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_67 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 67 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 67).num.natAbs := by
  have h : OeisA108866.ratExpression 67 = ((82649591676325969188411273235773176117667754 : ℤ) : ℚ) / ((18472920064106597929865025 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_68 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 68 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 68).num.natAbs := by
  have h : OeisA108866.ratExpression 68 = ((21819172495929703368192218170929942291924406061 : ℤ) : ℚ) / ((2475371288590284122601913350 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_69 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 69 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 69).num.natAbs := by
  have h : OeisA108866.ratExpression 69 = ((21498001470697280637606686255574599056025994418 : ℤ) : ℚ) / ((1237685644295142061300956675 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_70 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 70 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 70).num.natAbs := by
  have h : OeisA108866.ratExpression 70 = ((42372305766941212003098439389623747495211485023 : ℤ) : ℚ) / ((1237685644295142061300956675 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_71 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 71 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 71).num.natAbs := by
  have h : OeisA108866.ratExpression 71 = ((83532905787703893568856313351897518423402439478 : ℤ) : ℚ) / ((1237685644295142061300956675 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_72 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 72 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 72).num.natAbs := by
  have h : OeisA108866.ratExpression 72 = ((46777854655337314414997878502575651259551576033427 : ℤ) : ℚ) / ((351502722979820345409471695700 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_73 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 73 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 73).num.natAbs := by
  have h : OeisA108866.ratExpression 73 = ((23063810770939242454323910291828540769993362838438 : ℤ) : ℚ) / ((87875680744955086352367923925 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_74 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 74 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 74).num.natAbs := by
  have h : OeisA108866.ratExpression 74 = ((3321151449353215669698377991666348492786886751939399 : ℤ) : ℚ) / ((6414924694381721303722858446525 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_75 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 75 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 75).num.natAbs := by
  have h : OeisA108866.ratExpression 75 = ((6552471488487193584882967829630670279866601569267666 : ℤ) : ℚ) / ((6414924694381721303722858446525 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_76 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 76 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 76).num.natAbs := by
  have h : OeisA108866.ratExpression 76 = ((5172030731553281051204178184518692333589338038376861 : ℤ) : ℚ) / ((2565969877752688521489143378610 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_77 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 77 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 77).num.natAbs := by
  have h : OeisA108866.ratExpression 77 = ((5103927084582337602369300590175532965287720656550278 : ℤ) : ℚ) / ((1282984938876344260744571689305 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_78 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 78 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 78).num.natAbs := by
  have h : OeisA108866.ratExpression 78 = ((10075188683249995933422512596301863668765430236116353 : ℤ) : ℚ) / ((1282984938876344260744571689305 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_79 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 79 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 79).num.natAbs := by
  have h : OeisA108866.ratExpression 79 = ((1530142858197569988690048232046773399256538147157786 : ℤ) : ℚ) / ((98691149144334173903428591485 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_80 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 80 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 80).num.natAbs := by
  have h : OeisA108866.ratExpression 80 = ((1909601485488252252419799417749698426083875811732478793 : ℤ) : ℚ) / ((62372806259219197906966869818520 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_81 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 81 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 81).num.natAbs := by
  have h : OeisA108866.ratExpression 81 = ((157142958941219401016889907846867787250606644007916094 : ℤ) : ℚ) / ((2598866927467466579456952909105 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_82 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 82 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 82).num.natAbs := by
  have h : OeisA108866.ratExpression 82 = ((2793629848676908296324236858676382291939463582955240431 : ℤ) : ℚ) / ((23389802347207199215112576181945 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_83 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 83 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 83).num.natAbs := by
  have h : OeisA108866.ratExpression 83 = ((5519079099107909798688638548512296246289855298505075066 : ℤ) : ℚ) / ((23389802347207199215112576181945 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_84 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 84 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 84).num.natAbs := by
  have h : OeisA108866.ratExpression 84 = ((1810244267890921090857950342734913838800040976799934264881 : ℤ) : ℚ) / ((3882707189636395069708687646202870 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_85 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 85 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 85).num.natAbs := by
  have h : OeisA108866.ratExpression 85 = ((1788680716826362632477839322213819258819284201847221728738 : ℤ) : ℚ) / ((1941353594818197534854343823101435 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_86 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 86 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 86).num.natAbs := by
  have h : OeisA108866.ratExpression 86 = ((707050001713536142305583923970938494874524653341671070851 : ℤ) : ℚ) / ((388270718963639506970868764620287 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_87 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 87 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 87).num.natAbs := by
  have h : OeisA108866.ratExpression 87 = ((1397647514769873405746075443851444552041107322953930990286 : ℤ) : ℚ) / ((388270718963639506970868764620287 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_88 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 88 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 88).num.natAbs := by
  have h : OeisA108866.ratExpression 88 = ((11052588571434161070195461977681901589696737702886540552611 : ℤ) : ℚ) / ((1553082875854558027883475058481148 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_89 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 89 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 89).num.natAbs := by
  have h : OeisA108866.ratExpression 89 = ((5463461014135005072911686268478028610914626978446889796562 : ℤ) : ℚ) / ((388270718963639506970868764620287 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_90 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 90 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 90).num.natAbs := by
  have h : OeisA108866.ratExpression 90 = ((4807816392887952560032245206240809837476148455995551717448657 : ℤ) : ℚ) / ((172780469938819580602036600256027715 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_91 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 91 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 91).num.natAbs := by
  have h : OeisA108866.ratExpression 91 = ((123613573605774462489787482968891932263020322226610138522782262 : ℤ) : ℚ) / ((2246146109204654547826475803328360295 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_92 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 92 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 92).num.natAbs := by
  have h : OeisA108866.ratExpression 92 = ((489017947443680586199249525553481967330180395251512004774359759 : ℤ) : ℚ) / ((4492292218409309095652951606656720590 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_93 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 93 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 93).num.natAbs := by
  have h : OeisA108866.ratExpression 93 = ((483699872876207097747044757234744457042687397807837239895161562 : ℤ) : ℚ) / ((2246146109204654547826475803328360295 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_94 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 94 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 94).num.natAbs := by
  have h : OeisA108866.ratExpression 94 = ((956992503117826519708960916480907135118731769892097653414822327 : ℤ) : ℚ) / ((2246146109204654547826475803328360295 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_95 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 95 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 95).num.natAbs := by
  have h : OeisA108866.ratExpression 95 = ((1893613708227557586328331842146483612868635726566960231140353038 : ℤ) : ℚ) / ((2246146109204654547826475803328360295 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_96 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 96 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 96).num.natAbs := by
  have h : OeisA108866.ratExpression 96 = ((11991498165356481031506677757415788806962742759568422244213030103 : ℤ) : ℚ) / ((7187667549454894553044722570650752944 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_97 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 97 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 97).num.natAbs := by
  have h : OeisA108866.ratExpression 97 = ((1483316177482610590892592002627712975454915325621369732773605706 : ℤ) : ℚ) / ((449229221840930909565295160665672059 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_98 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 98 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 98).num.natAbs := by
  have h : OeisA108866.ratExpression 98 = ((284795373788648684931234535765161025814980006335325543076376179317 : ℤ) : ℚ) / ((43575234518570298227833630584570189723 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_99 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 99 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 99).num.natAbs := by
  have h : OeisA108866.ratExpression 99 = ((563776041427797671723881099967308241410942090507549613344261797166 : ℤ) : ℚ) / ((43575234518570298227833630584570189723 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_100 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 100 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 100).num.natAbs := by
  have h : OeisA108866.ratExpression 100 = ((55807888167665633278666064854377537277930997835357906525912857241701 : ℤ) : ℚ) / ((2178761725928514911391681529228509486150 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_101 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 101 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 101).num.natAbs := by
  have h : OeisA108866.ratExpression 101 = ((55249573882125638117028091690566890351512489213583114719380388646962 : ℤ) : ℚ) / ((1089380862964257455695840764614254743075 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_102 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 102 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 102).num.natAbs := by
  have h : OeisA108866.ratExpression 102 = ((11049869110572828114407431369486846286702989341276081670175084149157387 : ℤ) : ℚ) / ((110027467159390003025279917226039729050575 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_103 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 103 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 103).num.natAbs := by
  have h : OeisA108866.ratExpression 103 = ((21882986375519821197668297371262324282457469842423697460260564885462862 : ℤ) : ℚ) / ((110027467159390003025279917226039729050575 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_104 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 104 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 104).num.natAbs := by
  have h : OeisA108866.ratExpression 104 = ((17856447391623600919617379087178226363764078143992998553042381944935576019 : ℤ) : ℚ) / ((45331316469668681246415325897128368368836900 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_105 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 105 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 105).num.natAbs := by
  have h : OeisA108866.ratExpression 105 = ((8842341983670572596392517244664494813012601258048490503613513115430618686 : ℤ) : ℚ) / ((11332829117417170311603831474282092092209225 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_106 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 106 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 106).num.natAbs := by
  have h : OeisA108866.ratExpression 106 = ((17516194139430772567737009879595502422639025261578024587184456303859678651 : ℤ) : ℚ) / ((11332829117417170311603831474282092092209225 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_107 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 107 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 107).num.natAbs := by
  have h : OeisA108866.ratExpression 107 = ((34701770373273411763298060707683104248255313557497700094998413037216494026 : ℤ) : ℚ) / ((11332829117417170311603831474282092092209225 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_108 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 108 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 108).num.natAbs := by
  have h : OeisA108866.ratExpression 108 = ((14713499685853264789567209840732145114860889056980241232284996443561634068039 : ℤ) : ℚ) / ((2425225431127274446683219935496367707732774150 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_109 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 109 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 109).num.natAbs := by
  have h : OeisA108866.ratExpression 109 = ((14577214514532664547076392844431207824804515817485926476439115477613545694882 : ℤ) : ℚ) / ((1212612715563637223341609967748183853866387075 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_110 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 110 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 110).num.natAbs := by
  have h : OeisA108866.ratExpression 110 = ((3148668032326810762929337971421508396114652849414433280620548332226043179467023 : ℤ) : ℚ) / ((132174785996436457344235486484552040071436191175 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_111 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 111 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 111).num.natAbs := by
  have h : OeisA108866.ratExpression 111 = ((6240067699474604204420891604784314531782566385641906249468112459410680243414958 : ℤ) : ℚ) / ((132174785996436457344235486484552040071436191175 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_112 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 112 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 112).num.natAbs := by
  have h : OeisA108866.ratExpression 112 = ((98941307746283272493304626167313299089506861530713501626193216639656355380552639 : ℤ) : ℚ) / ((1057398287971491658753883891876416320571489529400 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_113 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 113 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 113).num.natAbs := by
  have h : OeisA108866.ratExpression 113 = ((24514401983450190371594492547136161651534427929426857348092631792973479618573458 : ℤ) : ℚ) / ((132174785996436457344235486484552040071436191175 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_114 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 114 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 114).num.natAbs := by
  have h : OeisA108866.ratExpression 114 = ((5491209952202487170700953603318995187407055633885837429921265214626340895183202929 : ℤ) : ℚ) / ((14935750817597319679898609972754380528072289602775 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_115 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 115 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 115).num.natAbs := by
  have h : OeisA108866.ratExpression 115 = ((10886051833946455607101448521339124175859292637926447367349631888806786984990819814 : ℤ) : ℚ) / ((14935750817597319679898609972754380528072289602775 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_116 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 116 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 116).num.natAbs := by
  have h : OeisA108866.ratExpression 116 = ((43165442164463820530963480338275311577230745049388591331915493187878550445012724093 : ℤ) : ℚ) / ((29871501635194639359797219945508761056144579205550 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_117 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 117 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 117).num.natAbs := by
  have h : OeisA108866.ratExpression 117 = ((42793210531823581041073429590413376591157416136633393769021603963328881799316153034 : ℤ) : ℚ) / ((14935750817597319679898609972754380528072289602775 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_118 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 118 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 118).num.natAbs := by
  have h : OeisA108866.ratExpression 118 = ((84854689609827402748602712002095738180438130498665264837049918330202860543642183659 : ℤ) : ℚ) / ((14935750817597319679898609972754380528072289602775 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_119 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 119 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 119).num.natAbs := by
  have h : OeisA108866.ratExpression 119 = ((168270732151078679412274230062238909061217735110479317635900663499860630191196332734 : ℤ) : ℚ) / ((14935750817597319679898609972754380528072289602775 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_120 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 120 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 120).num.natAbs := by
  have h : OeisA108866.ratExpression 120 = ((1334850199431574845847557630192758125223879949837636684858686755410814443578036117831 : ℤ) : ℚ) / ((59743003270389278719594439891017522112289158411100 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_121 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 121 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 121).num.natAbs := by
  have h : OeisA108866.ratExpression 121 = ((60169237252021597880387874462779175527054692849238150038882935484296385195678784614 : ℤ) : ℚ) / ((1357795528872483607263509997523125502552026327525 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_122 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 122 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 122).num.natAbs := by
  have h : OeisA108866.ratExpression 122 = ((14440582604969886861739786392994798971920851920706479370527334735651551547831455461119 : ℤ) : ℚ) / ((164293258993570516478884709700298185808795185630525 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_123 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 123 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 123).num.natAbs := by
  have h : OeisA108866.ratExpression 123 = ((28644367930042787174292113825934949954727252465183167071528090627188535918557703254194 : ℤ) : ℚ) / ((164293258993570516478884709700298185808795185630525 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_124 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 124 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 124).num.natAbs := by
  have h : OeisA108866.ratExpression 124 = ((113645690536987727201614430047084047357319977588713984028964939200082345605920212642013 : ℤ) : ℚ) / ((328586517987141032957769419400596371617590371261050 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_125 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 125 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 125).num.natAbs := by
  have h : OeisA108866.ratExpression 125 = ((4509157772319231969240527031983778317876839753597647811128586913450881279981029024814 : ℤ) : ℚ) / ((6571730359742820659155388388011927432351807425221 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_126 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 126 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 126).num.natAbs := by
  have h : OeisA108866.ratExpression 126 = ((1118268719947512484549966283522301994776770849000966621236976099955937999843680748936817 : ℤ) : ℚ) / ((821466294967852582394423548501490929043975928152625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_127 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 127 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 127).num.natAbs := by
  have h : OeisA108866.ratExpression 127 = ((2218782480567334052073705668877664874072932691016855467549916869713708312381115418457442 : ℤ) : ℚ) / ((821466294967852582394423548501490929043975928152625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_128 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 128 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 128).num.natAbs := by
  have h : OeisA108866.ratExpression 128 = ((35784450447088393237845472223034307976631756757016765417581538959010001781260167454183713201 : ℤ) : ℚ) / ((6676878045498705789701874602220118271269436344024536000 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_129 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 129 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 129).num.natAbs := by
  have h : OeisA108866.ratExpression 129 = ((1109525416376441479615456202597985415008252467620838604079803560249593092989182295292289634 : ℤ) : ℚ) / ((104326219460917277964091790659689347988584942875383375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_130 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 130 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 130).num.natAbs := by
  have h : OeisA108866.ratExpression 130 = ((2201844582224878529621018820837779130710796502127463269655322811829766607483333272176266609 : ℤ) : ℚ) / ((104326219460917277964091790659689347988584942875383375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_131 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 131 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 131).num.natAbs := by
  have h : OeisA108866.ratExpression 131 = ((4369806285435516949479387376122865894700566113340819593204532573304373534287479207144873334 : ℤ) : ℚ) / ((104326219460917277964091790659689347988584942875383375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_132 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 132 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 132).num.natAbs := by
  have h : OeisA108866.ratExpression 132 = ((2272295028262825620254189273672899166133618938870876127782046106012314106594330926977563864883 : ℤ) : ℚ) / ((27333469498760326826592049152838609173009255033350444250 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_133 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 133 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 133).num.natAbs := by
  have h : OeisA108866.ratExpression 133 = ((2255076560411044867967379231640881882520291508789103683130914811193747025217859085571015494254 : ℤ) : ℚ) / ((13666734749380163413296024576419304586504627516675222125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_134 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 134 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 134).num.natAbs := by
  have h : OeisA108866.ratExpression 134 = ((4476234219443747311142869546700426596360784149381686236334692062436936060874729500986742614129 : ℤ) : ℚ) / ((13666734749380163413296024576419304586504627516675222125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_135 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 135 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 135).num.natAbs := by
  have h : OeisA108866.ratExpression 135 = ((8885643498116075124261620690670485731984871709606214117352687665074210501137712489726854202154 : ℤ) : ℚ) / ((13666734749380163413296024576419304586504627516675222125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_136 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 136 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 136).num.natAbs := by
  have h : OeisA108866.ratExpression 136 = ((70558471205450433130636565376561824299071940831617081126926680009372630972335521832618343374691 : ℤ) : ℚ) / ((54666938997520653653184098305677218346018510066700888500 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_137 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 137 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 137).num.natAbs := by
  have h : OeisA108866.ratExpression 137 = ((35019771162552805502251299137891054127592851394606283270238385740548796417928572361619225742454 : ℤ) : ℚ) / ((13666734749380163413296024576419304586504627516675222125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_138 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 138 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 138).num.natAbs := by
  have h : OeisA108866.ratExpression 138 = ((9525362249794064956917488991034624775675436577155175866397752138339297475552647714913827433771823 : ℤ) : ℚ) / ((1872342660665082387621555366969444728351133969784505431125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_139 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 139 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 139).num.natAbs := by
  have h : OeisA108866.ratExpression 139 = ((18912645658029426442227566966024695994480325575935302757009008754176396816754392920542543889877698 : ℤ) : ℚ) / ((1872342660665082387621555366969444728351133969784505431125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_140 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 140 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 140).num.natAbs := by
  have h : OeisA108866.ratExpression 140 = ((10439764142375478244015721232405813086994937894280093312426036115912689437940799672722148041893540819 : ℤ) : ℚ) / ((520511259664892903758792392017505634481615243600092509852750 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_141 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 141 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 141).num.natAbs := by
  have h : OeisA108866.ratExpression 141 = ((10365178602549878675417109312792499905725249301837763016578083289103951027132756677540512166575811322 : ℤ) : ℚ) / ((260255629832446451879396196008752817240807621800046254926375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_142 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 142 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 142).num.natAbs := by
  have h : OeisA108866.ratExpression 142 = ((20583302700043705112469279259540847287050841247474735502736954597513356901041253218583718263189940447 : ℤ) : ℚ) / ((260255629832446451879396196008752817240807621800046254926375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_143 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 143 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 143).num.natAbs := by
  have h : OeisA108866.ratExpression 143 = ((40876640068492982791649812580355746981431737113512036217893018738913430551912405059475823920968715822 : ℤ) : ℚ) / ((260255629832446451879396196008752817240807621800046254926375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_144 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 144 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 144).num.natAbs := by
  have h : OeisA108866.ratExpression 144 = ((649451703179971274346844752295793826551061464352288644242459368338649898419293180113400741982312037201 : ℤ) : ℚ) / ((2082045038659571615035169568070022537926460974400370039411000 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_145 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 145 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 145).num.natAbs := by
  have h : OeisA108866.ratExpression 145 = ((161235179964758387448467766861154384354647320453178897977721512942026194975987739461764375716189522322 : ℤ) : ℚ) / ((260255629832446451879396196008752817240807621800046254926375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_146 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 146 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 146).num.natAbs := by
  have h : OeisA108866.ratExpression 146 = ((320245987838086974194923452607813598398289408432711958485419593730566457162546985160186802848611354897 : ℤ) : ℚ) / ((260255629832446451879396196008752817240807621800046254926375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_147 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 147 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 147).num.natAbs := by
  have h : OeisA108866.ratExpression 147 = ((636104191232726071677678964431109452144843760040938717885696428576799749916170476016647964886294798022 : ℤ) : ℚ) / ((260255629832446451879396196008752817240807621800046254926375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_148 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 148 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 148).num.natAbs := by
  have h : OeisA108866.ratExpression 148 = ((2527104487844153422543602800160178107012484538584975664937414657159541649710327544401808703502839637669 : ℤ) : ℚ) / ((520511259664892903758792392017505634481615243600092509852750 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_149 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 149 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 149).num.natAbs := by
  have h : OeisA108866.ratExpression 149 = ((2510026227788169257042675500429739805204054072882378571002258378268593221970862520549120623089152636522 : ℤ) : ℚ) / ((260255629832446451879396196008752817240807621800046254926375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_150 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 150 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 150).num.natAbs := by
  have h : OeisA108866.ratExpression 150 = ((742966826817918827414814328255532515487978988209279629591072653914366280549045903706101294808338336716743 : ℤ) : ℚ) / ((38778088845034521330030033205304169768880335648206891984029875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_151 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 151 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 151).num.natAbs := by
  have h : OeisA108866.ratExpression 151 = ((1476025606044703479299825610424078113857333156450455691967175442938118484531288248769499996211377751965558 : ℤ) : ℚ) / ((38778088845034521330030033205304169768880335648206891984029875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_152 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 152 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 152).num.natAbs := by
  have h : OeisA108866.ratExpression 152 = ((1771228583164154419793417944734301506476126299655431041538062636530210068306954215472115982829243323057955657 : ℤ) : ℚ) / ((23421965662400850883338140056003718540403722731516962758354044500 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_153 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 153 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 153).num.natAbs := by
  have h : OeisA108866.ratExpression 153 = ((879786837951820744755678466437823956708434042626491581672949325313754189763555940517251003850148409945426758 : ℤ) : ℚ) / ((5855491415600212720834535014000929635100930682879240689588511125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_154 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 154 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 154).num.natAbs := by
  have h : OeisA108866.ratExpression 154 = ((1748071161336232009567633907722239966496467517431611060934952935257522632097416161398712361647728758082303383 : ℤ) : ℚ) / ((5855491415600212720834535014000929635100930682879240689588511125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_155 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 155 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 155).num.natAbs := by
  have h : OeisA108866.ratExpression 155 = ((3473436139416223426097196978145466618204301777043867578437310006584789193601025687215593125183245648189381858 : ℤ) : ℚ) / ((5855491415600212720834535014000929635100930682879240689588511125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_156 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 156 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 156).num.natAbs := by
  have h : OeisA108866.ratExpression 156 = ((13804092063509335815324708723357603262426919201263670855176599944169478487227773565219441594785892330092467741 : ℤ) : ℚ) / ((11710982831200425441669070028001859270201861365758481379177022250 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_157 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 157 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 157).num.natAbs := by
  have h : OeisA108866.ratExpression 157 = ((13715589257293487514339609799018932357702996167252026063779296898357376293054818085924862681074019160487604558 : ℤ) : ℚ) / ((5855491415600212720834535014000929635100930682879240689588511125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_158 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 158 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 158).num.natAbs := by
  have h : OeisA108866.ratExpression 158 = ((4279259247145791014244833539395300003921909472063823135426685295544413183657791468831519855268563310148355522481 : ℤ) : ℚ) / ((919312152249233397171021997198145952710846117212040788265396246625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_159 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 159 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 159).num.natAbs := by
  have h : OeisA108866.ratExpression 159 = ((8504341686549724711980372389080756161839911656481740170745165635020962181853322471511612357426332741455984751106 : ℤ) : ℚ) / ((919312152249233397171021997198145952710846117212040788265396246625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_160 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 160 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 160).num.natAbs := by
  have h : OeisA108866.ratExpression 160 = ((270427088557840686979676093645289604411231055968196433450000091078263115646654042775544148129260269602888217701971 : ℤ) : ℚ) / ((14708994435987734354736351955170335243373537875392652612246339946000 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_161 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 161 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 161).num.natAbs := by
  have h : OeisA108866.ratExpression 161 = ((33592080807914122636601201246619110315676160807265445900648048019701040620798156176811082043241662206241986478206 : ℤ) : ℚ) / ((919312152249233397171021997198145952710846117212040788265396246625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_162 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 162 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 162).num.natAbs := by
  have h : OeisA108866.ratExpression 162 = ((22255600727991546359360082343111514617307071665342615287973936611259327511066588264296737657092458404641082362277 : ℤ) : ℚ) / ((306437384083077799057007332399381984236948705737346929421798748875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_163 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 163 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 163).num.natAbs := by
  have h : OeisA108866.ratExpression 163 = ((132709193140070389550713442327492828917831629457126042781590341213003642499814906919910564912849728211665158881706 : ℤ) : ℚ) / ((919312152249233397171021997198145952710846117212040788265396246625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_164 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 164 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 164).num.natAbs := by
  have h : OeisA108866.ratExpression 164 = ((85995474654211922464444566732342356761753935637582042708843578483330727144216698004890838109256850061023545032481781 : ℤ) : ℚ) / ((299695761633250087477753171086595580583735834211125296974519176399750 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_165 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 165 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 165).num.natAbs := by
  have h : OeisA108866.ratExpression 165 = ((85471031516500094427552983145001905069753908468898090464361016891786198200546491945776514495768687733174030708510578 : ℤ) : ℚ) / ((149847880816625043738876585543297790291867917105562648487259588199875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_166 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 166 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 166).num.natAbs := by
  have h : OeisA108866.ratExpression 166 = ((169905893459271564032728470657135277403063489279351891475153384577726079178560661368587857243733014849941351752141103 : ℤ) : ℚ) / ((149847880816625043738876585543297790291867917105562648487259588199875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_167 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 167 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 167).num.natAbs := by
  have h : OeisA108866.ratExpression 167 = ((337764421393404066481340817088442340963894512207918718470981659452287138897277164376041631309593481450553206644575478 : ℤ) : ℚ) / ((149847880816625043738876585543297790291867917105562648487259588199875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_168 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 168 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 168).num.natAbs := by
  have h : OeisA108866.ratExpression 168 = ((448550751850556838351885652939971040699501362652737327102109928844338306590309104615645904259665539718991366950273539679 : ℤ) : ℚ) / ((100098384385505529217569559142922923914967768626515849189489404917516500 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_169 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 169 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 169).num.natAbs := by
  have h : OeisA108866.ratExpression 169 = ((17149246794677338126319785050161432522597177135137620443476554695086858328156077187746540856581413321536547475651783102 : ℤ) : ℚ) / ((1924968930490490946491722291210056229133995550509920176720950094567625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_170 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 170 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 170).num.natAbs := by
  have h : OeisA108866.ratExpression 170 = ((5762141970051777328772116449246477157185944732540017838799476248723544183050202620985243489466350707678574031467795622163 : ℤ) : ℚ) / ((325319749252892969957101067214499502723645248036176509865840565981928625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_171 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 171 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 171).num.natAbs := by
  have h : OeisA108866.ratExpression 171 = ((11456484361838002141896003839664759734348444211362230649542602199047778808404124007767564883758405438397376079235663077338 : ℤ) : ℚ) / ((325319749252892969957101067214499502723645248036176509865840565981928625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_172 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 172 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 172).num.natAbs := by
  have h : OeisA108866.ratExpression 172 = ((45557911723570061098773048231923154833691944489668609873788414719441522659467265971519003266862410226031065242741098984301 : ℤ) : ℚ) / ((650639498505785939914202134428999005447290496072353019731681131963857250 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_173 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 173 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 173).num.natAbs := by
  have h : OeisA108866.ratExpression 173 = ((45293003237402243105321431486170278473372848796940626041067162627395817968644179692868859357739442379578498022846507994838 : ℤ) : ℚ) / ((325319749252892969957101067214499502723645248036176509865840565981928625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_174 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 174 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 174).num.natAbs := by
  have h : OeisA108866.ratExpression 174 = ((15580780639436651903043318482543966381879627995066016626917146044554918081187609600965093269462766016542175174089632663899349 : ℤ) : ℚ) / ((56280316620750483802578484628108413971190627910258536206790417914873652125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_175 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 175 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 175).num.natAbs := by
  have h : OeisA108866.ratExpression 175 = ((30982447471547453150736480601011994128640608299705789971696463522937265490705722350936670838351812759776821314125584580380954 : ℤ) : ℚ) / ((56280316620750483802578484628108413971190627910258536206790417914873652125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_176 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 176 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 176).num.natAbs := by
  have h : OeisA108866.ratExpression 176 = ((492886097555960554146464878510996394454867734880551804774579178813973862421587949345973626779326689929553929361553609982153737 : ℤ) : ℚ) / ((450242532966003870420627877024867311769525023282068289654323343318989217000 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_177 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 177 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 177).num.natAbs := by
  have h : OeisA108866.ratExpression 177 = ((122521308988153605276134174689171834181054434166553954915452174318999475033160751712747046348455353941668152919836454259599014 : ℤ) : ℚ) / ((56280316620750483802578484628108413971190627910258536206790417914873652125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_178 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 178 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 178).num.natAbs := by
  have h : OeisA108866.ratExpression 178 = ((243658014409249794864732078991729355784792481506417340747765537928077247477174228300467466696935827011259473349130846619962139 : ℤ) : ℚ) / ((56280316620750483802578484628108413971190627910258536206790417914873652125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_179 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 179 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 179).num.natAbs := by
  have h : OeisA108866.ratExpression 179 = ((484577942509307021085630704308547666907310609176760163963765811620139530392122137795728164119123767891368708265192470979828514 : ℤ) : ℚ) / ((56280316620750483802578484628108413971190627910258536206790417914873652125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_180 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 180 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 180).num.natAbs := by
  have h : OeisA108866.ratExpression 180 = ((345019246001752659889629411115263964901186160944956903112515984774199258614436211609952059854740606760515578427987862771040770237 : ℤ) : ℚ) / ((20148353350228673201323097496862812201686244791872555962030969613524767460750 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_181 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 181 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 181).num.natAbs := by
  have h : OeisA108866.ratExpression 181 = ((343102228884941160560147586304066800277700336355029929977885740389647875564028932815622480884567487027023511437760908460637321706 : ℤ) : ℚ) / ((10074176675114336600661548748431406100843122395936277981015484806762383730375 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_182 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 182 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 182).num.natAbs := by
  have h : OeisA108866.ratExpression 182 = ((123516716190458393092034191210420168507778714835955680892599083190086469869651380233585385307214114403737661311783232992888927809911 : ℤ) : ℚ) / ((1823425978195694924719740323466084504252605153664466314563802750023991455197875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_183 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 183 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 183).num.natAbs := by
  have h : OeisA108866.ratExpression 183 = ((245675937203963265568294748721544781990486054944551724270865657522171156514778827201728809694124052638272219944613771867082049887286 : ℤ) : ℚ) / ((1823425978195694924719740323466084504252605153664466314563802750023991455197875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_184 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 184 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 184).num.natAbs := by
  have h : OeisA108866.ratExpression 184 = ((1954666246445044004149512995952953226541746099772688459614450001003599412357614948245719156862263261758560937295321259996485962281019 : ℤ) : ℚ) / ((7293703912782779698878961293864338017010420614657865258255211000095965820791500 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_185 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 185 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 185).num.natAbs := by
  have h : OeisA108866.ratExpression 185 = ((972020884756588388348852454924147588091338000399887270324319536284558836064787413469960874064883199315678777626909917111127121415786 : ℤ) : ℚ) / ((1823425978195694924719740323466084504252605153664466314563802750023991455197875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_186 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 186 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 186).num.natAbs := by
  have h : OeisA108866.ratExpression 186 = ((1933532172733852545903935552753644545826195774157869031107339301610115006583084449251684766895676923543463778152005193708122369661361 : ℤ) : ℚ) / ((1823425978195694924719740323466084504252605153664466314563802750023991455197875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_187 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 187 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 187).num.natAbs := by
  have h : OeisA108866.ratExpression 187 = ((3846271205501458249703352196564194643566126746553426330632812745489792298804911891775341148505587176676068238756798559608294506269486 : ℤ) : ℚ) / ((1823425978195694924719740323466084504252605153664466314563802750023991455197875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_188 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 188 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 188).num.natAbs := by
  have h : OeisA108866.ratExpression 188 = ((15302801966908071108140553592970365207927298000297687023207193112588333169230568117324815908366371230438721689447759432656614671681347 : ℤ) : ℚ) / ((3646851956391389849439480646932169008505210307328932629127605500047982910395750 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_189 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 189 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 189).num.natAbs := by
  have h : OeisA108866.ratExpression 189 = ((15221394615782972413551565947650745953749195917354541183799337864478872726836628386410425222842183541994839707695855872388646835629986 : ℤ) : ℚ) / ((1823425978195694924719740323466084504252605153664466314563802750023991455197875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_190 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 190 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 190).num.natAbs := by
  have h : OeisA108866.ratExpression 190 = ((1593773565102244568271114911134134259676255944321638932136245126858834653921925011145537260988187970977700542659211652682767157851969 : ℤ) : ℚ) / ((95969788326089206564196859129793921276452902824445595503358039474946918694625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_191 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 191 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 191).num.natAbs := by
  have h : OeisA108866.ratExpression 191 = ((60244604470139904733108537229250990161272284247909607983781966469744487865766555229964098176425455349786685248153278138992738595226086 : ℤ) : ℚ) / ((1823425978195694924719740323466084504252605153664466314563802750023991455197875 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_192 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 192 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 192).num.natAbs := by
  have h : OeisA108866.ratExpression 192 = ((732573956032751486649312788969082947017574145542168164354996467455413979080056681720280042049911351999336706484773759180642162522437826257 : ℤ) : ℚ) / ((11144779578732087379887052857024708489991922699197218114613962408146635774169412000 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_193 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 193 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 193).num.natAbs := by
  have h : OeisA108866.ratExpression 193 = ((45547377587863259434716625241225866663327872517764442619500113156489723288422201607103820673333299019283286699614177421871633226536909926 : ℤ) : ℚ) / ((348274361835377730621470401782022140312247584349913066081686325254582367942794125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_194 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 194 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 194).num.natAbs := by
  have h : OeisA108866.ratExpression 194 = ((17490182946746988418735377704811793020370210517692205333495556698028867917051990507338549637156525073733446364938735588302635362144056189843 : ℤ) : ℚ) / ((67216951834227902009943787543930273080263783779533221753765460774134397012959266125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_195 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 195 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 195).num.natAbs := by
  have h : OeisA108866.ratExpression 195 = ((34800035049558676556991822755596500162354811929201452247739807083082423321264575940501020873816435869505696111702535992889435665612251987618 : ℤ) : ℚ) / ((67216951834227902009943787543930273080263783779533221753765460774134397012959266125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_196 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 196 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 196).num.natAbs := by
  have h : OeisA108866.ratExpression 196 = ((138486216222551622235616437039826018542811609067470315684818970836154521544155016734855325952384062200145736392487528559249783677163935282211 : ℤ) : ℚ) / ((134433903668455804019887575087860546160527567559066443507530921548268794025918532250 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_197 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 197 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 197).num.natAbs := by
  have h : OeisA108866.ratExpression 197 = ((137779578366063205776894650700684946178756003015852988264290263156127877527765809972368484092434376944898828925312660239040707286411574159918 : ℤ) : ℚ) / ((67216951834227902009943787543930273080263783779533221753765460774134397012959266125 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_198 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 198 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 198).num.natAbs := by
  have h : OeisA108866.ratExpression 198 = ((54009565565569441430214764839586228330925577572835269807689131693607366497505570204652197341011405554711424214776560583225660107299701141983221 : ℤ) : ℚ) / ((13241739511342896695958926146154263796811965404568044685491795772504476211552975426625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cc_199 : ∀ p, p < 1000 → 3 < p → ¬ p ∣ 199 → ¬ p ^ 3 ∣ (OeisA108866.ratExpression 199).num.natAbs := by
  have h : OeisA108866.ratExpression 199 = ((107473522834273843426686832105989808219113594716403327714076488508782272896619589997327412578512381626286187222692987074226917036790896785779346 : ℤ) : ℚ) / ((13241739511342896695958926146154263796811965404568044685491795772504476211552975426625 : ℤ) : ℚ) := by
    simp only [OeisA108866.ratExpression, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h, Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
/-- Bounded case of CC: for `1 < m < 200` and every prime `3 < p < 1000` with `p ∤ m`, `p^3` does not divide the numerator of `F(m)`. -/
theorem CC_box_200_1000 (p m : ℕ) (hp : p.Prime) (h3 : 3 < p) (hm : 1 < m) (hpm : ¬ p ∣ m) (hM : m < 200) (hB : p < 1000) :
    ¬ p ^ 3 ∣ (OeisA108866.ratExpression m).num.natAbs := by
  interval_cases m <;> first | exact cc_2 p hB h3 hpm | exact cc_3 p hB h3 hpm | exact cc_4 p hB h3 hpm | exact cc_5 p hB h3 hpm | exact cc_6 p hB h3 hpm | exact cc_7 p hB h3 hpm | exact cc_8 p hB h3 hpm | exact cc_9 p hB h3 hpm | exact cc_10 p hB h3 hpm | exact cc_11 p hB h3 hpm | exact cc_12 p hB h3 hpm | exact cc_13 p hB h3 hpm | exact cc_14 p hB h3 hpm | exact cc_15 p hB h3 hpm | exact cc_16 p hB h3 hpm | exact cc_17 p hB h3 hpm | exact cc_18 p hB h3 hpm | exact cc_19 p hB h3 hpm | exact cc_20 p hB h3 hpm | exact cc_21 p hB h3 hpm | exact cc_22 p hB h3 hpm | exact cc_23 p hB h3 hpm | exact cc_24 p hB h3 hpm | exact cc_25 p hB h3 hpm | exact cc_26 p hB h3 hpm | exact cc_27 p hB h3 hpm | exact cc_28 p hB h3 hpm | exact cc_29 p hB h3 hpm | exact cc_30 p hB h3 hpm | exact cc_31 p hB h3 hpm | exact cc_32 p hB h3 hpm | exact cc_33 p hB h3 hpm | exact cc_34 p hB h3 hpm | exact cc_35 p hB h3 hpm | exact cc_36 p hB h3 hpm | exact cc_37 p hB h3 hpm | exact cc_38 p hB h3 hpm | exact cc_39 p hB h3 hpm | exact cc_40 p hB h3 hpm | exact cc_41 p hB h3 hpm | exact cc_42 p hB h3 hpm | exact cc_43 p hB h3 hpm | exact cc_44 p hB h3 hpm | exact cc_45 p hB h3 hpm | exact cc_46 p hB h3 hpm | exact cc_47 p hB h3 hpm | exact cc_48 p hB h3 hpm | exact cc_49 p hB h3 hpm | exact cc_50 p hB h3 hpm | exact cc_51 p hB h3 hpm | exact cc_52 p hB h3 hpm | exact cc_53 p hB h3 hpm | exact cc_54 p hB h3 hpm | exact cc_55 p hB h3 hpm | exact cc_56 p hB h3 hpm | exact cc_57 p hB h3 hpm | exact cc_58 p hB h3 hpm | exact cc_59 p hB h3 hpm | exact cc_60 p hB h3 hpm | exact cc_61 p hB h3 hpm | exact cc_62 p hB h3 hpm | exact cc_63 p hB h3 hpm | exact cc_64 p hB h3 hpm | exact cc_65 p hB h3 hpm | exact cc_66 p hB h3 hpm | exact cc_67 p hB h3 hpm | exact cc_68 p hB h3 hpm | exact cc_69 p hB h3 hpm | exact cc_70 p hB h3 hpm | exact cc_71 p hB h3 hpm | exact cc_72 p hB h3 hpm | exact cc_73 p hB h3 hpm | exact cc_74 p hB h3 hpm | exact cc_75 p hB h3 hpm | exact cc_76 p hB h3 hpm | exact cc_77 p hB h3 hpm | exact cc_78 p hB h3 hpm | exact cc_79 p hB h3 hpm | exact cc_80 p hB h3 hpm | exact cc_81 p hB h3 hpm | exact cc_82 p hB h3 hpm | exact cc_83 p hB h3 hpm | exact cc_84 p hB h3 hpm | exact cc_85 p hB h3 hpm | exact cc_86 p hB h3 hpm | exact cc_87 p hB h3 hpm | exact cc_88 p hB h3 hpm | exact cc_89 p hB h3 hpm | exact cc_90 p hB h3 hpm | exact cc_91 p hB h3 hpm | exact cc_92 p hB h3 hpm | exact cc_93 p hB h3 hpm | exact cc_94 p hB h3 hpm | exact cc_95 p hB h3 hpm | exact cc_96 p hB h3 hpm | exact cc_97 p hB h3 hpm | exact cc_98 p hB h3 hpm | exact cc_99 p hB h3 hpm | exact cc_100 p hB h3 hpm | exact cc_101 p hB h3 hpm | exact cc_102 p hB h3 hpm | exact cc_103 p hB h3 hpm | exact cc_104 p hB h3 hpm | exact cc_105 p hB h3 hpm | exact cc_106 p hB h3 hpm | exact cc_107 p hB h3 hpm | exact cc_108 p hB h3 hpm | exact cc_109 p hB h3 hpm | exact cc_110 p hB h3 hpm | exact cc_111 p hB h3 hpm | exact cc_112 p hB h3 hpm | exact cc_113 p hB h3 hpm | exact cc_114 p hB h3 hpm | exact cc_115 p hB h3 hpm | exact cc_116 p hB h3 hpm | exact cc_117 p hB h3 hpm | exact cc_118 p hB h3 hpm | exact cc_119 p hB h3 hpm | exact cc_120 p hB h3 hpm | exact cc_121 p hB h3 hpm | exact cc_122 p hB h3 hpm | exact cc_123 p hB h3 hpm | exact cc_124 p hB h3 hpm | exact cc_125 p hB h3 hpm | exact cc_126 p hB h3 hpm | exact cc_127 p hB h3 hpm | exact cc_128 p hB h3 hpm | exact cc_129 p hB h3 hpm | exact cc_130 p hB h3 hpm | exact cc_131 p hB h3 hpm | exact cc_132 p hB h3 hpm | exact cc_133 p hB h3 hpm | exact cc_134 p hB h3 hpm | exact cc_135 p hB h3 hpm | exact cc_136 p hB h3 hpm | exact cc_137 p hB h3 hpm | exact cc_138 p hB h3 hpm | exact cc_139 p hB h3 hpm | exact cc_140 p hB h3 hpm | exact cc_141 p hB h3 hpm | exact cc_142 p hB h3 hpm | exact cc_143 p hB h3 hpm | exact cc_144 p hB h3 hpm | exact cc_145 p hB h3 hpm | exact cc_146 p hB h3 hpm | exact cc_147 p hB h3 hpm | exact cc_148 p hB h3 hpm | exact cc_149 p hB h3 hpm | exact cc_150 p hB h3 hpm | exact cc_151 p hB h3 hpm | exact cc_152 p hB h3 hpm | exact cc_153 p hB h3 hpm | exact cc_154 p hB h3 hpm | exact cc_155 p hB h3 hpm | exact cc_156 p hB h3 hpm | exact cc_157 p hB h3 hpm | exact cc_158 p hB h3 hpm | exact cc_159 p hB h3 hpm | exact cc_160 p hB h3 hpm | exact cc_161 p hB h3 hpm | exact cc_162 p hB h3 hpm | exact cc_163 p hB h3 hpm | exact cc_164 p hB h3 hpm | exact cc_165 p hB h3 hpm | exact cc_166 p hB h3 hpm | exact cc_167 p hB h3 hpm | exact cc_168 p hB h3 hpm | exact cc_169 p hB h3 hpm | exact cc_170 p hB h3 hpm | exact cc_171 p hB h3 hpm | exact cc_172 p hB h3 hpm | exact cc_173 p hB h3 hpm | exact cc_174 p hB h3 hpm | exact cc_175 p hB h3 hpm | exact cc_176 p hB h3 hpm | exact cc_177 p hB h3 hpm | exact cc_178 p hB h3 hpm | exact cc_179 p hB h3 hpm | exact cc_180 p hB h3 hpm | exact cc_181 p hB h3 hpm | exact cc_182 p hB h3 hpm | exact cc_183 p hB h3 hpm | exact cc_184 p hB h3 hpm | exact cc_185 p hB h3 hpm | exact cc_186 p hB h3 hpm | exact cc_187 p hB h3 hpm | exact cc_188 p hB h3 hpm | exact cc_189 p hB h3 hpm | exact cc_190 p hB h3 hpm | exact cc_191 p hB h3 hpm | exact cc_192 p hB h3 hpm | exact cc_193 p hB h3 hpm | exact cc_194 p hB h3 hpm | exact cc_195 p hB h3 hpm | exact cc_196 p hB h3 hpm | exact cc_197 p hB h3 hpm | exact cc_198 p hB h3 hpm | exact cc_199 p hB h3 hpm

/-- Bounded case of C3: for every prime `3 < p < 200` and `1 < m < p`, `p^3` does not divide the numerator of `F(m)`. -/
theorem C3_below_200 (p m : ℕ) (hp : p.Prime) (h3 : 3 < p) (hm : 1 < m) (hmp : m < p) (hB : p < 200) :
    ¬ p ^ 3 ∣ (OeisA108866.ratExpression m).num.natAbs :=
  CC_box_200_1000 p m hp h3 hm (Nat.not_dvd_of_pos_of_lt (by omega) hmp) (by omega) (by omega)

end CCSmall
#print axioms CCSmall.C3_below_200
#print axioms CCSmall.CC_box_200_1000
