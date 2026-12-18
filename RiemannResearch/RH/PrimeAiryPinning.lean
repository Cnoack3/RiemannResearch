/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryCauchy
import RiemannResearch.RH.PrimeAiryHigherPowers
import RiemannResearch.RH.PrimeAiryCorrections
import RiemannResearch.RH.PrimeAiryMargin
import RiemannResearch.RH.PrimeAiryMarks
import RiemannResearch.RH.PrimeAiryStride
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.Analysis.PrimeMomentBlocks

/-!
# Pinning at every center and mesh

The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/airy.html#pinning.
All arithmetic bounds here take RH as the only research hypothesis. The
polynomial budget is obtained from the signed expansion, with prime powers
and the adapted cutoff charged separately. Orders start at one.
-/
noncomputable section
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

theorem absolute_deficit_RH (hRH : RiemannHypothesis) {s k : ℕ} (hs : 3 ≤ s) (hk : 0 < k) :
    |deficit s (testRadius s) k| ≤ 16 * (s:ℝ)^3 * Real.log s +
      2 * (s:ℝ)^2 + 14 * s * testRadius s + testRadius s / ((s:ℝ) - 2) := by
  exact (airy_deficit_summable_bound hs k).trans (add_le_add (add_le_add (full_cauchy hRH hs hk)
    (mul_le_mul_of_nonneg_right (airy_higher_power_bound hs) (airy_radius_bounds hs).1.le)) le_rfl)

theorem polynomial_budget_RH (hRH : RiemannHypothesis) : PolynomialBudget := by
  intro s hs k hk
  refine (absolute_deficit_RH hRH hs hk).trans ?_
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hR := airy_radius_bounds hs
  have hn : (0:ℝ) < s := by linarith
  have htail : testRadius s / ((s:ℝ)-2) ≤ (s:ℝ) := by
    rw [div_le_iff₀ (by linarith : (0:ℝ)<s-2)]
    nlinarith [hR.2]
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn)
    (show 0 ≤ 16 * (s:ℝ)^3 by positivity)
  have hp := mul_le_mul_of_nonneg_left (show testRadius s ≤ (s:ℝ) by linarith [hR.2])
    (by positivity : 0 ≤ 14 * (s:ℝ))
  nlinarith only [hl, hp, htail, mul_le_mul_of_nonneg_right h (sq_nonneg (s:ℝ)),
    mul_le_mul_of_nonneg_right h hn.le, hn]

theorem uniform_prime_airy (hRH : RiemannHypothesis) {s j : ℕ} (hs : 3 ≤ s) (hj : 0 < j) :
    signal s j < 4 / 5 * (j : ℝ) ^ (2 / 3 : ℝ) ∧
    height s j < -(1 / 5 : ℝ) * (j : ℝ) ^ (2 / 3 : ℝ) :=
  ⟨signal_margin (polynomial_budget_RH hRH) hs hj, strict_height (polynomial_budget_RH hRH) hs hj⟩

theorem unique_origin_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) (j : ℕ) :
    0 ≤ height s j ↔ j = 0 := by
  constructor
  · intro h
    by_contra he
    have hl := (uniform_prime_airy hRH hs (Nat.pos_of_ne_zero he)).2
    exact (not_lt_of_ge h) (hl.trans (mul_neg_of_neg_of_pos (by norm_num) (by positivity)))
  · rintro rfl
    simp [height, signal, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]

theorem barrier_zero_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) (n : ℕ) :
    barrier s n = 0 := by
  change latticeMax n (fun j => height s j / Real.sqrt n) = 0
  apply (lattice_zero_iff (by
    simp [height, signal, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)])).mpr
  intro j _ hj
  exact div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ((unique_origin_RH hRH hs j).not.mpr hj.ne'))
    (Real.sqrt_nonneg _)

#print axioms uniform_prime_airy
#print axioms barrier_zero_RH

/-- Both signs are small throughout each rectangle, including all orders
above it. No upper cutoff on the order is needed. -/
theorem absolute_cell_RH (hRH : RiemannHypothesis) {S s j : ℕ} (hS : 3 ≤ S)
    (hs : S ≤ s) (hs' : s < 2 * S) (hj : S ^ 4 ≤ j) :
    Real.log (1 + |deficit s (testRadius s) (j-1)|) < (9/10:ℝ) * (j:ℝ) ^ (2/3:ℝ) := by
  have hj' : 81 ≤ j := (Nat.pow_le_pow_left hS 4).trans hj
  obtain ⟨x,hx,he,hp⟩ := cube_coordinates (show 0 < j by omega)
  have hx' : 4 ≤ x := by
    by_contra! h
    have h81 : (81:ℝ) ≤ j := by exact_mod_cast hj'
    linarith [pow_le_pow_left₀ (by linarith : 0 ≤ x) h.le 3]
  have hs2 : (s:ℝ) ≤ 2*S := by exact_mod_cast hs'.le
  have hu : (S:ℝ)^4 ≤ j := by exact_mod_cast hj
  have hd := polynomial_budget_RH hRH s (hS.trans hs) (j-1) (by omega)
  have h1 : 1 + |deficit s (testRadius s) (j-1)| ≤ 2^15 * (x/4)^3 := by
    nlinarith only [hd, pow_le_pow_left₀ (by positivity) hs2 4, hu, he, one_le_pow₀ hx (n := 3)]
  have ht : 0 < x/4 := by linarith
  have hl := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  rw [← hp]
  nlinarith only [hl, Real.log_le_sub_one_of_pos ht, hx', sq_nonneg (x-4), Real.log_two_lt_d9]


/-- Every order beyond one satisfies the two-sided exponential estimate.
Keeping the radius ratio gives a sharper estimate than exponentiating. -/
theorem stride_exponential_RH (hRH : RiemannHypothesis) {s j : ℕ} (hs : 3 ≤ s) (hj : 2 ≤ j) :
    |1 - strideMass s j| ≤ 16 * (s:ℝ)^4 * (radiusRatio s)⁻¹ ^ j ∧
    16 * (s:ℝ)^4 * (radiusRatio s)⁻¹ ^ j ≤
      16 * (s:ℝ)^4 * Real.exp (-(j:ℝ) / (2*s)) := by
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have hd : 0 < (s:ℝ) - 1 := by linarith
  have hp : 0 < radiusRatio s := zero_lt_one.trans_le (ratio_bounds hs).1
  constructor
  · have hm := polynomial_budget_RH hRH s hs (j-1) (by omega)
    rw [deficit_stride hs, Nat.sub_add_cancel (show 1 ≤ j by omega), abs_mul,
      abs_of_pos (pow_pos hp _)] at hm
    rw [inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr hm
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsq : ((radiusRatio s)⁻¹)^2 = ((s:ℝ)-1)/s := by
      rw [inv_pow, (ratio_bounds hs).2, inv_div]
    have hl := Real.log_le_sub_one_of_pos (pow_pos (inv_pos.mpr hp) 2)
    rw [Real.log_pow, hsq, Nat.cast_ofNat] at hl
    rw [← Real.exp_log (pow_pos (inv_pos.mpr hp) j), Real.log_pow, Real.exp_le_exp]
    have hx : Real.log (radiusRatio s)⁻¹ ≤ -1 / (2 * (s:ℝ)) := by
      rw [show ((s:ℝ)-1)/s - 1 = 2 * (-1/(2*s)) by field_simp; ring] at hl
      linarith only [hl]
    exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg j)).trans_eq (by ring)

/-- One stride covers all multiples. The finite criterion on the stride
is left in logarithmic form to avoid any integer rounding loss. -/
theorem simultaneous_stride_RH (hRH : RiemannHypothesis) {s b r : ℕ}
    (hs : 3 ≤ s) (hb : 2 ≤ b) (hr : 0 < r)
    (h : 2 * (s : ℝ) * Real.log (s * (16 * (s : ℝ) ^ 4)) ≤ b) :
    |1 - strideMass s (b*r)| ≤ 16 * (s:ℝ)^4 * (s * (16 * (s:ℝ)^4))⁻¹ ^ r := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have hj : 2 ≤ b*r := hb.trans (Nat.le_mul_of_pos_right _ hr)
  obtain ⟨hu,hv⟩ := stride_exponential_RH hRH hs hj
  refine (hu.trans hv).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.exp_log (by positivity : 0 < (s * (16 * (s:ℝ)^4))⁻¹ ^ r),
    Real.log_pow, Real.log_inv, Real.exp_le_exp, Nat.cast_mul,
    div_le_iff₀ (by positivity : 0 < 2 * (s:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)]

/-- One explicit threshold works simultaneously for all block lengths. -/
theorem block_quiet_RH (hRH : RiemannHypothesis) {s j : ℕ} (hs : 3 ≤ s)
    (hj : 0 < j) {q : ℝ} (hq : 0 ≤ q)
    (hv : (j : ℝ) < q * (s - 1 : ℝ) * signal s j) :
    (j:ℝ) < q * (s-1:ℝ) * Real.log (1 + 16 * (s:ℝ)^4) := by
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  refine hv.trans_le (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq (by linarith)))
  by_cases hj' : j = 1
  · subst j
    apply (signal_stride hs hj).trans
    rw [pow_one]
    have hp := (ratio_bounds hs).2
    have hd : 0 < (s:ℝ) - 1 := by linarith
    have h2 : radiusRatio s ^ 2 ≤ 2 := by rw [hp, div_le_iff₀ hd]; linarith
    apply Real.log_le_log (by linarith [(ratio_bounds hs).1])
    nlinarith [one_le_pow₀ (show (1:ℝ) ≤ s by linarith) (n := 4)]
  · rw [signal, if_neg hj.ne']
    apply Real.log_le_log (by positivity)
    have hm := polynomial_budget_RH hRH s hs (j-1) (by omega)
    exact add_le_add le_rfl (max_le ((le_abs_self _).trans hm) (by positivity))


end RiemannResearch.RH.Burnol.PrimeAiryGrid
