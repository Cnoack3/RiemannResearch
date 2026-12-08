/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreySharpClosedWindow
import RiemannResearch.Analysis.ActualSelbergUnitBand
import RiemannResearch.Analysis.ActualCriticalProportionDisplacement

/-!
# Closed microscopic slope-two bands from the critical-line proportion

The Montgomery–Taylor proportion uses the repository's unconditional cumulative
Theorem D, also established independently by Lamzouri (arXiv:2609.02882v2).
The Knausgård and ten-point numerical deductions display their source inputs.
-/

noncomputable section
open Filter Set Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The inclusive coefficient-one statement, counting every analytic copy. -/
def ClosedUnitSlopeTwo (A : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) A,
    rightInclusiveCount T (1 / 2 + y / Real.log T) ≤ T * Real.log T * Real.exp (-(2 * y))

/-- Every distinct critical location contributes at least one critical occurrence. -/
theorem CumulativeDistinctCriticalProportion.toLineProportion {κ : ℝ}
    (h : CumulativeDistinctCriticalProportion κ) : CriticalLineProportionAtLeast κ := by
  intro ε hε
  obtain ⟨H, hh⟩ := h ε hε
  filter_upwards [eventually_ge_atTop H] with T ht
  rw [rightBoundaryCount, ← onLineCount_eq_realSum]
  exact (hh T ht).trans (by exact_mod_cast (trivial_chain₀ 0 T).2.1)

/-- In microscopic coordinates the reflection criterion includes zero and the upper end. -/
theorem closedUnitSlopeTwo_of_proportion {κ A : ℝ} (h : CriticalLineProportionAtLeast κ)
    (hκ : κ ≤ 1) (hA : (1 - κ) * Real.exp (2 * A) < 4 * Real.pi) : ClosedUnitSlopeTwo A := by
  filter_upwards [eventually_slopeTwo_unit_of_line_proportion h hκ hA,
    eventually_gt_atTop (1 : ℝ)] with T hbound ht
  intro y hy
  have hL := Real.log_pos ht
  let σ := 1 / 2 + y / Real.log T
  have hσ : 1 / 2 ≤ σ := le_add_of_nonneg_right (div_nonneg hy.1 hL.le)
  have hd : (σ - 1 / 2) * Real.log T = y := by
    dsimp [σ]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hL.ne']
  have hs := hbound σ hσ (by simpa only [hd] using hy.2)
  calc
    _ ≤ _ := hs
    _ = _ := by
      rw [show 2 * (1 - σ) = 1 - 2 * (σ - 1 / 2) by ring,
        selberg_power_kernel_eq_exp T 2 σ (zero_lt_one.trans ht)]
      rw [show -(2 * Real.log T) * (σ - 1 / 2) = -(2 * y) by rw [← hd]; ring]


private theorem line_proportion_le_one {κ : ℝ} (h : CriticalLineProportionAtLeast κ) : κ ≤ 1 := by
  by_contra! hκ
  let ε := (κ - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨T, hT, hN⟩ := ((h ε hε).and eventually_count_pos).exists
  have hNr : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have htotal : rightBoundaryCount T (1 / 2) ≤ (Ncount 0 T : ℝ) := by
    apply le_trans _ (rightInclusiveCount_le_count T (1 / 2))
    unfold rightBoundaryCount rightInclusiveCount
    apply realSum_mono
    intro ρ _
    by_cases he : ρ.re = 1 / 2
    · simp [he]
    · rw [if_neg he]; split_ifs <;> norm_num
  have hc : 1 < κ - ε := by dsimp [ε]; linarith
  exact (not_lt_of_ge (hT.trans htotal)) (by simpa using (mul_lt_mul_of_pos_right hc hNr))

/-- The complete critical proportion gives every radius strictly below
one half the logarithm of 4π divided by its complementary fraction. -/
theorem closedUnitSlopeTwo_montgomeryTaylor {A : ℝ}
    (hA : (1 - ThmD.HD 1) * Real.exp (2 * A) < 4 * Real.pi) : ClosedUnitSlopeTwo A := by
  have hline := montgomeryTaylor_distinctCriticalProportion.toLineProportion
  exact closedUnitSlopeTwo_of_proportion hline (line_proportion_le_one hline) hA

set_option maxHeartbeats 2500000 in
/-- Evaluating the first 28 terms of exp(ix) at x² = 1/2 gives a directed
lower bound for the complete Montgomery–Taylor fraction. -/
theorem montgomeryTaylor_fraction_gt_67250070367941 :
    (0.67250070367941 : ℝ) < ThmD.HD 1 := by
  let x := (Real.sqrt 2)⁻¹
  have hx : 0 < x := by dsimp [x]; positivity
  have hx2 : x ^ 2 = 1 / 2 := by
    dsimp [x]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hx1 : x ≤ 1 := by nlinarith only [hx2, sq_nonneg (x - 1)]
  have hxhalf : (1 / 2 : ℝ) ≤ x := by
    by_contra! h
    nlinarith only [hx2, mul_self_lt_mul_self hx.le h]
  let z : ℂ := (x : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 1 := by simpa [z, norm_mul, Real.norm_eq_abs, abs_of_pos hx] using hx1
  have hz2 : z ^ 2 = -(1 / 2 : ℂ) := by
    dsimp only [z]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hx2]; norm_num
  have hpair (n : ℕ) :
      (∑ j ∈ Finset.range (2 * n), z ^ j / j.factorial) =
        ∑ j ∈ Finset.range n, ((-(1 / 2 : ℂ)) ^ j / (2 * j).factorial +
          ((-(1 / 2 : ℂ)) ^ j / (2 * j + 1).factorial) * z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [pow_succ z (2 * n), pow_mul z 2 n, hz2]
      ring
  let c : ℝ := 17086180031187819574711201217 / 22474582649994240589824000000
  let s : ℝ := 81951789983772586088108727462203 / 89201618537827140901011456000000
  let err : ℝ := 1 / 10 ^ (23 : ℕ)
  have hpoly : (∑ j ∈ Finset.range 28, z ^ j / j.factorial) = (c : ℂ) + (s : ℂ) * z := by
    change (∑ j ∈ Finset.range (2 * 14), z ^ j / j.factorial) = _
    rw [hpair, Finset.sum_add_distrib, ← Finset.sum_mul]
    norm_num [c, s, Finset.sum_range_succ, Nat.factorial_succ]
  let rem := Complex.exp z - ((c : ℂ) + (s : ℂ) * z)
  have hE : ‖rem‖ ≤ err := by
    dsimp only [rem]; rw [← hpoly]
    apply (Complex.exp_bound' (n := 28) (by
      have := div_le_div_of_nonneg_right hz (by norm_num : (0 : ℝ) ≤ (28 : ℕ).succ)
      norm_num at this ⊢; linarith)).trans
    have hpow := pow_le_pow_left₀ (norm_nonneg z) hz 28
    norm_num only [one_pow] at hpow
    have hdiv := div_le_div_of_nonneg_right hpow
      (by positivity : 0 ≤ ((28 : ℕ).factorial : ℝ))
    exact (mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by norm_num [err, Nat.factorial_succ])
  have hcos : Real.cos x - c ≤ err := by
    simpa [rem, z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.mul_im] using (Complex.re_le_norm rem).trans hE
  have hsin : s * x - Real.sin x ≤ err := by
    have hn := (Complex.im_le_norm (-rem)).trans ((norm_neg rem).le.trans hE)
    simpa [rem, z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.mul_im] using hn
  have hsin' : (s - 2 * err) * x ≤ Real.sin x := by
    have h := mul_le_mul_of_nonneg_right hxhalf (show 0 ≤ 2 * err by dsimp [err]; positivity)
    calc
      _ = s * x - x * (2 * err) := by ring
      _ ≤ s * x - err := sub_le_sub_left (by
        calc
          err = (1 / 2 : ℝ) * (2 * err) := by ring
          _ ≤ _ := h) _
      _ ≤ _ := by linarith only [hsin]
  have hratio : x * Real.cos x < 0.82749929632059 * Real.sin x := calc
    _ ≤ x * (c + err) := mul_le_mul_of_nonneg_left (by linarith only [hcos]) hx.le
    _ < x * (0.82749929632059 * (s - 2 * err)) := mul_lt_mul_of_pos_left
      (by norm_num [c, s, err]) hx
    _ = 0.82749929632059 * ((s - 2 * err) * x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsin' (by norm_num)
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three])
  have hr : x * (Real.cos x / Real.sin x) < 0.82749929632059 := by
    rw [← mul_div_assoc]; exact (div_lt_iff₀ hs).mpr hratio
  rw [ThmD.HD_one]
  change 0.67250070367941 < 3 / 2 - x * (Real.cos x / Real.sin x)
  linarith only [hr]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem exponentialLamzouri :
    38.3706797405078955070822125 ≤ Real.exp (2 * 1.82364680975892) ∧
    Real.exp (2 * 1.82364680975892) ≤ 38.3706797405078955070822126 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 2.488856591670105097116434683)
    (u := 2.488856591670105097116434684)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem exponentialKnausgard :
    38.4926218668289547709567234 ≤ Real.exp (2 * 1.82523329155292840) ∧
    Real.exp (2 * 1.82523329155292840) ≤ 38.4926218668289547709567236 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 2.490831637745493169741040904)
    (u := 2.490831637745493169741040905)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

set_option maxHeartbeats 2500000 in
-- The degree-31 Taylor certificate uses exact rational arithmetic.
private theorem exponentialTenPoint :
    38.5045446915625763237155206 ≤ Real.exp (2 * 1.82538813913189579) ∧
    Real.exp (2 * 1.82538813913189579) ≤ 38.5045446915625763237155207 := by
  apply ClosedSlopeTwo.exp_four_bounds (l := 2.491024494835620338031859976)
    (u := 2.491024494835620338031859977)
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- A numerical closed slope-two window for actual zeros with no analytic premise. -/
theorem closedUnitSlopeTwo_montgomeryTaylor_182364680975892 :
    ClosedUnitSlopeTwo 1.82364680975892 := by
  apply closedUnitSlopeTwo_montgomeryTaylor
  have h := mul_le_mul_of_nonneg_right
    (sub_le_sub_left montgomeryTaylor_fraction_gt_67250070367941.le 1)
    (Real.exp_pos (2 * 1.82364680975892)).le
  apply h.trans_lt
  have h' := mul_le_mul_of_nonneg_left exponentialLamzouri.2
    (by norm_num : 0 ≤ 1 - (0.67250070367941 : ℝ))
  linarith only [h', Real.pi_gt_d20]

/-- Knausgård's cumulative simple-critical estimate gives this larger band. -/
theorem KnausgardSimpleCriticalInput.closedUnitSlopeTwo_182523329155292840
    (h : KnausgardSimpleCriticalInput) : ClosedUnitSlopeTwo 1.82523329155292840 := by
  apply closedUnitSlopeTwo_of_proportion h.distinct_fraction.toLineProportion (by norm_num)
  have h' := mul_le_mul_of_nonneg_left exponentialKnausgard.2
    (by norm_num : 0 ≤ 1 - (1669159 / 2478195 : ℝ))
  linarith only [h', Real.pi_gt_d20]

/-- The external cumulative ten-point fraction covers this entire closed band. -/
theorem closedUnitSlopeTwo_tenPoint_182538813913189579
    (h : CumulativeDistinctCriticalProportion tenPointCriticalFraction) :
    ClosedUnitSlopeTwo 1.82538813913189579 := by
  apply closedUnitSlopeTwo_of_proportion h.toLineProportion (by norm_num [tenPointCriticalFraction])
  have h' := mul_le_mul_of_nonneg_left exponentialTenPoint.2
    (by norm_num [tenPointCriticalFraction] : 0 ≤ 1 - tenPointCriticalFraction)
  dsimp [tenPointCriticalFraction] at h' ⊢
  linarith only [h', Real.pi_gt_d20]

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.CumulativeDistinctCriticalProportion.toLineProportion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CumulativeDistinctCriticalProportion.toLineProportion

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.closedUnitSlopeTwo_of_proportion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedUnitSlopeTwo_of_proportion

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.montgomeryTaylor_fraction_gt_67250070367941' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms montgomeryTaylor_fraction_gt_67250070367941

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.closedUnitSlopeTwo_montgomeryTaylor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedUnitSlopeTwo_montgomeryTaylor

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.closedUnitSlopeTwo_montgomeryTaylor_182364680975892' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedUnitSlopeTwo_montgomeryTaylor_182364680975892

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.KnausgardSimpleCriticalInput.closedUnitSlopeTwo_182523329155292840' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KnausgardSimpleCriticalInput.closedUnitSlopeTwo_182523329155292840

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.closedUnitSlopeTwo_tenPoint_182538813913189579' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedUnitSlopeTwo_tenPoint_182538813913189579

end RiemannResearch.Analysis.ActualZeroOrdinate
