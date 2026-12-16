/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunGaussianRemainder
import RiemannResearch.Analysis.RunGaussianTrace
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.HeatMovingContour
import RiemannResearch.Analysis.HeatMovingCenter
import RiemannResearch.Analysis.GaussianPrimeDeficit
import RiemannResearch.Analysis.GaussianPrimeLogBlocks
import RiemannResearch.Analysis.GaussianPrimeRectangle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniform exponential cancellation in finite Gaussian prime sums

Source: the user's question about the remaining prime cancellation.
For the critical-line input, see the external theorem
OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis in
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean
The pinned toolchains differ. This file states that input explicitly,
derives a bound for arbitrary slopes from the signed two-trace formula,
and specializes it to every positive order in the prime test.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

/-- Absolute trace cost after reserving an ordinate gap 4r in the square. -/
def lineTraceCost (r : ℝ) : ℝ := gaussianZeroCost * Real.exp (r / 16)

theorem lineTraceCost_nonneg (r : ℝ) : 0 ≤ lineTraceCost r :=
  mul_nonneg gaussianZeroCost_nonneg (Real.exp_pos _).le

private theorem line_pair_bound (hRH : RiemannHypothesis)
    {r : ℝ} {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h)
    (z : PositiveZero) (hg : 4*r ≤ z.1.im^2) :
    ‖heatPair j h z.1‖ ≤ gaussianZeroWeight z *
      (Real.exp (r/16) * Real.exp (-r * (h/j))) := by
  have hl : z.1.re = 1/2 := by
    apply hRH z.1 z.2.1
    · rintro ⟨n,hn⟩
      have hi := z.2.2
      rw [hn] at hi
      simp at hi
    · intro he
      have hi := z.2.2
      rw [he] at hi
      simp at hi
  have hp : 0 < (j : ℝ) := by positivity
  have ht := (one_le_div hp).mpr hh
  have hr : h * rate j z.1 = -(z.1.im^2) * (h/j) / 4 := by
    rw [rate,hl]
    ring
  have he : Real.exp (h * rate j z.1) ≤
      Real.exp (-(z.1.im^2) * (1/64)) * (Real.exp (r/16) * Real.exp (-r * (h/j))) := by
    rw [hr, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_nonneg (sub_nonneg.mpr hg)
      (show 0 ≤ h/(j : ℝ) - 1/16 by linarith)]
  have hw : |wave j h z.1| ≤ 2 * (zeroMult z.1 : ℝ) := by
    rw [wave, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (zeroMult z.1 : ℝ))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs, heatPair, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul he hw (abs_nonneg _) (by positivity)).trans ?_
  unfold gaussianZeroWeight
  exact le_of_eq (by ring)

/-- No truncation in the zero ordinate and no upper bound on h. -/
theorem fullRunTrace_gap (hRH : RiemannHypothesis) {r : ℝ}
    (hg : ∀ z : PositiveZero, 4*r ≤ z.1.im^2)
    {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    |fullRunTrace j h| ≤ lineTraceCost r * Real.exp (-r * (h/j)) := by
  rw [fullRunTrace, ← Real.norm_eq_abs, lineTraceCost, gaussianZeroCost,
    mul_assoc, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (heatPair_summable hj hh).norm).trans
    ((heatPair_summable hj hh).norm.tsum_le_tsum
      (fun z => line_pair_bound hRH hj hh z (hg z)) (gaussianZeroWeight_summable.mul_right _))

def cancellationCost (r : ℝ) : ℝ := twoScaleCost + 2 * lineTraceCost r

theorem cancellationCost_nonneg (r : ℝ) : 0 ≤ cancellationCost r :=
  add_nonneg twoScaleCost_nonneg (mul_nonneg (by norm_num) (lineTraceCost_nonneg r))

/-- The general Gaussian estimate. A lower bound on the ordinate
squared gives decay at one quarter of that bound, up to the odd-power cost. -/
theorem runReading_gap (hRH : RiemannHypothesis) {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ z : PositiveZero, 4*r ≤ z.1.im^2) {j : ℕ}
    (hj : 4 ≤ j) (hs : 10*r ≤ (j : ℝ)) {h : ℝ} (hw : 4 ≤ h / (j : ℝ)) :
    |runReading j h - 1/2| ≤ cancellationCost r * Real.exp (-r * (h/j)) := by
  have hjp : 0 < j := by omega
  have hp : 0 < (j : ℝ) := by positivity
  have hl := (le_div_iff₀ hp).mp hw
  have hh : 0 < h := by linarith
  have hd : ((2*j : ℕ) : ℝ) ≤ h/2 := by push_cast; linarith
  have hs' : r * (h/j) ≤ h/10 := by
    have hu := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ h/(j : ℝ))
    rw [show (j : ℝ)*(h/j) = h by field_simp] at hu
    linarith
  let u := -r * (h/j)
  have hb₁ := fullRunTrace_gap hRH hg hjp (by linarith : (j : ℝ) ≤ h)
  have hs₂ := (fullRunTrace_gap hRH hg (by omega) hd).trans
    (mul_le_of_le_one_right (lineTraceCost_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
        (by positivity))))
  have hf := squareTraceFactor_bounds (j := j) hh.le
  have hb₂ : |squareTraceFactor j h * fullRunTrace (2*j) (h/2)| ≤
      lineTraceCost r * Real.exp u := by
    rw [abs_mul, abs_of_nonneg hf.1, mul_comm (lineTraceCost r)]
    exact mul_le_mul (hf.2.trans (Real.exp_le_exp.mpr (by unfold u; linarith)))
      hs₂ (abs_nonneg _) (Real.exp_pos _).le
  have hb₃ := (twoScaleTrace_exponential hj hw).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by unfold u; linarith : -h/10 - 9*(h/j)/400 ≤ u)) twoScaleCost_nonneg)
  have ht : |twoScaleTrace j h| ≤ lineTraceCost r * Real.exp u +
      lineTraceCost r * Real.exp u := by
    rw [twoScaleTrace,sub_eq_add_neg]
    refine (abs_add_le _ _).trans (add_le_add hb₁ ?_)
    rw [abs_neg]
    exact hb₂
  have hall := (abs_sub_le (runReading j h - 1/2) (twoScaleTrace j h) 0)
  rw [sub_zero, sub_zero] at hall
  unfold cancellationCost
  change |runReading j h - 1/2| ≤ (twoScaleCost + 2*lineTraceCost r)*Real.exp u
  linarith only [hall,ht,hb₃]

end RiemannResearch.Analysis.PrimeRuns

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open PrimeRuns ActualZeroOrdinate

theorem primeReading_gap (hRH : RiemannHypothesis) {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ z : PositiveZero, 4*r ≤ z.1.im^2) {k m : ℕ}
    (hk : 2 ≤ k) (hs : 10*r ≤ (k : ℝ)^2) (hm : 0 < m) :
    |primeReading k m - 1/2| ≤ cancellationCost r *
      Real.exp (-r * ((m : ℝ) * (k : ℝ)^2)) := by
  have hk' : 0 < k := by omega
  have hk₂ : 4 ≤ k^2 := by nlinarith
  have h₄ : (4 : ℝ) ≤ (k : ℝ)^2 := by exact_mod_cast hk₂
  have hw := h₄.trans (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast hm : (1 : ℝ) ≤ m))
  rw [primeReading_eq_run hk', ← block_width hk' m]
  exact runReading_gap hRH hr hg hk₂ (by simpa using hs) (by rwa [block_width hk'])

/-- Uniform in every positive order from k = 2. The ordinate estimate
used in this specialization is internal to RiemannResearch. -/
theorem primeReading_exponential (hRH : RiemannHypothesis)
    {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    |primeReading k m - 1/2| ≤ cancellationCost (1/4) *
      Real.exp (-((m : ℝ)*(k : ℝ)^2)/4) := by
  have hg (z : PositiveZero) : 4*((1 : ℝ)/4) ≤ z.1.im^2 := by
    have hi := one_lt_im_of_positive_zero
      (positive_zero_in_strip z.2.1 z.2.2) z.2.2
    nlinarith
  have hs : 10*((1 : ℝ)/4) ≤ (k : ℝ)^2 := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  rw [show -((m : ℝ)*(k : ℝ)^2)/4 = -(1/4)*((m : ℝ)*(k : ℝ)^2) by ring]
  exact primeReading_gap hRH (by norm_num) hg hk hs hm

/-- One threshold works simultaneously for all orders and hence for
all strides, offsets and finite widths. -/
theorem centered_primeReading_sharp (hRH : RiemannHypothesis) {a : ℝ}
    (ha : a < 1/4) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m →
      |primeReading k m - 1/2| < Real.exp (-a*((m : ℝ)*(k : ℝ)^2)) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hp := sub_pos.mpr ha
  have hlim := Real.tendsto_exp_atTop.comp (ht.const_mul_atTop hp)
  filter_upwards [eventually_ge_atTop 2, hlim.eventually_gt_atTop (cancellationCost (1/4))]
    with k hk he m hm
  refine (primeReading_exponential hRH hk hm).trans_lt ?_
  refine (mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le ?_
  change Real.exp ((1/4-a)*(k : ℝ)^2) * _ ≤ _
  rw [← Real.exp_add,Real.exp_le_exp]
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (sq_nonneg (k : ℝ)) h₁) hp.le]

/-- Direct estimate for the finite sum over rational primes. The
positive w/16 in the normalizer has already been paid. -/
theorem finiteGaussianPrimes_cancellation (hRH : RiemannHypothesis)
    {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    let x := (m : ℝ) * (k : ℝ)^4
    let w := (m : ℝ) * (k : ℝ)^2
    |finiteGaussianPrimes k m - (Real.exp (x+w/4) - Real.exp (x/2+w/16)/2)| ≤
      cancellationCost (1/4) * Real.exp (x/2 - 3*w/16) := by
  intro x w
  let B := Real.exp (x/2 + w/16)
  have hp : 0 < B := Real.exp_pos _
  have he := primeReading_exponential hRH hk hm
  change |(Real.exp (x+w/4) - finiteGaussianPrimes k m) / B - 1/2| ≤
    cancellationCost (1/4) * Real.exp (-w/4) at he
  have hr := mul_le_mul_of_nonneg_right he (abs_nonneg B)
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hr
  rw [show finiteGaussianPrimes k m - (Real.exp (x+w/4) - Real.exp (x/2+w/16)/2) =
    -((Real.exp (x+w/4) - finiteGaussianPrimes k m) - 1/2 * B) by unfold B; ring,abs_neg]
  refine hr.trans (le_of_eq ?_)
  rw [abs_of_pos hp, mul_assoc]
  unfold B
  rw [← Real.exp_add,show -w/4 + (x/2+w/16) = x/2 - 3*w/16 by ring]

/-- The proposed log-log tolerance, simultaneously for all X scales
in every large window and every width function. -/
theorem all_loglog_windows (hRH : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℕ → ℕ,
      ManyAt W (1 / Real.log (Real.log (X : ℝ))) X X := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [manyAt_of_RH hRH,ht.eventually_ge_atTop 1] with X hX ht' W
  exact hX W _ (div_nonneg zero_le_one (Real.log_nonneg ht')) _ le_rfl

#print axioms finiteGaussianPrimes_cancellation
#print axioms centered_primeReading_sharp
#print axioms all_loglog_windows

open Lean in
run_cmd do
  for decl in [``twoScaleTrace_identity, ``twoScaleTrace_exponential, ``runReading_gap,
               ``primeReading_gap, ``primeReading_exponential, ``centered_primeReading_sharp,
               ``finiteGaussianPrimes_cancellation, ``all_loglog_windows] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.GaussianPrimePowerTest
