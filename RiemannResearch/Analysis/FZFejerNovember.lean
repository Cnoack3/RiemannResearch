import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.MontgomeryFormFactor
import RiemannResearch.Analysis.MontgomeryGaussianSmoothing
import RiemannResearch.Analysis.MontgomeryFejerDensity
import RiemannResearch.Analysis.BandSpectral
import Mathlib.Tactic

/-!
# What the November lower bounds give for strictly positive gaps

The external inputs are separated from the finite and limiting deductions.
The first is a moment of Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh,
https://arxiv.org/pdf/2306.04799, Theorem 1 under RH, including the spike.
The second is the uniform line in Aquila, Theorem 2,
https://hexagonmath.org/pdf/2611.01021v1, or Rezvanian and Shah Hosseini,
https://hexagonmath.org/pdf/2611.01245v2, (1.5) and Theorem 1.2(i).
These analytic sources are not Lean providers. Their lower bounds give an
upper estimate for the loss. The criterion requires its lower estimate.
-/

noncomputable section
open Filter Set MeasureTheory
namespace RiemannResearch.Analysis.AnnularPairs
open MontgomeryFormFactor MontgomeryGaussianSmoothing MontgomeryPrimeTrace

def rampMomentLower : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, 2*r - 2/3 - ε ≤
      ∫ x in (0:ℝ)..1, 2*(r-x) * formFactor T x

def lineLower (A B : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop,
    ∀ x ∈ Icc (1:ℝ) B, 3/2 - (1-A)*x - η ≤ formFactor T x

def novemberMass : ℝ := 44548373832351069542440 / 10^27

def lineCost (A r : ℝ) := (1/2-A)*(r-1)^2 + (1-A)*(r-1)^3/3

theorem weighted_tent (T : ℝ) {r : ℝ} (hr : 0 < r) :
    r^2 * fejerFormFactor T r =
      ∫ x in (0:ℝ)..r, 2*(r-x) * formFactor T x := by
  have hc : Continuous (fun x => (1-|x|/r) * formFactor T x) :=
    (by fun_prop : Continuous (fun x : ℝ => 1-|x|/r)).mul (continuous_formFactor T)
  rw [fejerFormFactor, fold_spectral_integral _ _ hc,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hr.le] at hx
  simp only [abs_neg, formFactor_even, abs_of_nonneg hx.1]
  field_simp
  ring

private theorem line_integral (r A η : ℝ) :
    (∫ x in (1:ℝ)..r, 2*(r-x) * (3/2 - (1-A)*x - η)) =
      (r-1)^2 - lineCost A r - η*(r-1)^2 := by
  let p := fun x : ℝ => (3/2-η)*(2*r*x-x^2) - (1-A)*(r*x^2-2/3*x^3)
  have hp (x : ℝ) : HasDerivAt p (2*(r-x) * (3/2 - (1-A)*x - η)) x := by
    have h := ((((hasDerivAt_id x).const_mul (2*r)).sub
      ((hasDerivAt_id x).pow 2)).const_mul (3/2-η)).sub
      (((((hasDerivAt_id x).pow 2).const_mul r).sub
        (((hasDerivAt_id x).pow 3).const_mul (2/3))).const_mul (1-A))
    convert h using 1 <;> first | rfl | (simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold p lineCost
  ring

theorem loss_upper_of_line (hRH : RiemannHypothesis) (hl : rampMomentLower)
    {A B : ℝ} (hf : lineLower A B) {r ε : ℝ} (hr : 1 ≤ r) (hb : r ≤ B)
    (hr' : r < 2) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, dyadicLoss T r ≤ lossModel r + lineCost A r + ε := by
  have hp : 0 < r := by linarith
  filter_upwards [hl r hr _ (by positivity : 0 < ε/4), hf _ (by positivity : 0 < ε/4),
    subunit_tent_upper hRH (half_pos hp) (by linarith) (by positivity : 0 < ε/8),
    eventually_gt_atTop (1:ℝ)] with T hlT hfT hu ht
  have hi : Continuous (fun x => 2*(r-x) * formFactor T x) :=
    (by fun_prop : Continuous (fun x : ℝ => 2*(r-x))).mul (continuous_formFactor T)
  have hh : (∫ x in (1:ℝ)..r, 2*(r-x) * (3/2 - (1-A)*x - ε/4)) ≤
      ∫ x in (1:ℝ)..r, 2*(r-x) * formFactor T x := by
    refine intervalIntegral.integral_mono_on hr
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hi.intervalIntegrable _ _) ?_
    intro x hx
    exact mul_le_mul_of_nonneg_left (hfT x ⟨hx.1,hx.2.trans hb⟩)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))
  rw [line_integral] at hh
  have hw := mul_le_mul_of_nonneg_left (weighted_le_plain ht hp) (sq_nonneg r)
  rw [weighted_tent T hp, ← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 1) (hi.intervalIntegrable 1 r)] at hw
  change _ ≤ tentPower T r at hw
  have hq : (r-1)^2 ≤ 1 := by nlinarith
  rw [dyadicLoss, lossModel, show tentModel r = r^2 + 1/3 from if_neg (not_lt.mpr hr)]
  linarith only [hu,hlT,hh,hw,mul_le_mul_of_nonneg_left hq he.le]

theorem november_loss_upper (hRH : RiemannHypothesis) (hl : rampMomentLower)
    (hf : lineLower novemberMass (500000 / 499973)) {r ε : ℝ} (hr : 1 ≤ r)
    (hb : r ≤ 500000 / 499973) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, dyadicLoss T r ≤ lossModel r + lineCost novemberMass r + ε :=
  loss_upper_of_line hRH hl hf hr hb (by linarith) he

/-- Even at the outer endpoint the permitted overshoot is less than
1.459e-9. This is a bound in the opposite direction to DyadicLossLower. -/
theorem november_cost_endpoint :
    0 < lineCost novemberMass (500000 / 499973) ∧
    lineCost novemberMass (500000 / 499973) < 1459 / 10^12 := by
  norm_num [lineCost, novemberMass]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.november_loss_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms november_loss_upper

end RiemannResearch.Analysis.AnnularPairs
