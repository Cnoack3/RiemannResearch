/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualConreyBaluyotDensity
import RiemannResearch.Analysis.ConreyBaluyotGaussianEstermann
import RiemannResearch.Analysis.GaussianWindow

/-!
# A center-averaged rational-twist criterion for the actual dyadic moment

The smoothing and the rational twists are those of S. A. C. Baluyot,
*On the zeros of Riemann's zeta-function* (2017), §§3.3, 3.6. The exact
source-tail subtraction below permits the center estimates to be aggregated
before imposing the arithmetic bound. The width and ray angle may vary.
The equivalence is a reduction; the uniform arithmetic saving is an input.
-/

noncomputable section
open Complex Set MeasureTheory
namespace RiemannResearch.Analysis.ConreyBaluyot

/-- Integrate the finite-source Gaussian moment over all padded centers. -/
def averagedDyadicGaussianCore (σ y ε l Δ T : ℝ) : ℝ :=
  ∫ u in (T - Δ * Real.log T)..(2 * T + Δ * Real.log T),
    Real.truncatedGaussianMoment (1 / Δ ^ 2)
      (fun t => ‖mollifiedZeta σ y ε ((l : ℂ) + (t : ℂ) * I)‖ ^ 2) T (2 * T) u

/-- The exact signed twist integral, with the original pole residue and the
whole-line Gaussian source mass exterior to the dyadic interval. Each center
can use its own ray angle. No measurability assumption on that choice is needed. -/
theorem averagedDyadicGaussianCore_eq_estermann (σ ε : ℝ) {y l Δ T : ℝ}
    (hy : 0 < y) (hl : 1 / 4 ≤ l) (hl1 : l < 1) (hΔ : 0 < Δ) (hT : 0 ≤ T)
    (angle : ℝ → ℝ) (ha : ∀ u, angle u ∈ Ioo 0 Real.pi) :
    averagedDyadicGaussianCore σ y ε l Δ T =
      ∫ u in (T - Δ * Real.log T)..(2 * T + Δ * Real.log T),
        (mollifiedGaussianEstermannValue σ y ε l Δ u (angle u) -
          ((2 * Real.sqrt Real.pi / Δ : ℝ) : ℂ) * mollifiedGaussianPoleCoeff σ y ε l Δ u).re -
        ∫ t in (Ioc T (2 * T))ᶜ, Real.gaussianDensity (1 / Δ ^ 2) (t - u) *
          ‖mollifiedZeta σ y ε ((l : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  unfold averagedDyadicGaussianCore
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [← mollifiedGaussianMoment_eq_estermann σ ε u hy (by linarith) hl1 hΔ (ha u),
    Complex.ofReal_re, mollifiedGaussianMoment_source_tail_identity σ y ε hl hl1.ne hΔ hT]
  ring

/-- The positive missing mass costs at most a relative Gaussian tail,
independent of the positive width even when that width varies with both parameters. -/
theorem averagedDyadicGaussianCore_bounds (σ y ε l : ℝ) {Δ T : ℝ}
    (hΔ : 0 < Δ) (hT : 1 ≤ T) :
    (1 - Real.sqrt 2 * Real.exp (-(Real.log T) ^ 2 / 2)) *
        mollifiedSecondMoment σ y ε l T (2 * T) ≤ averagedDyadicGaussianCore σ y ε l Δ T ∧
    averagedDyadicGaussianCore σ y ε l Δ T ≤ mollifiedSecondMoment σ y ε l T (2 * T) := by
  let f : ℝ → ℝ := fun t => ‖mollifiedZeta σ y ε ((l : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hpos : 0 < T := by linarith
  have hf : ContinuousOn f (uIcc T (2 * T)) :=
    (continuousOn_mollifiedZeta_vertical σ y ε l hpos (by linarith)).norm.pow 2
  have hpad : 0 ≤ Δ * Real.log T := mul_nonneg hΔ.le (Real.log_nonneg hT)
  have hb := Real.gaussianWindow_remainder_bounds (A := T - Δ * Real.log T)
    (B := 2 * T + Δ * Real.log T) (H := Δ * Real.log T) (a := 1 / Δ ^ 2)
    (u := T) (v := 2 * T) (by positivity) hpad (by linarith)
    (by linarith) (by linarith) hf (fun t _ => sq_nonneg _)
  rw [Real.gaussian_padding_log_identity hΔ] at hb
  have he := mollifiedSecondMoment_gaussian_identity σ y ε l Δ (Δ * Real.log T) hpos
  change mollifiedSecondMoment σ y ε l T (2 * T) = averagedDyadicGaussianCore σ y ε l Δ T + _ at he
  change 0 ≤ _ ∧ _ ≤ _ * mollifiedSecondMoment σ y ε l T (2 * T) at hb
  dsimp only [f] at hb
  constructor <;> nlinarith only [he, hb.1, hb.2]

/-- An uncorrected whole-line center average also suffices. The nonnegative
integral formulation needs no separate integrability hypothesis for that average. -/
theorem averagedDyadicGaussianCore_le_wholeLine_centerMass (σ y ε : ℝ) {l Δ T : ℝ}
    (hl : 1 / 4 ≤ l) (hl1 : l ≠ 1) (hΔ : 0 < Δ) (hT : 1 ≤ T) :
    ENNReal.ofReal (averagedDyadicGaussianCore σ y ε l Δ T) ≤
      ∫⁻ u in Ioc (T - Δ * Real.log T) (2 * T + Δ * Real.log T),
        ENNReal.ofReal (mollifiedGaussianMoment σ y ε l Δ u) := by
  let f : ℝ → ℝ := fun t => ‖mollifiedZeta σ y ε ((l : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hf : Continuous f := (continuous_mollifiedZeta_vertical_of_ne_one σ y ε hl1).norm.pow 2
  have htv : T ≤ 2 * T := by linarith
  have hpad := mul_nonneg hΔ.le (Real.log_nonneg hT)
  have hab : T - Δ * Real.log T ≤ 2 * T + Δ * Real.log T := by linarith
  have hc : Continuous (Real.truncatedGaussianMoment (1 / Δ ^ 2) f T (2 * T)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (show Continuous (fun p : ℝ × ℝ => Real.gaussianDensity (1 / Δ ^ 2) (p.2 - p.1) * f p.2) from
        ((Real.continuous_gaussianDensity _).comp (continuous_snd.sub continuous_fst)).mul
          (hf.comp continuous_snd)) T (2 * T)
  have hn (u : ℝ) : 0 ≤ Real.truncatedGaussianMoment (1 / Δ ^ 2) f T (2 * T) u :=
    intervalIntegral.integral_nonneg htv (fun t _ => mul_nonneg
      (Real.gaussianDensity_nonneg _ _) (sq_nonneg _))
  unfold averagedDyadicGaussianCore
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
    ((hc.intervalIntegrable _ _).1) (Filter.Eventually.of_forall hn)]
  apply lintegral_mono
  intro u
  exact ENNReal.ofReal_le_ofReal (Real.truncatedGaussianMoment_le htv (fun t => sq_nonneg _)
    (integrable_mollifiedGaussianMoment σ y ε hl hl1 hΔ u))

/-- At one height a corrected center budget recovers the same dyadic power
for every exponent w ≤ q. The price depends only on the budget coefficient. -/
theorem mollifiedSecondMoment_le_of_averagedDyadicGaussianCore (σ y ε l : ℝ)
    {T Δ w q C : ℝ} (ht : 1 < T) (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (hq : 2 ≤ q) (hw : w ≤ q) (hlog : 2 * q ≤ Real.log T)
    (hm : averagedDyadicGaussianCore σ y ε l Δ T ≤ T + C * T ^ (1 - w)) :
    mollifiedSecondMoment σ y ε l T (2 * T) ≤ T + 2 * (C + 2) * T ^ (1 - w) := by
  have hpos : 0 < T := zero_lt_one.trans ht
  have hT2 : 2 ≤ T := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hb := (averagedDyadicGaussianCore_bounds σ y ε l hΔ ht.le).1
  let L := Real.sqrt 2 * Real.exp (-(Real.log T) ^ 2 / 2)
  have hroot : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hL : L ≤ 2 * T ^ (-q) := mul_le_mul hroot
    (Real.exp_neg_log_sq_le_rpow hpos (by linarith) hlog) (Real.exp_nonneg _) (by norm_num)
  have hLhalf : L ≤ 1 / 2 := calc
    _ ≤ 2 * T ^ (-q) := hL
    _ ≤ 2 * T ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (by norm_num)
    _ ≤ 2 * (2 : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hT2 (by norm_num)) (by norm_num)
    _ = 1 / 2 := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num [Real.rpow_two]
  have hLT : L * T ≤ 2 * T ^ (1 - w) := calc
    _ ≤ (2 * T ^ (-q)) * T := mul_le_mul_of_nonneg_right hL hpos.le
    _ = 2 * T ^ (1 + (-q)) := by rw [Real.rpow_add hpos, Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (by norm_num)
  change (1 - L) * mollifiedSecondMoment σ y ε l T (2 * T) ≤ _ at hb
  have hnorm := hb.trans hm
  have hmul := mul_le_mul_of_nonneg_right hLhalf
    (show 0 ≤ 2 * (C + 2) * T ^ (1 - w) by positivity)
  apply le_of_mul_le_mul_left (a := 1 - L) _ (by linarith : 0 < 1 - L)
  nlinarith only [hnorm, hLT, hmul]

/-- One positive width may be chosen after both the height and the evaluation line. -/
def UniformAveragedDyadicGaussianCore (θ ε : ℝ) : Prop :=
  ∃ η C H : ℝ, 0 < η ∧ 0 ≤ C ∧ 1 < H ∧
    ∀ T : ℝ, H ≤ T → ∀ σ : ℝ,
      1 / 2 + 1 / Real.log (T ^ θ) ≤ σ → σ ≤ 1 / 2 + η →
      ∃ Δ : ℝ, 0 < Δ ∧ averagedDyadicGaussianCore σ (T ^ θ) ε σ Δ T ≤
        T + C * T ^ (1 - (2 * θ) * (σ - 1 / 2))

/-- The same strip and power saving suffice. No exponent for the width, no
pointwise bound at centers, and no extra integrability condition are required. -/
theorem uniformDyadicMollifiedMoment_iff_averagedGaussianCore {θ ε : ℝ} (hθ : 0 < θ) :
    UniformDyadicMollifiedMoment θ ε ↔ UniformAveragedDyadicGaussianCore θ ε := by
  constructor
  · rintro ⟨η, C, H, hη, hC, hH, hm⟩
    refine ⟨η, C, H, hη, hC, hH, ?_⟩
    intro T hT σ hlo hhi
    exact ⟨1, zero_lt_one, (averagedDyadicGaussianCore_bounds σ (T ^ θ) ε σ
      zero_lt_one (hH.le.trans hT)).2.trans (hm T hT σ hlo hhi)⟩
  · rintro ⟨η, C, H, hη, hC, hH, hm⟩
    let q : ℝ := max 2 (2 * θ * η)
    refine ⟨η, 2 * (C + 2), max H (Real.exp (2 * q)), hη, by positivity,
      hH.trans_le (le_max_left _ _), ?_⟩
    intro T hT σ hlo hhi
    have hh := (le_max_left H (Real.exp (2 * q))).trans hT
    have ht : 1 < T := hH.trans_le hh
    have hlog : 2 * q ≤ Real.log T := by
      rw [← Real.log_exp (2 * q)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
    have hq : 2 ≤ q := le_max_left _ _
    obtain ⟨Δ, hΔ, hm'⟩ := hm T hh σ hlo hhi
    let w := (2 * θ) * (σ - 1 / 2)
    have hw : w ≤ q := (mul_le_mul_of_nonneg_left (by linarith : σ - 1 / 2 ≤ η)
      (by positivity : 0 ≤ 2 * θ)).trans (le_max_right _ _)
    exact mollifiedSecondMoment_le_of_averagedDyadicGaussianCore σ (T ^ θ) ε σ
      ht hΔ hC hq hw hlog hm'

#print axioms averagedDyadicGaussianCore_eq_estermann
#print axioms averagedDyadicGaussianCore_bounds
#print axioms averagedDyadicGaussianCore_le_wholeLine_centerMass
#print axioms mollifiedSecondMoment_le_of_averagedDyadicGaussianCore
#print axioms uniformDyadicMollifiedMoment_iff_averagedGaussianCore

end RiemannResearch.Analysis.ConreyBaluyot
