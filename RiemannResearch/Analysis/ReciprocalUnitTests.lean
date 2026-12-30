import RiemannResearch.Analysis.UnitProbeReconstruction
import RiemannResearch.Analysis.XiPoissonSinePalm
import RiemannResearch.Analysis.SinePoissonIntegrability
import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Probability.SineProcessExistence
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.DistinctProbeProducts
import RiemannResearch.Analysis.XiPoissonInversion
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Analysis.XiOverlapProfiles
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.XiPoissonJoint
import RiemannResearch.Analysis.PoissonWindowLaplace
import RiemannResearch.Probability.OrderedPalmPositions
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint unit tests at reciprocal heights

Source: Write Up Theorems Recommended, combination reciprocal-unit-tests
(2026-12-30), for the comparison argument. All occurrences and the
reciprocal weights are retained. No convergence to the sine law is assumed
for the comparison or the equivalence.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
open LiCriterion (NontrivialZero)

namespace RiemannResearch.Analysis.UnitProbe
open XiOverlap MontgomeryPositiveGap AriasRodgersHeight PoissonWindow
open RiemannResearch.Probability.OrderedPalm

def reciprocalReading (T u : ℝ) (q : Center) : ℝ :=
  ∑' ρ : NontrivialZero, reciprocalTerm (unfoldingScale T) u (loc q) ρ

def distortion (T : ℝ) := 2 / (unfoldingScale T * T)

def reciprocalError (d : ℝ) := (d + d^2) / (Real.exp 1 * (1-d))

/-- The sharp scalar maximum of z exp(-z) gives the factor 1/e. -/
theorem laplace_scalar {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hd' : d < 1)
    (lo : (1-d)*a ≤ b) (hi : b ≤ (1+d+d^2)*a) :
    |Real.exp (-b) - Real.exp (-a)| ≤ (d+d^2)*a*Real.exp (-((1-d)*a)) ∧
    (d+d^2)*a*Real.exp (-((1-d)*a)) ≤ reciprocalError d := by
  have small (x y : ℝ) (hx : (1-d)*a ≤ x) (hxy : y-x ≤ (d+d^2)*a) :
      Real.exp (-x) - Real.exp (-y) ≤ (d+d^2)*a*Real.exp (-((1-d)*a)) := by
    calc
      _ = (1 - Real.exp (x-y)) * Real.exp (-x) := by
        rw [sub_mul,one_mul,← Real.exp_add,show x-y + -x = -y by ring]
      _ ≤ (d+d^2)*a * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (x-y)]) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx)) (by positivity)
  constructor
  · exact abs_sub_le_iff.mpr ⟨small b a lo (by nlinarith [mul_nonneg (sq_nonneg d) ha]),
      small a b (by nlinarith) (by linarith)⟩
  · have hx : 0 < 1-d := by linarith
    have h : (1-d)*a * Real.exp (-((1-d)*a)) * Real.exp 1 ≤ 1 := by
      have e : (1-d)*a ≤ Real.exp ((1-d)*a - 1) := by
        linarith [Real.add_one_le_exp ((1-d)*a - 1)]
      calc
        _ ≤ Real.exp ((1-d)*a - 1) * Real.exp (-((1-d)*a)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity))
            (by positivity)
        _ = 1 := by rw [← Real.exp_add,← Real.exp_add,
          show (1-d)*a - 1 + -((1-d)*a) + 1 = 0 by ring,Real.exp_zero]
    apply (le_div_iff₀ (mul_pos (Real.exp_pos 1) hx)).mpr
    calc
      _ = (d+d^2) * ((1-d)*a * Real.exp (-((1-d)*a)) * Real.exp 1) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h

private theorem xi_nonneg (rh : RiemannHypothesis) {T : ℝ} (hT : 1 < T) (u : ℝ) (q : Center) :
    0 ≤ xiReading T u q := by
  rw [xiReading_eq rh hT]
  exact (actual T).value_nonneg _ _

theorem reciprocal_bracket (rh : RiemannHypothesis) {T u : ℝ} (hT : 1 < T) (hu : T ≤ u)
    (q : Center) :
    (1-distortion T)*xiReading T u q ≤ reciprocalReading T u q ∧
    reciprocalReading T u q ≤ (1+distortion T+(distortion T)^2)*xiReading T u q := by
  have hTp := zero_lt_one.trans hT
  have hu' := hTp.trans_le hu
  have hL := DyadicAnchoredSinePairs.scale_pos hT
  let E := (1+(loc q)^2)/(unfoldingScale T*u)
  have hq0 : 0 < loc q := by unfold loc; exact_mod_cast q.property.1
  have hq1 : loc q < 1 := by unfold loc; exact_mod_cast q.property.2
  have hE : E ≤ distortion T := by
    unfold E distortion
    exact div_le_div₀ (by positivity) (by nlinarith) (by positivity)
      (mul_le_mul_of_nonneg_left hu hL.le)
  have hE0 : 0 ≤ E := by unfold E; positivity
  have hb := (literal_reciprocal rh hL hu' (loc q)).2
  have hY := xi_nonneg rh hT u q
  constructor
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hE 1) hY).trans hb.1
  · exact hb.2.trans (mul_le_mul_of_nonneg_right
      (show 1+E+E^2 ≤ 1+distortion T+(distortion T)^2 by nlinarith) hY)

variable {J : Type} (s : Finset J) (q : J → Center) (w : J → ℝ)

/-- Uniform in the number of centers, repeats and all nonnegative weights. -/
theorem reciprocal_pointwise (rh : RiemannHypothesis) {T u : ℝ} (hT : 1 < T) (hu : T ≤ u)
    (hd : distortion T < 1) (hw : ∀ i, 0 ≤ w i) :
    |Real.exp (-(∑ i ∈ s, w i * reciprocalReading T u (q i))) -
     Real.exp (-(∑ i ∈ s, w i * xiReading T u (q i)))| ≤ reciprocalError (distortion T) := by
  have hL := DyadicAnchoredSinePairs.scale_pos hT
  have hTp := zero_lt_one.trans hT
  have hd0 : 0 ≤ distortion T := by unfold distortion; positivity
  have hY := xi_nonneg rh hT u
  have hh := reciprocal_bracket rh hT hu
  have h := laplace_scalar
    (a := ∑ i ∈ s, w i * xiReading T u (q i))
    (b := ∑ i ∈ s, w i * reciprocalReading T u (q i))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hY (q i))) hd0 hd
    (by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hh (q i)).1 (hw i))
    (by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm _ (w i)]
      exact mul_le_mul_of_nonneg_left (hh (q i)).2 (hw i))
  exact h.1.trans h.2

private theorem reciprocal_measurable (T : ℝ) (q : Center) :
    Measurable fun u => reciprocalReading T u q := by
  unfold reciprocalReading
  apply Measurable.tsum
  intro ρ
  unfold reciprocalTerm K
  fun_prop

private theorem reciprocal_nonneg (T u : ℝ) (q : Center) :
    0 ≤ reciprocalReading T u q := by
  apply tsum_nonneg
  intro ρ
  unfold reciprocalTerm K
  positivity

private theorem integrable_test (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Y : ℝ → Center → ℝ) (hm : ∀ x, Measurable fun u => Y u x)
    (hp : ∀ u x, 0 ≤ Y u x) (hw : ∀ i, 0 ≤ w i) :
    Integrable (fun u => Real.exp (-(∑ i ∈ s, w i * Y u (q i)))) μ := by
  have m : Measurable (fun u => ∑ i ∈ s, w i * Y u (q i)) :=
    s.measurable_fun_sum (f := fun i u => w i * Y u (q i)) fun i _ => measurable_const.mul (hm (q i))
  refine (integrable_const (1:ℝ)).mono' m.neg.exp.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hp u (q i))))

/-- Both transforms use exactly the same physical height measure. -/
theorem reciprocal_transform_bound (rh : RiemannHypothesis) {T : ℝ} (hT : 1 < T)
    (hd : distortion T < 1) (hw : ∀ i, 0 ≤ w i) :
    |transform (heightMeasure T) (reciprocalReading T) s q w -
     transform (heightMeasure T) (xiReading T) s q w| ≤ reciprocalError (distortion T) := by
  letI := heightMeasure_probability (zero_lt_one.trans hT)
  have hr := integrable_test s q w (heightMeasure T) (reciprocalReading T)
    (reciprocal_measurable T) (reciprocal_nonneg T) hw
  have hx := integrable_test s q w (heightMeasure T) (xiReading T)
    (by
      rw [xiReading_eq rh hT]
      exact fun x => (actual T).measurable_value (basis x)) (xi_nonneg rh hT) hw
  have hu : ∀ᵐ u ∂heightMeasure T, u ∈ Ioo T (2*T) := by
    have h : ∀ᵐ u ∂volume.restrict (Ioo T (2*T)), u ∈ Ioo T (2*T) :=
      ae_restrict_mem measurableSet_Ioo
    rw [ae_iff] at h ⊢
    rw [heightMeasure,Measure.smul_apply,smul_eq_mul,h,mul_zero]
  rw [transform,transform,← integral_sub hr hx,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono_ae (hr.sub hx).norm
    (integrable_const (reciprocalError (distortion T))) (by
      filter_upwards [hu] with u hU
      simp only [Pi.sub_apply,Real.norm_eq_abs]
      exact reciprocal_pointwise s q w rh hT hU.1.le hd hw)
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

theorem distortion_zero : Tendsto distortion atTop (𝓝 0) := by
  have hL : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  exact (tendsto_const_nhds (x := (2:ℝ))).div_atTop (hL.atTop_mul_atTop₀ tendsto_id)

theorem reciprocalError_zero : Tendsto (fun T => reciprocalError (distortion T)) atTop (𝓝 0) := by
  have h : ContinuousAt reciprocalError 0 := by
    unfold reciprocalError
    exact (continuousAt_id.add (continuousAt_id.pow 2)).div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by simp <;> positivity)
  simpa [Function.comp_def,reciprocalError] using h.tendsto.comp distortion_zero

/-- The family may grow arbitrarily with T. -/
theorem reciprocal_transform_zero (rh : RiemannHypothesis) (S : ℝ → Finset J)
    (Q : ℝ → J → Center) (W : ℝ → J → ℝ) (hw : ∀ T i, 0 ≤ W T i) :
    Tendsto (fun T => transform (heightMeasure T) (reciprocalReading T) (S T) (Q T) (W T) -
      transform (heightMeasure T) (xiReading T) (S T) (Q T) (W T)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ reciprocalError_zero
  filter_upwards [eventually_gt_atTop (1:ℝ),distortion_zero.eventually (gt_mem_nhds zero_lt_one)]
    with T hT hd
  rw [Real.norm_eq_abs]
  exact reciprocal_transform_bound _ _ _ rh hT hd (hw T)

/-- The comparison target is unchanged, including the ordinary sine law. -/
def ReciprocalUnitLimit (P : Measure Config) : Prop :=
  ∀ s : Finset Center,
    Tendsto (fun T => transform (heightMeasure T) (reciprocalReading T) s id (fun _ => 1))
      atTop (𝓝 (transform P (response sineCloud) s id (fun _ => 1)))

theorem reciprocal_iff_unit (rh : RiemannHypothesis) (P : Measure Config) :
    ReciprocalUnitLimit P ↔ UnitLimit P := by
  have h (s : Finset Center) := reciprocal_transform_zero rh (fun _ => s)
    (fun _ => id) (fun _ _ => 1) (fun _ _ => zero_le_one)
  constructor
  · intro hr s
    simpa only [sub_sub_cancel,sub_zero] using (hr s).sub (h s)
  · intro hx s
    simpa only [sub_add_cancel,zero_add] using (h s).add (hx s)

/-- Convergence of the reciprocal tests suffices to recover the whole
joint Laplace law on actual ordinates. The convergence itself remains open. -/
theorem jointLaplace_of_reciprocal (rh : RiemannHypothesis)
    (h : ReciprocalUnitLimit ordinarySine) : JointLaplace ordinarySine := by
  obtain ⟨law,hc⟩ := ordinarySine_spec
  exact jointLaplace_of_unit rh (sine_finite law hc)
    ((reciprocal_iff_unit rh ordinarySine).mp h)

#print axioms reciprocal_transform_bound
#print axioms reciprocal_transform_zero
#print axioms reciprocal_iff_unit
#print axioms jointLaplace_of_reciprocal

end RiemannResearch.Analysis.UnitProbe
