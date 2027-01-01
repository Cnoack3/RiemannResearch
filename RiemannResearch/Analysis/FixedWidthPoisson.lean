import RiemannResearch.Analysis.ReciprocalUnitTests
import RiemannResearch.Analysis.UnitProbeReconstruction
import RiemannResearch.Analysis.WeightedPoissonRecovery
import RiemannResearch.Analysis.DistinctProbeProducts
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import RiemannResearch.Analysis.XiPoissonJoint
import RiemannResearch.Analysis.XiPoissonSinePalm
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Analysis.PoissonWindowLaplace
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.SinePoissonIntegrability
import RiemannResearch.Analysis.ActualRationalJointVoid
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Probability.OrderedPalmPositions
import RiemannResearch.Probability.SineProcessExistence
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-width Poisson tests and the full joint limit

Source: user-provided *Poisson_Fixed_Width_Recommendation.md* and
the reciprocal-unit-tests combination (2026-12-30), for the normalization,
boundary argument, polynomial estimate and height comparison.

The deterministic estimates need no zeta hypothesis. The equivalences use RH.
The last theorem takes convergence on fixed sets as a separate hypothesis.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.UnitProbe
open XiOverlap PoissonWindow AriasRodgersHeight RiemannResearch.Probability.OrderedPalm
open DyadicFirstGapContour SinePalmGapBlockSieve PrimeCountingWindow

namespace Weighted

/-- In the chart y ↦ pt (y-b), the inverse denominator is the ratio of
the complex unit kernel to the weight centered at b. -/
theorem den_shift (b y : ℝ) (z : ℂ) :
    den (z-b) (pt (y-b)) = (1 + (z-y)^2) * (K 1 (b-y) : ℂ) := by
  rw [den_pt, Complex.ofReal_sub, sub_sub_sub_cancel_right]
  simp [w, K, show ((y : ℂ) - b)^2 = ((b : ℂ) - y)^2 by ring]

/-- The boundary formula with any reference center b, including 1/2.
At an atom weighted by K₁(b-u) the factor on the right cancels the weight. -/
theorem boundary_shift (μ : M) (b u : ℝ) :
    Tendsto (fun t : ℝ => ((1-t^2 : ℝ) : ℂ) * field μ (line u t - b)) (𝓝[<] 1)
      (𝓝 (((μ : Measure Space).real {pt (u-b)} : ℂ) * ((1+(b-u)^2 : ℝ) : ℂ))) := by
  have hl (t : ℝ) : line u t - b = line (u-b) t := by
    unfold line
    push_cast
    ring
  simp_rw [hl]
  simpa [w, show ((u : ℂ) - b)^2 = ((b : ℂ) - u)^2 by ring] using boundary μ (u-b)

/-- With the weighted labels and any finite escaped mass, the boundary
limit is the sum of all multiplicities at u. The formula uses no simplicity
assumption. The measure equality fixes the chart and the normalization. -/
theorem boundary_multiplicity {ι : Type} [Countable ι] (y m : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (b u : ℝ)
    (hs : Summable (fun i => m i * K 1 (b-y i)))
    (μ : M) (β : ℝ≥0∞)
    (hμ : (μ : Measure Space) =
      (Measure.sum fun i => ENNReal.ofReal (m i * K 1 (b-y i)) •
        Measure.dirac (pt (y i-b))) + β • Measure.dirac far) :
    Tendsto (fun t : ℝ => ((1-t^2 : ℝ) : ℂ) * field μ (line u t - b)) (𝓝[<] 1)
      (𝓝 (((∑' i, if y i = u then m i else 0) : ℝ) : ℂ)) := by
  classical
  let F := fun i => ENNReal.ofReal (m i * K 1 (b-y i)) • Measure.dirac (pt (y i-b))
  let a := fun i => (if y i = u then m i else 0) * K 1 (b-u)
  have ha (i : ι) : 0 ≤ a i := by
    unfold a
    refine mul_nonneg ?_ (K_pos one_pos _).le
    split
    · exact hm i
    · exact le_rfl
  have has : Summable a := by
    refine Summable.of_nonneg_of_le ha ?_ hs
    intro i
    by_cases h : y i = u
    · simp [a,h]
    · simpa [a,h] using mul_nonneg (hm i) (K_pos one_pos (b-y i)).le
  have hF (i : ι) : F i {pt (u-b)} = ENNReal.ofReal (a i) := by
    by_cases h : y i = u
    · simp [F,a,h,Measure.dirac_apply' _ (measurableSet_singleton _)]
    · have hn : pt (y i-b) ≠ pt (u-b) := fun he => h (by linarith [pt_inj he])
      simp [F,a,h,Measure.dirac_apply' _ (measurableSet_singleton _),hn]
  have hmass : (μ : Measure Space).real {pt (u-b)} =
      (∑' i, if y i = u then m i else 0) * K 1 (b-u) := by
    rw [measureReal_def,hμ,Measure.add_apply,Measure.sum_apply _ (measurableSet_singleton _)]
    have hfar : (β • Measure.dirac far : Measure Space) {pt (u-b)} = 0 := by
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), (pt_ne _).symm]
    rw [hfar,add_zero]
    change (∑' i, F i {pt (u-b)}).toReal = _
    simp_rw [hF]
    rw [← ENNReal.ofReal_tsum_of_nonneg ha has, ENNReal.toReal_ofReal (tsum_nonneg ha)]
    unfold a
    rw [tsum_mul_right]
  have h := boundary_shift μ b u
  have he : K 1 (b-u) * (1+(b-u)^2) = 1 := by
    rw [K, one_pow, div_mul_cancel₀ _ (by positivity)]
  rw [hmass, ← Complex.ofReal_mul, mul_assoc, he, mul_one] at h
  exact h

end Weighted

namespace FixedWidth

/-- Summability at a single center suffices. In particular the paper's
anchor b = 1/2 and the compactification's anchor b = 0 are interchangeable. -/
theorem summable_from_anchor {ι : Type} {y m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {b : ℝ} (hs : Summable (fun i => m i * K 1 (b - y i))) (p : Probe) :
    Summable (fun i => m i * p.test (y i)) := by
  induction p with
  | add p q hp hq =>
    simp only [Probe.test, mul_add]
    exact hp.add hq
  | atom x a c ha hc =>
    let D := 2 + (1 + 2*(b-x)^2)/a^2
    have hb (v : ℝ) : K a (x-v) ≤ (a*D) * K 1 (b-v) := by
      have hD : 1+(b-v)^2 ≤ D*(a^2+(x-v)^2) := by
        have he : D*a^2 = 2*a^2 + (1+2*(b-x)^2) := by
          unfold D
          field_simp
        have hd : 2 ≤ D := by
          unfold D
          exact le_add_of_nonneg_right (by positivity)
        rw [mul_add, he]
        nlinarith [sq_nonneg ((b-x)-(x-v)), mul_le_mul_of_nonneg_right hd (sq_nonneg (x-v))]
      rw [K, K, one_pow, ← mul_div_assoc, mul_one]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hD ha.le)
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (hm i) (mul_nonneg hc (K_pos ha _).le)) ?_
      (hs.mul_left (c*(a*D)))
    intro i
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb (y i)) hc) (hm i)).trans
      (le_of_eq (by ring))

/-- A deterministic configuration is a constant cloud. The countable label
type can enumerate occurrences separately or attach masses at least one. -/
def configuration {ι : Type} (y m : ι → ℝ) (hm : ∀ i, 1 ≤ m i) : Cloud ℝ ι where
  x _ := y
  mass := m
  one_le := hm
  measurable _ := measurable_const

theorem recovers_pointwise {p : Probe} {f : C(Cube, ℝ)} (hf : Recovers p f)
    {ι : Type} [Countable ι] (y m : ι → ℝ) (hm : ∀ i, 1 ≤ m i)
    {b : ℝ} (hs : Summable (fun i => m i * K 1 (b - y i))) :
    Real.exp (-(∑' i, m i * p.test (y i))) =
      f ((readings (configuration y m hm) (Measure.dirac 0)).sample 0) := by
  have hx : (configuration y m hm).finite (Measure.dirac 0) :=
    fun q => ae_of_all _ fun _ =>
      summable_from_anchor (fun i => zero_le_one.trans (hm i)) hs q
  obtain ⟨_,hu⟩ := (hf _ _ hx).exists
  exact hu

/-- A genuine polynomial in finitely many rational coordinates, with a
single strict error bound for the entire cube of readings. -/
theorem polynomial_on_cube (p : Probe) {ε : ℝ} (he : 0 < ε) :
    ∃ (f : C(Cube, ℝ)) (H : MvPolynomial Center ℝ),
      Recovers p f ∧ ‖MvPolynomial.aeval coord H - f‖ < ε := by
  obtain ⟨f,hf⟩ := atomRecovery.probe p
  let A := (MvPolynomial.aeval coord : MvPolynomial Center ℝ →ₐ[ℝ] C(Cube, ℝ)).range
  have hA : A.SeparatesPoints := by
    intro x y h
    obtain ⟨q,hq⟩ : ∃ q, x q ≠ y q := Function.ne_iff.mp h
    have hc : coord q ∈ A := ⟨MvPolynomial.X q, MvPolynomial.aeval_X _ _⟩
    exact ⟨_, ⟨coord q,hc,rfl⟩, fun heq => hq (Subtype.ext heq)⟩
  obtain ⟨g,hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA f ε he
  obtain ⟨H,hH⟩ := g.property
  change MvPolynomial.aeval coord H = (g : C(Cube, ℝ)) at hH
  refine ⟨f,H,hf,?_⟩
  rw [hH]
  exact hg

theorem polynomial_eval (H : MvPolynomial Center ℝ) (z : Cube) :
    (MvPolynomial.aeval coord H) z = MvPolynomial.eval (fun q => coord q z) H := by
  have h : (ContinuousMap.evalAlgHom ℝ ℝ z).comp (MvPolynomial.aeval coord) =
      MvPolynomial.aeval (R := ℝ) (fun q => coord q z) := by
    ext q
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  change ((ContinuousMap.evalAlgHom ℝ ℝ z).comp (MvPolynomial.aeval coord)) H = _
  rw [h, MvPolynomial.aeval_eq_eval]

/-- The same polynomial works pointwise for every countable configuration
with finite anchor sum. A common δ strictly below ε bounds the supremum. -/
theorem uniform_polynomial (p : Probe) {ε : ℝ} (he : 0 < ε) :
    ∃ (H : MvPolynomial Center ℝ) (δ : ℝ), δ < ε ∧
      ∀ {ι : Type} [Countable ι] (y m : ι → ℝ), (∀ i, 1 ≤ m i) →
        Summable (fun i => m i * K 1 (1/2 - y i)) →
        |Real.exp (-(∑' i, m i * p.test (y i))) -
          MvPolynomial.eval (fun q => Real.exp (-(∑' i, m i * (basis q).test (y i)))) H| ≤ δ := by
  obtain ⟨f,H,hf,hH⟩ := polynomial_on_cube p he
  refine ⟨H,_,hH,?_⟩
  intro ι _ y m hm hs
  let z := (readings (configuration y m hm) (Measure.dirac 0)).sample 0
  rw [recovers_pointwise hf y m hm hs, abs_sub_comm, ← Real.norm_eq_abs]
  have h := (MvPolynomial.aeval coord H - f).norm_coe_le_norm z
  rw [ContinuousMap.sub_apply, polynomial_eval] at h
  exact h

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]

/-- One integer multi-index corresponds to one joint Laplace test.
Its empty support gives the constant term. -/
def moment (μ : Measure Ω) (Y : Ω → Center → ℝ) (d : Center →₀ ℕ) : ℝ :=
  transform μ Y d.support id (fun q => d q)

/-- The polynomial can be fixed before choosing the input law. -/
def polynomialMean (H : MvPolynomial Center ℝ) (μ : Measure Ω) (Y : Ω → Center → ℝ) :=
  ∑ d ∈ H.support, H.coeff d * moment μ Y d

private theorem sample_integrable (R : Readings Ω) [IsProbabilityMeasure R.μ]
    (f : C(Cube, ℝ)) : Integrable (fun u => f (R.sample u)) R.μ :=
  (integrable_const ‖f‖).mono' (f.continuous.measurable.comp R.meas).aestronglyMeasurable
    (ae_of_all _ fun u => f.norm_coe_le_norm (R.sample u))

theorem polynomialMean_eq (H : MvPolynomial Center ℝ) (X : Cloud Ω ι)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (readings X μ).avg (MvPolynomial.aeval coord H) = polynomialMean H μ (response X) := by
  let R := readings X μ
  have : IsProbabilityMeasure R.μ := ‹IsProbabilityMeasure μ›
  let g := fun d : Center →₀ ℕ => weighted d.support id (fun i => (d i : ℝ))
    (fun _ => by positivity)
  unfold Readings.avg polynomialMean
  have he (u : Ω) : (MvPolynomial.aeval coord H) (R.sample u) =
      ∑ d ∈ H.support, H.coeff d * g d (R.sample u) := by
    rw [polynomial_eval, MvPolynomial.eval_eq]
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg (H.coeff d * ·)
    change _ = ∏ i ∈ d.support, coord i (R.sample u) ^ (d i : ℝ)
    simp only [Real.rpow_natCast]
  change (∫ u, (MvPolynomial.aeval coord H) (R.sample u) ∂R.μ) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun d _ => (sample_integrable R (g d)).const_mul (H.coeff d))]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_const_mul, moment, weighted_transform X μ d.support id _ (fun _ => by positivity)]
  rfl

theorem mean_error {p : Probe} {f : C(Cube, ℝ)} (hf : Recovers p f)
    (H : MvPolynomial Center ℝ) (X : Cloud Ω ι)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hx : X.finite μ) :
    |X.laplace μ p - polynomialMean H μ (response X)| ≤ ‖MvPolynomial.aeval coord H - f‖ := by
  let R := readings X μ
  have : IsProbabilityMeasure R.μ := ‹IsProbabilityMeasure μ›
  let g := MvPolynomial.aeval coord H
  rw [hf.laplace X hx, ← polynomialMean_eq, abs_sub_comm, ← Real.norm_eq_abs]
  change ‖R.avg g - R.avg f‖ ≤ _
  rw [Readings.avg, Readings.avg, ← integral_sub (sample_integrable R g) (sample_integrable R f)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb := integral_mono_ae ((sample_integrable R g).sub (sample_integrable R f)).norm
    (integrable_const ‖g-f‖) (ae_of_all _ fun u => (g-f).norm_coe_le_norm (R.sample u))
  rw [integral_const, probReal_univ, one_smul] at hb
  exact hb

/-- Quantitative transfer between any two probability laws. Neither the
polynomial nor its exponents depend on either law or on height. -/
theorem finite_transfer (p : Probe) {ε : ℝ} (he : 0 < ε) :
    ∃ H : MvPolynomial Center ℝ, ∀ {Ω ι Ξ κ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
      [Countable ι] [Countable κ] (X : Cloud Ω ι) (Y : Cloud Ξ κ)
      {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      X.finite μ → Y.finite ν →
      |X.laplace μ p - Y.laplace ν p| ≤ 2*ε +
        ∑ d ∈ H.support, |H.coeff d| * |moment μ (response X) d - moment ν (response Y) d| := by
  obtain ⟨f,H,hf,hH⟩ := polynomial_on_cube p he
  refine ⟨H, ?_⟩
  intro Ω ι Ξ κ _ _ _ _ X Y μ ν _ _ hx hy
  have h₁ := (mean_error hf H X hx).trans hH.le
  have h₂ := (mean_error hf H Y hy).trans hH.le
  have h₃ : |polynomialMean H μ (response X) - polynomialMean H ν (response Y)| ≤
      ∑ d ∈ H.support, |H.coeff d| * |moment μ (response X) d - moment ν (response Y) d| := by
    rw [polynomialMean, polynomialMean, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, ← abs_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

/-- Limit transfer for an arbitrary family of configurations. Only the finitely
many monomials of one polynomial are used at any prescribed tolerance. -/
theorem limit_of_moments {Ξ κ : Type} [MeasurableSpace Ξ] [Countable κ]
    (X : ℝ → Cloud Ω ι) (μ : ℝ → Measure Ω) (Y : Cloud Ξ κ) (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (hy : Y.finite ν)
    (hx : ∀ᶠ T in atTop, IsProbabilityMeasure (μ T) ∧ (X T).finite (μ T))
    (h : ∀ d : Center →₀ ℕ, Tendsto (fun T => moment (μ T) (response (X T)) d)
      atTop (𝓝 (moment ν (response Y) d))) (p : Probe) :
    Tendsto (fun T => (X T).laplace (μ T) p) atTop (𝓝 (Y.laplace ν p)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨H,hH⟩ := finite_transfer p (show 0 < ε/4 by positivity)
  let err := fun (d : Center →₀ ℕ) (T : ℝ) =>
    |H.coeff d| * |moment (μ T) (response (X T)) d - moment ν (response Y) d|
  have hz (s : Finset (Center →₀ ℕ)) :
      Tendsto (fun T => ∑ d ∈ s, err d T) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert d s hd ih =>
      have hi : Tendsto (err d) atTop (𝓝 0) := by
        simpa [err] using ((h d).sub_const (moment ν (response Y) d)).abs.const_mul |H.coeff d|
      simpa only [Finset.sum_insert hd, zero_add] using hi.add ih
  filter_upwards [hx, (hz H.support).eventually (gt_mem_nhds (show 0 < ε/2 by positivity))]
    with T ht hT
  have : IsProbabilityMeasure (μ T) := ht.1
  rw [Real.dist_eq]
  refine (hH (X T) Y ht.2 hy).trans_lt ?_
  change 2 * (ε/4) + (∑ d ∈ H.support, err d T) < ε
  change (∑ d ∈ H.support, err d T) < ε/2 at hT
  linarith

/-- Each squarefree monomial already comes from a single admissible probe. -/
theorem product_recovers (s : Finset Center) : ∃ p : Probe, Recovers p (product s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.atom 0 1 0 one_pos le_rfl, ?_⟩
    intro Ω ι _ _ X μ _
    filter_upwards with u
    simp [Cloud.value, Probe.test, product]
  | @insert q s hq ih =>
    obtain ⟨p,hp⟩ := ih
    have hb : Recovers (basis q) (coord q) := by
      intro Ω ι _ _ X μ _
      filter_upwards with u
      rfl
    refine ⟨.add (basis q) p, ?_⟩
    rw [product, Finset.prod_insert hq]
    exact hb.add hp

/-- Under RH the full joint convergence is equivalent to testing each finite
set of distinct rational centers with all coefficients one. -/
theorem unit_iff_joint (rh : RiemannHypothesis) {P : Measure Config}
    [IsProbabilityMeasure P] (hf : sineCloud.finite P) : UnitLimit P ↔ JointLaplace P := by
  refine ⟨jointLaplace_of_unit rh hf, ?_⟩
  intro h s
  obtain ⟨p,hp⟩ := product_recovers s
  rw [unit_transform, ← hp.laplace sineCloud hf]
  apply (h p).congr'
  filter_upwards [actual_finite rh, eventually_gt_atTop (1:ℝ)] with T ht hT
  rw [xiReading_eq rh hT, unit_transform, joint_eq rh hT, hp.laplace _ ht.2]

/-- One cutoff works simultaneously for all finite families, with no bound
on the number of terms, repetitions, or the sum of the nonnegative weights. -/
theorem reciprocal_uniform (rh : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (J : Type) (s : Finset J) (q : J → Center) (w : J → ℝ),
      (∀ i, 0 ≤ w i) →
      |transform (heightMeasure T) (reciprocalReading T) s q w -
        transform (heightMeasure T) (xiReading T) s q w| < ε := by
  filter_upwards [eventually_gt_atTop (1:ℝ), distortion_zero.eventually (gt_mem_nhds zero_lt_one),
    reciprocalError_zero.eventually (gt_mem_nhds he)] with T hT hd hb
  intro J s q w hw
  exact (reciprocal_transform_bound s q w rh hT hd hw).trans_lt hb

theorem reciprocal_iff_joint (rh : RiemannHypothesis) :
    ReciprocalUnitLimit ordinarySine ↔ JointLaplace ordinarySine := by
  obtain ⟨law,hc⟩ := ordinarySine_spec
  exact (reciprocal_iff_unit rh ordinarySine).trans (unit_iff_joint rh (sine_finite law hc))

/-- Either fixed-family convergence condition gives the joint law and both
ordinary and reduced Palm conclusions, including the threshold zero. -/
theorem fixed_width_sine_palm (rh : RiemannHypothesis)
    (h : UnitLimit ordinarySine ∨ ReciprocalUnitLimit ordinarySine) :
    JointLaplace ordinarySine ∧ actualRationalHoleLimit ∧
      Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) ∧
      ∀ s : ℝ, 0 ≤ s → Tendsto (fun T => (dyadicLaw T : Measure ℝ).real (Ioi s))
        atTop (𝓝 (palmTwoGapVoid 0 s)) := by
  have hr := h.elim (reciprocal_iff_unit rh ordinarySine).mpr id
  have hj := (reciprocal_iff_joint rh).mp hr
  exact ⟨hj, rh_jointLaplace_sine_palm rh hj⟩

#print axioms Weighted.boundary_shift
#print axioms Weighted.boundary_multiplicity
#print axioms uniform_polynomial
#print axioms finite_transfer
#print axioms limit_of_moments
#print axioms unit_iff_joint
#print axioms reciprocal_uniform
#print axioms reciprocal_iff_joint
#print axioms fixed_width_sine_palm

end FixedWidth
end RiemannResearch.Analysis.UnitProbe
