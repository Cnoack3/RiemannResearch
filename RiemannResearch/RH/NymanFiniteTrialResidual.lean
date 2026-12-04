import RiemannResearch.RH.NymanContinuousSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Certified head and tail bounds for finite Nyman trial residuals

Source: user-provided finite-trial approximation problem, December 2026.
The head integral is retained exactly. Its rational step-function evaluation
is documented separately in `NYMAN_TRIAL_CERTIFIER.md`; the present
module proves the analytic certificate, without a capacity-saturation premise.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.ContinuousNyman

/-- The physical generators are bounded by one on the legal parameter interval. -/
theorem realGenerator_abs_le_one_of_mem_Icc {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    |realGenerator a t| ≤ 1 := by
  have h0 := Int.fract_nonneg (a/t)
  have h1 := (Int.fract_lt_one (a/t)).le
  have h2 := Int.fract_nonneg (1/t)
  have h3 := (Int.fract_lt_one (1/t)).le
  have hmul0 := mul_nonneg ha.1 h2
  have hmul1 : a * Int.fract (1/t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h3 ha.1).trans (by simpa using ha.2)
  rw [abs_le, realGenerator]
  constructor <;> linarith

theorem generatorFunction_norm_le_one_of_mem_Icc {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (t : ℝ) : ‖generatorFunction a t‖ ≤ 1 := by
  simpa only [generatorFunction, Complex.norm_real, Real.norm_eq_abs] using
    realGenerator_abs_le_one_of_mem_Icc ha t

/-- Pointwise residual of a finite trial with complex coefficients. -/
def trialResidualFunction {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → ℝ)
    (t : ℝ) : ℂ := 1 - ∑ i ∈ s, c i * generatorFunction (a i) t

theorem trialResidualFunction_measurable {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) : Measurable (trialResidualFunction s c a) := by
  unfold trialResidualFunction
  exact measurable_const.sub (Finset.measurable_sum s
    (fun i hi => measurable_const.mul (generatorFunction_measurable (a i))))

theorem trialResidualFunction_norm_le {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ‖trialResidualFunction s c a t‖ ≤ 1 + ∑ i ∈ s, ‖c i‖ := by
  unfold trialResidualFunction
  calc
    ‖1 - ∑ i ∈ s, c i * generatorFunction (a i) t‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ i ∈ s, c i * generatorFunction (a i) t‖ := norm_sub_le _ _
    _ ≤ 1 + ∑ i ∈ s, ‖c i * generatorFunction (a i) t‖ := by
      simpa only [norm_one] using add_le_add (le_refl (1 : ℝ)) (norm_sum_le s
        (fun i => c i * generatorFunction (a i) t))
    _ ≤ 1 + ∑ i ∈ s, ‖c i‖ := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_left
        (generatorFunction_norm_le_one_of_mem_Icc (ha i hi) t) (norm_nonneg (c i))

theorem trialResidualFunction_sq_norm_le {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ‖trialResidualFunction s c a t‖^2 ≤ (1 + ∑ i ∈ s, ‖c i‖)^2 := by
  have h := trialResidualFunction_norm_le s c a ha t
  have hn := norm_nonneg (trialResidualFunction s c a t)
  nlinarith

theorem trialResidualFunction_sq_norm_integrableOn {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1) (u v : ℝ) :
    IntegrableOn (fun t => ‖trialResidualFunction s c a t‖^2) (Ioc u v) volume := by
  apply (integrableOn_const (C := (1 + ∑ i ∈ s, ‖c i‖)^2) (by simp)).mono'
    (((trialResidualFunction_measurable s c a).norm).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact trialResidualFunction_sq_norm_le s c a ha t

/-- The discarded integral is bounded by its length times the pointwise bound. -/
theorem trialResidualFunction_tail_le {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ t in Ioc (0 : ℝ) τ, ‖trialResidualFunction s c a t‖^2) ≤
      τ * (1 + ∑ i ∈ s, ‖c i‖)^2 := by
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) τ, (1 + ∑ i ∈ s, ‖c i‖)^2 := by
      apply integral_mono (trialResidualFunction_sq_norm_integrableOn s c a ha 0 τ)
        (integrableOn_const (by simp))
      exact fun t => trialResidualFunction_sq_norm_le s c a ha t
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hτ, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]

/-- Exact splitting of the physical squared residual at the cutoff. -/
theorem trialResidualFunction_integral_split {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (∫ t, ‖trialResidualFunction s c a t‖^2 ∂intervalMeasure) =
      (∫ t in Ioc (0 : ℝ) τ, ‖trialResidualFunction s c a t‖^2) +
      (∫ t in Ioc τ 1, ‖trialResidualFunction s c a t‖^2) := by
  have hu : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) τ ∪ Ioc τ 1 := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨h0,h1⟩
      by_cases ht : t ≤ τ
      · exact Or.inl ⟨h0,ht⟩
      · exact Or.inr ⟨lt_of_not_ge ht,h1⟩
    · rintro (⟨h0,h1⟩ | ⟨h0,h1⟩)
      · exact ⟨h0,h1.trans hτ1⟩
      · exact ⟨hτ0.trans_lt h0,h1⟩
  have hd : Disjoint (Ioc (0 : ℝ) τ) (Ioc τ 1) := by
    rw [Set.disjoint_left]
    intro t ht hu
    exact (not_lt_of_ge ht.2) hu.1
  change (∫ t in Ioc (0 : ℝ) 1, _) = _
  rw [hu]
  exact setIntegral_union hd measurableSet_Ioc
    (trialResidualFunction_sq_norm_integrableOn s c a ha 0 τ)
    (trialResidualFunction_sq_norm_integrableOn s c a ha τ 1)

/-- Two-sided head-integral certificate, with an explicit squared-residual error. -/
theorem trialResidualFunction_integral_certificate {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (∫ t in Ioc τ 1, ‖trialResidualFunction s c a t‖^2) ≤
      (∫ t, ‖trialResidualFunction s c a t‖^2 ∂intervalMeasure) ∧
    (∫ t, ‖trialResidualFunction s c a t‖^2 ∂intervalMeasure) ≤
      (∫ t in Ioc τ 1, ‖trialResidualFunction s c a t‖^2) +
        τ * (1 + ∑ i ∈ s, ‖c i‖)^2 := by
  rw [trialResidualFunction_integral_split s c a ha hτ0 hτ1]
  have hnonneg : 0 ≤ ∫ t in Ioc (0 : ℝ) τ, ‖trialResidualFunction s c a t‖^2 :=
    integral_nonneg (fun t => sq_nonneg _)
  have htail := trialResidualFunction_tail_le s c a ha hτ0
  constructor <;> linarith

/-- A finite Hilbert-space trial has its expected pointwise representative. -/
theorem finiteTrial_sum_ae {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → ℝ) :
    ((∑ i ∈ s, c i • generator (a i) : Hilbert) : ℝ → ℂ) =ᵐ[intervalMeasure]
      (fun t => ∑ i ∈ s, c i * generatorFunction (a i) t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 intervalMeasure] with t ht
      simpa only [Finset.sum_empty, Pi.zero_apply] using ht
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (c i • generator (a i))
        (∑ j ∈ s, c j • generator (a j)),
        Lp.coeFn_smul (c i) (generator (a i)), generator_ae (a i), ih]
        with t hadd hsmul hgen hrest
      simp only [Finset.sum_insert hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      rw [hadd, hsmul, hgen, hrest]

/-- The physical residual represents the corresponding Hilbert-space vector. -/
theorem finiteTrialResidual_ae {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → ℝ) :
    ((unitVector - ∑ i ∈ s, c i • generator (a i) : Hilbert) : ℝ → ℂ) =ᵐ[intervalMeasure]
      trialResidualFunction s c a := by
  filter_upwards [Lp.coeFn_sub unitVector (∑ i ∈ s, c i • generator (a i)),
    unitVector_ae, finiteTrial_sum_ae s c a] with t hsub hone hsum
  rw [hsub, Pi.sub_apply, hone, hsum]
  rfl

/-- Exact identification of the Hilbert residual with its physical integral. -/
theorem finiteTrialResidual_norm_sq_eq_integral {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) :
    ‖unitVector - ∑ i ∈ s, c i • generator (a i)‖^2 =
      ∫ t, ‖trialResidualFunction s c a t‖^2 ∂intervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [finiteTrialResidual_ae s c a] with t ht
  rw [real_inner_self_eq_norm_sq, ht]

/-- The exact head-plus-tail identity precedes the residual estimate. -/
theorem finiteTrialResidual_norm_sq_split {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖unitVector - ∑ i ∈ s, c i • generator (a i)‖^2 =
      (∫ t in Ioc (0 : ℝ) τ, ‖trialResidualFunction s c a t‖^2) +
      (∫ t in Ioc τ 1, ‖trialResidualFunction s c a t‖^2) := by
  rw [finiteTrialResidual_norm_sq_eq_integral]
  exact trialResidualFunction_integral_split s c a ha hτ0 hτ1

/-- A finite exact head integral gives a two-sided Hilbert residual certificate. -/
theorem finiteTrialResidual_norm_sq_certificate {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a : ι → ℝ) (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (∫ t in Ioc τ 1, ‖trialResidualFunction s c a t‖^2) ≤
      ‖unitVector - ∑ i ∈ s, c i • generator (a i)‖^2 ∧
    ‖unitVector - ∑ i ∈ s, c i • generator (a i)‖^2 ≤
      (∫ t in Ioc τ 1, ‖trialResidualFunction s c a t‖^2) +
        τ * (1 + ∑ i ∈ s, ‖c i‖)^2 := by
  rw [finiteTrialResidual_norm_sq_eq_integral]
  exact trialResidualFunction_integral_certificate s c a ha hτ0 hτ1

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.finiteTrialResidual_norm_sq_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteTrialResidual_norm_sq_split

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.finiteTrialResidual_norm_sq_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteTrialResidual_norm_sq_certificate

end RiemannResearch.RH.Burnol.ContinuousNyman
