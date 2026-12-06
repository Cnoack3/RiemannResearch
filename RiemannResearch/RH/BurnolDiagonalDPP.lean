import RiemannResearch.RH.BurnolNymanHardyRange
import RiemannResearch.RH.BurnolZeroProductConvergence
import RiemannResearch.Probability.DeterminantalDiagonal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The Burnol capacity as a whole-space DPP gap

Use one site per distinct right-half-strip zero, with analytic multiplicity
inside its vacancy probability. The resulting diagonal point process is a
random thinning of a fixed set. Its probability of choosing no site is the
continuous Nyman projection energy. The finite determinants converge over all
finite subsets, and continuity of probability identifies the actual infinite
event. This does not assume a probabilistic law for zeta ordinates.

Burnol, Theorem 1.2, https://arxiv.org/abs/math/9910055, supplies the product
to be interpreted. Lyons, https://arxiv.org/abs/math/0204325, supplies the
discrete DPP terminology. The determinant here is diagonal and is computed by
its trace-class eigenvalue product.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Burnol.DiagonalDPP

open RiemannResearch.Probability.DPP
open RiemannResearch.RH.Pareto.PrimePowerSchur
open Volterra Volterra.NymanRange

/-- Probability of retaining one distinct complex zero with its full order. -/
def inclusion (r : RightZero) : ℝ := 1 - weightedFactorSq r

theorem inclusion_mem (r : RightZero) : inclusion r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (weightedFactorSq_le_one r), sub_le_self _ (weightedFactorSq_nonneg r)⟩

theorem inclusion_pos (r : RightZero) : 0 < inclusion r :=
  sub_pos.mpr (weightedFactorSq_lt_one r)

theorem inclusion_summable : Summable inclusion := summable_weightedFactorSq_defect

@[simp] theorem vacancy (r : RightZero) : 1 - inclusion r = weightedFactorSq r := by
  simp [inclusion]

/-- A probability measure on Boolean configurations of distinct right zeros. -/
abbrev law : Measure (RightZero → Bool) := diagonalLaw inclusion inclusion_mem

theorem law_isDPP : IsDPP law (fun x => {r | x r = true}) (diagonalKernel inclusion) :=
  diagonalLaw_isDPP inclusion inclusion_mem

def gap (F : Finset RightZero) : Set (RightZero → Bool) := {x | ∀ r : F, x r.val = false}

/-- Probability of a finite empty window, with the multiplicities already grouped. -/
theorem finite_gap (F : Finset RightZero) : law.real (gap F) = finiteProductSq F := by
  let e : F ↪ RightZero := Function.Embedding.subtype (fun r => r ∈ F)
  calc
    law.real (gap F) = ∏ r : F, (1 - inclusion r.val) :=
      diagonalLaw_gap inclusion inclusion_mem e
    _ = finiteProductSq F := by
      simp only [vacancy, finiteProductSq]
      exact Finset.prod_attach F weightedFactorSq

/-- Matrix of the finite compression of the diagonal kernel. -/
def compression (F : Finset RightZero) : Matrix F F ℝ :=
  Matrix.diagonal (fun r => inclusion r.val)

theorem finite_det (F : Finset RightZero) :
    (1 - compression F).det = finiteProductSq F := by
  have he : 1 - compression F = Matrix.diagonal (fun r : F => weightedFactorSq r.val) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [compression, Matrix.sub_apply]
    · simp [compression, Matrix.sub_apply, h]
  rw [he, Matrix.det_diagonal]
  exact Finset.prod_attach F weightedFactorSq

/-- The diagonal Fredholm determinant as a limit of ordinary determinants. -/
theorem det_tendsto_capacity :
    Tendsto (fun F : Finset RightZero => (1 - compression F).det) atTop
      (𝓝 (⨆ k, normalizedLegalTailMeanCapacity k)) := by
  simpa only [finite_det, capacity_eq_product] using tendsto_finiteProductSq

/-- Spectral product for the complex Fredholm parameter. -/
def fredholm (w : ℂ) : ℂ := ∏' r : RightZero, (1 + w * (inclusion r : ℂ))

/-- Absolute summability of the diagonal gives a genuine product at every
complex parameter, including parameters at which a factor vanishes. -/
theorem fredholm_hasProd (w : ℂ) :
    HasProd (fun r : RightZero => 1 + w * (inclusion r : ℂ)) (fredholm w) := by
  apply Multipliable.hasProd
  apply multipliable_one_add_of_summable
  have hn (r : RightZero) : ‖(inclusion r : ℂ)‖ = inclusion r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inclusion_mem r).1]
  simpa only [norm_mul, hn] using inclusion_summable.mul_left ‖w‖

/-- The spectral product is the limit of finite matrix determinants at every
complex parameter. -/
theorem finite_dets_tendsto_fredholm (w : ℂ) :
    Tendsto (fun F : Finset RightZero =>
      ((1 : Matrix F F ℂ) + w • Matrix.diagonal (fun r : F => (inclusion r.val : ℂ))).det)
      atTop (𝓝 (fredholm w)) := by
  have hF (F : Finset RightZero) :
      (1 : Matrix F F ℂ) + w • Matrix.diagonal (fun r : F => (inclusion r.val : ℂ)) =
        Matrix.diagonal (fun r : F => 1 + w * (inclusion r.val : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h]
  have hd (F : Finset RightZero) :
      ((1 : Matrix F F ℂ) + w • Matrix.diagonal (fun r : F => (inclusion r.val : ℂ))).det =
        ∏ r ∈ F, (1 + w * (inclusion r : ℂ)) := by
    rw [hF, Matrix.det_diagonal]
    exact Finset.prod_attach F (fun r : RightZero => 1 + w * (inclusion r : ℂ))
  have ht := fredholm_hasProd w
  change Tendsto (fun F : Finset RightZero => ∏ r ∈ F, (1 + w * (inclusion r : ℂ)))
    atTop (𝓝 (fredholm w)) at ht
  simpa only [hd] using ht

theorem fredholm_neg_one :
    fredholm (-1) = ((⨆ k, normalizedLegalTailMeanCapacity k) : ℝ) := by
  rw [capacity_eq_product]
  apply (fredholm_hasProd (-1)).unique
  have he (r : RightZero) : 1 + (-1 : ℂ) * (inclusion r : ℂ) = (weightedFactorSq r : ℂ) := by
    simp [inclusion]
  simp_rw [he]
  change Tendsto (fun F : Finset RightZero => ∏ r ∈ F, (weightedFactorSq r : ℂ))
    atTop (𝓝 (productSq : ℂ))
  simpa only [Function.comp_def, finiteProductSq, Complex.ofReal_prod] using
    (Complex.continuous_ofReal.tendsto productSq).comp tendsto_finiteProductSq

private theorem measurable_gap (F : Finset RightZero) : MeasurableSet (gap F) := by
  unfold gap
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun r =>
    (measurableSet_singleton false).preimage (measurable_pi_apply (r : RightZero))

private theorem gap_antitone : Antitone gap := by
  intro F G h x hx i
  exact hx ⟨i.val, h i.property⟩

/-- Continuity from above over a cofinal zero tower identifies the probability
of the actual empty configuration, also when the ground set is empty. -/
theorem whole_gap : law.real {x | ∀ r, x r = false} = ⨆ k, normalizedLegalTailMeanCapacity k := by
  obtain ⟨F, hF, hcof⟩ := exists_exhaustive_zero_tower
  have he : (⋂ n, gap (F n)) = {x | ∀ r, x r = false} := by
    ext x
    constructor
    · intro hx r
      obtain ⟨n, hn⟩ := (hcof.eventually
        (Filter.eventually_ge_atTop ({r} : Finset RightZero))).exists
      exact (Set.mem_iInter.mp hx n) ⟨r, hn (Finset.mem_singleton_self r)⟩
    · intro hx
      exact Set.mem_iInter.mpr fun n i => hx i.val
  have hm := tendsto_measure_iInter_atTop (μ := law) (s := fun n => gap (F n))
    (fun n => (measurable_gap _).nullMeasurableSet) (gap_antitone.comp_monotone hF)
    ⟨0, measure_ne_top _ _⟩
  have hr : Tendsto (fun n => law.real (gap (F n))) atTop
      (𝓝 (law.real (⋂ n, gap (F n)))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top law _)).tendsto.comp hm
  rw [he] at hr
  have ht := tendsto_finiteProductSq.comp hcof
  rw [capacity_eq_product]
  exact tendsto_nhds_unique hr (by simpa only [finite_gap, Function.comp_def] using ht)

theorem whole_gap_eq_one_iff_RH :
    law.real {x | ∀ r, x r = false} = 1 ↔ RiemannHypothesis := by
  rw [whole_gap, capacity_eq_product, productSq_eq_one_iff_rh]

/-- A zero trace is equivalent to RH since every site has strictly positive weight. -/
theorem trace_zero_iff_RH : (∑' r : RightZero, inclusion r) = 0 ↔ RiemannHypothesis := by
  constructor
  · intro hz
    apply riemannHypothesis_iff_right_half_strip_zero_free.mpr
    intro s hhalf h1 hs
    let r : RightZero := ⟨s, ⟨⟨hs, by linarith, h1⟩, hhalf⟩⟩
    have hle := inclusion_summable.le_tsum r (fun i _ => (inclusion_mem i).1)
    rw [hz] at hle
    exact (not_lt_of_ge hle) (inclusion_pos r)
  · intro h
    have hn (r : RightZero) : False :=
      (riemannHypothesis_iff_right_half_strip_zero_free.mp h)
        r r.property.2 r.property.1.2.2 r.property.1.1
    have : IsEmpty RightZero := ⟨hn⟩
    simp

end RiemannResearch.RH.Burnol.DiagonalDPP

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.law_isDPP'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.law_isDPP

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.finite_dets_tendsto_fredholm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.finite_dets_tendsto_fredholm

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.fredholm_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.fredholm_neg_one

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.whole_gap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.whole_gap

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.whole_gap_eq_one_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.whole_gap_eq_one_iff_RH

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.trace_zero_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.trace_zero_iff_RH
