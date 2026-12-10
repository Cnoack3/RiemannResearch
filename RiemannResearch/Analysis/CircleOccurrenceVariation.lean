/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total variation of a centered finite circle sample

Ford and Zaharescu, *On the distribution of imaginary parts of zeros of the
Riemann zeta function*, §1, (1.3)–(1.6), https://arxiv.org/abs/math/0405459,
give the height-scaled signed measure and its logarithmic growth. Here arbitrary
finite occurrence labels can map to the same point. The Jordan identity holds
as an equality of measures. Continuous real tests recover its full norm.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace RiemannResearch.Analysis.CircleOccurrenceVariation

variable {ι : Type*} [Fintype ι]

/-- Unit mass for each occurrence, including all phase collisions. -/
def atoms (p : ι → UnitAddCircle) : Measure UnitAddCircle := ∑ i, Measure.dirac (p i)

instance (p : ι → UnitAddCircle) : IsFiniteMeasure (atoms p) := by
  unfold atoms
  infer_instance

variable (H : Measure UnitAddCircle) [IsProbabilityMeasure H]

omit [IsProbabilityMeasure H] in
theorem atoms_mutuallySingular [NullSingletonClass H] (p : ι → UnitAddCircle) :
    (atoms p).MutuallySingular H := by
  classical
  have hs := Set.finite_range p
  refine ⟨(Set.range p)ᶜ, hs.measurableSet.compl, ?_, ?_⟩
  · simp [atoms, Measure.finsetSum_apply, hs.measurableSet.compl, Measure.dirac_apply']
  · simpa using hs.measure_zero H

/-- Each occurrence has weight `w`. The subtracted law has the same mass. -/
def centeredMeasure (p : ι → UnitAddCircle) (w : ℝ≥0) : SignedMeasure UnitAddCircle :=
  (w • atoms p).toSignedMeasure - ((w * Fintype.card ι) • H).toSignedMeasure

/-- The Jordan parts before taking their mass on any measurable set. -/
theorem jordan_parts [NullSingletonClass H] (p : ι → UnitAddCircle) (w : ℝ≥0) :
    (centeredMeasure H p w).toJordanDecomposition.posPart = w • atoms p ∧
    (centeredMeasure H p w).toJordanDecomposition.negPart = (w * Fintype.card ι) • H := by
  let j : JordanDecomposition UnitAddCircle :=
    { posPart := w • atoms p
      negPart := (w * Fintype.card ι) • H
      mutuallySingular := (((atoms_mutuallySingular H p).smul_nnreal w).symm.smul_nnreal
        (w * Fintype.card ι)).symm }
  have hj : (centeredMeasure H p w).toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq rfl
  rw [hj]
  exact ⟨rfl, rfl⟩

theorem variation_measure [NullSingletonClass H] (p : ι → UnitAddCircle) (w : ℝ≥0) :
    (centeredMeasure H p w).totalVariation = w • atoms p + (w * Fintype.card ι) • H := by
  rw [SignedMeasure.totalVariation, (jordan_parts H p w).1, (jordan_parts H p w).2]

theorem variation_mass [NullSingletonClass H] (p : ι → UnitAddCircle) (w : ℝ≥0) :
    (centeredMeasure H p w).totalVariation.real univ = 2 * w * Fintype.card ι := by
  rw [variation_measure, Measure.real, Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have ha : atoms p univ = (Fintype.card ι : ℝ≥0∞) := by simp [atoms, Measure.finsetSum_apply]
  rw [Measure.smul_apply, Measure.smul_apply, ha, measure_univ]
  change ((w : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞)).toReal +
    (((w * Fintype.card ι : ℝ≥0) : ℝ≥0∞) * 1).toReal = _
  simp only [mul_one, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast,
    NNReal.coe_mul, NNReal.coe_natCast]
  ring

private theorem integrable_test (f : C(UnitAddCircle, ℝ)) : Integrable f H :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private def integration : C(UnitAddCircle, ℝ) →L[ℝ] ℝ :=
  let L : C(UnitAddCircle, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂H
      map_add' := fun f g => integral_add (integrable_test H f) (integrable_test H g)
      map_smul' := fun c f => by
        change (∫ x, c * f x ∂H) = c * ∫ x, f x ∂H
        exact integral_const_mul _ _ }
  L.mkContinuous 1 fun f => by
    simpa [L] using norm_integral_le_of_norm_le_const
      (μ := H) (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)

/-- Integration against the finite counting measure minus its Haar-mass centering
when `H` is Haar. -/
def discrepancy (p : ι → UnitAddCircle) : C(UnitAddCircle, ℝ) →L[ℝ] ℝ :=
  (∑ i, ContinuousMap.evalCLM ℝ (p i)) - (Fintype.card ι : ℝ) • integration H

theorem discrepancy_apply (p : ι → UnitAddCircle) (f : C(UnitAddCircle, ℝ)) :
    discrepancy H p f = (∑ i, f (p i)) - Fintype.card ι * ∫ x, f x ∂H := by
  simp [discrepancy, integration]

/-- The continuous test pairing equals integration against the two actual Jordan parts. -/
theorem pairing_jordan [NullSingletonClass H] (p : ι → UnitAddCircle) (w : ℝ≥0)
    (f : C(UnitAddCircle, ℝ)) :
    (∫ x, f x ∂(centeredMeasure H p w).toJordanDecomposition.posPart) -
        (∫ x, f x ∂(centeredMeasure H p w).toJordanDecomposition.negPart) =
      w * discrepancy H p f := by
  rw [(jordan_parts H p w).1, (jordan_parts H p w).2, discrepancy_apply]
  have hi : (∫ x, f x ∂atoms p) = ∑ i, f (p i) := by
    unfold atoms
    rw [integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
    simp
  simp [NNReal.smul_def, smul_eq_mul, hi]
  ring

private theorem near_one {κ : Type*} [Finite κ] [NullSingletonClass H]
    (p : κ → UnitAddCircle) {a : ℝ} (ha : a < 1) :
    ∃ f : C(UnitAddCircle, ℝ), (∀ i, f (p i) = 0) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ a < ∫ x, f x ∂H := by
  let U := (Set.range p)ᶜ
  have ho : IsOpen U := (Set.finite_range p).isClosed.isOpen_compl
  have hU : H U = 1 := by
    rw [show U = (Set.range p)ᶜ from rfl, measure_compl (Set.finite_range p).measurableSet
        (measure_ne_top _ _), (Set.finite_range p).measure_zero, measure_univ, tsub_zero]
  have hlt : ENNReal.ofReal a < H U := by
    rw [hU, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ha
  rw [ho.measure_eq_biSup_integral_continuous H] at hlt
  simp only [lt_iSup_iff] at hlt
  obtain ⟨f, hf, hzero, hn, h1, hi⟩ := hlt
  refine ⟨⟨f, hf⟩, fun i => hzero (by simp [U]), fun x => ⟨hn x, h1 x⟩, ?_⟩
  exact lt_of_not_ge fun he => (not_le_of_gt hi) (ENNReal.ofReal_le_ofReal he)

/-- The supremum over the continuous real unit ball is twice the occurrence count. -/
theorem discrepancy_norm [NullSingletonClass H] (p : ι → UnitAddCircle) :
    ‖discrepancy H p‖ = 2 * Fintype.card ι := by
  let D := discrepancy H p
  let n : ℝ := Fintype.card ι
  change ‖D‖ = 2 * n
  have hn : 0 ≤ n := Nat.cast_nonneg _
  apply le_antisymm
  · apply D.opNorm_le_bound (by positivity)
    intro f
    rw [show D f = _ from discrepancy_apply H p f]
    have hs : ‖∑ i, f (p i)‖ ≤ n * ‖f‖ :=
      (norm_sum_le _ _).trans (by
        simpa [n] using Finset.sum_le_sum (s := (Finset.univ : Finset ι))
          (fun i _ => f.norm_coe_le_norm (p i)))
    have hi : ‖∫ x, f x ∂H‖ ≤ ‖f‖ := by
      simpa using norm_integral_le_of_norm_le_const
        (μ := H) (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
    calc
      _ ≤ ‖∑ i, f (p i)‖ + ‖n * ∫ x, f x ∂H‖ := norm_sub_le _ _
      _ ≤ n * ‖f‖ + n * ‖f‖ := by
        rw [norm_mul, Real.norm_of_nonneg hn]
        exact add_le_add hs (mul_le_mul_of_nonneg_left hi hn)
      _ = _ := by ring
  · by_contra! h
    have hpos : 0 < 2 * n := (norm_nonneg D).trans_lt h
    obtain ⟨g, hatoms, hb, hg⟩ := near_one H p ((div_lt_one hpos).mpr h)
    let f : C(UnitAddCircle, ℝ) := (2 : ℝ) • g - 1
    have hval (x) : f x = 2 * g x - 1 := rfl
    have hf : ‖f‖ ≤ 1 := (f.norm_le zero_le_one).mpr fun x => by
      rw [Real.norm_eq_abs, hval, abs_le]
      constructor <;> linarith [(hb x).1, (hb x).2]
    have hsum : (∑ i, f (p i)) = -n := by simp [hval, hatoms, n]
    have hint : (∫ x, f x ∂H) = 2 * (∫ x, g x ∂H) - 1 := by
      simp_rw [hval]
      rw [integral_sub ((integrable_test H g).const_mul 2) (integrable_const 1),
        integral_const_mul]
      simp
    have hDf : D f = -(2 * n * ∫ x, g x ∂H) := by
      rw [show D f = _ from discrepancy_apply H p f, hsum, hint]
      change -n - n * _ = _
      ring
    have hbound := (D.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg D) hf)
    have hneg : -D f ≤ ‖D f‖ := neg_le_abs _
    have hle := hneg.trans hbound
    rw [hDf, neg_neg] at hle
    linarith only [hle, (div_lt_iff₀ hpos).mp hg]

end RiemannResearch.Analysis.CircleOccurrenceVariation
