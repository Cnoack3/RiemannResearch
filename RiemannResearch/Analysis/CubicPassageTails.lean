/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CubicMeshTransport

/-! # Excess moments for the actual and Haar cubic passage fields

The cutoff is arbitrary and the error is independent of it. The estimate is
symmetric, so one may test uniform integrability on the Haar side. See
CubicPassageTails.md for the application and the separate analytic inputs.
-/

noncomputable section
open MeasureTheory Filter Zeta23
open scoped NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage
open PrimeOrbitCosine PrimeTorusHaar ActualZeroOrdinate DyadicZeroWasserstein
open DyadicAngularCoupling Cells ActualPrimeTorusFMZ TensorJackson

section
variable {E Ω : Type*} [MetricSpace E] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Moment of the amount by which a distance exceeds a threshold. -/
def excessPower (o : E) (R p : ℝ) (x : E) : ℝ :=
  max (dist x o - R) 0 ^ p

theorem excessPower_continuous (o : E) (R : ℝ) {p : ℝ} (hp : 0 < p) :
    Continuous (excessPower o R p) := by
  unfold excessPower
  fun_prop (disch := positivity)

theorem excessPower_bound (o x y : E) (R : ℝ) {p : ℝ} (hp : 0 < p) :
    excessPower o R p x ≤ (2 : ℝ) ^ p * (dist x y ^ p + excessPower o R p y) := by
  let a := dist x y
  let b := max (dist y o - R) 0
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := le_max_right _ _
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have h : max (dist x o - R) 0 ≤ 2 * max a b := by
    refine max_le ?_ (by positivity)
    have ht : dist x o ≤ a + dist y o := dist_triangle _ _ _
    have hs : dist y o - R ≤ b := le_max_left _ _
    linarith only [ht, hs, le_max_left a b, le_max_right a b]
  change max (dist x o - R) 0 ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p)
  refine (Real.rpow_le_rpow (le_max_right _ _) h hp.le).trans ?_
  rw [Real.mul_rpow (by norm_num) hm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total a b with h' | h'
  · rw [max_eq_right h']; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h']; exact le_add_of_nonneg_right (by positivity)

variable [MeasurableSpace E] [BorelSpace E]

/-- Transfer from just one integrable tail and one integrable discrepancy. -/
theorem excessPower_transfer (o : E) (R : ℝ) {p : ℝ} (hp : 0 < p)
    {X Y : Ω → E} (hx : Measurable X)
    (hd : Integrable (fun z => dist (X z) (Y z) ^ p) μ)
    (hy : Integrable (fun z => excessPower o R p (Y z)) μ) :
    Integrable (fun z => excessPower o R p (X z)) μ ∧
    (∫ z, excessPower o R p (X z) ∂μ) ≤ (2 : ℝ) ^ p *
      ((∫ z, dist (X z) (Y z) ^ p ∂μ) + ∫ z, excessPower o R p (Y z) ∂μ) := by
  have hi := (hd.add hy).const_mul ((2 : ℝ) ^ p)
  have hj : Integrable (fun z => excessPower o R p (X z)) μ := by
    apply hi.mono' (((excessPower_continuous o R hp).measurable.comp hx).aestronglyMeasurable)
    filter_upwards with z
    have h0 : 0 ≤ excessPower o R p (X z) := Real.rpow_nonneg (le_max_right _ _) _
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h0]
    exact excessPower_bound o _ _ R hp
  refine ⟨hj, (integral_mono hj hi (fun z => excessPower_bound o (X z) (Y z) R hp)).trans_eq ?_⟩
  change (∫ z, (2 : ℝ) ^ p * (dist (X z) (Y z) ^ p + excessPower o R p (Y z)) ∂μ) = _
  rw [integral_const_mul, integral_add hd hy]

end

/-- A two-sided comparison on the stated marginals, simultaneously at all
thresholds and positive orders. The analytic copies keep their multiplicities. -/
theorem cubic_excess_comparison (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] (o : RowOrder) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount (1 / 5) T
      let P := firstPrimes (cubicDim n)
      let F := torusField K n (n ^ 3) o
      let V := A * (n : ℝ) ^ (13 / 3 : ℝ) * Real.exp (-4 * (n : ℝ) / 3)
      let B := (n : ℝ) ^ (1 / 6 : ℝ) * (2 * Real.sqrt 2 * Real.sqrt (n ^ 3 : ℕ) * 3)
      letI : MeasurableSpace (Copies T) := ⊤
      let ν := atomLaw Finset.univ (fun _ : Copies T => (Ncount 0 T : ℝ≥0)⁻¹) id
      ∀ p : ℝ, 0 < p → ∀ R : ℝ,
        let e := excessPower (0 : C(K, ℝ)) R p
        let M := if p ≤ 2 then V ^ (p / 2) else B ^ (p - 2) * V
        let U := ∫ i, e (F (actualAngles T P i)) ∂ν
        let W := ∫ y, e (F y) ∂haar P
        U ≤ (2 : ℝ) ^ p * (M + W) ∧ W ≤ (2 : ℝ) ^ p * (M + U) := by
  obtain ⟨A, hA, h⟩ := cubic_p_plan K o
  refine ⟨A, hA, ?_⟩
  filter_upwards [h] with T hT
  intro n P F V B
  let : MeasurableSpace (Copies T) := ⊤
  let : DiscreteMeasurableSpace (Copies T) := ⟨fun _ => trivial⟩
  obtain ⟨μ, hμ, hf, hs, hd⟩ := hT
  intro ν p hp R e M U W
  let X := fun z : Copies T × Torus P => F (actualAngles T P z.1)
  let Y := fun z : Copies T × Torus P => F z.2
  have hu : Measurable (actualAngles T P) := Measurable.of_discrete
  have hx : Measurable X := F.continuous.measurable.comp (hu.comp measurable_fst)
  have hy : Measurable Y := F.continuous.measurable.comp measurable_snd
  have he : Continuous e := excessPower_continuous _ R hp
  have hw : Continuous (fun y => e (F y)) := he.comp F.continuous
  have heq : μ.map Prod.fst = ν := hf
  have hU : U = ∫ z, e (X z) ∂μ := by
    unfold U
    rw [← heq]
    exact integral_map measurable_fst.aemeasurable
      (hw.measurable.comp hu).aestronglyMeasurable
  have hW : W = ∫ z, e (Y z) ∂μ := by
    unfold W
    rw [← hs]
    exact integral_map measurable_snd.aemeasurable hw.aestronglyMeasurable
  have hY : Integrable (fun z => e (Y z)) μ := by
    let : IsProbabilityMeasure μ := hμ
    obtain ⟨y, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hw.norm.continuousOn
    apply (integrable_const (μ := μ) ‖e (F y)‖).mono' (he.measurable.comp hy).aestronglyMeasurable
    filter_upwards with z
    exact hmax (Set.mem_univ z.2)
  have hi : Integrable (fun z => dist (X z) (Y z) ^ p) μ := (hd p hp).1
  have hb : (∫ z, dist (X z) (Y z) ^ p ∂μ) ≤ M := (hd p hp).2
  have h1 := excessPower_transfer 0 R hp hx hi hY
  have hr : (fun z => dist (Y z) (X z) ^ p) = fun z => dist (X z) (Y z) ^ p := by
    funext z
    rw [dist_comm]
  have hi' : Integrable (fun z => dist (Y z) (X z) ^ p) μ := by rw [hr]; exact hi
  have h2 := (excessPower_transfer 0 R hp hy hi' h1.1).2
  rw [hr] at h2
  rw [hU, hW]
  exact ⟨h1.2.trans (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity)),
    h2.trans (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity))⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.cubic_excess_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_excess_comparison

end RiemannResearch.Analysis.PrimePhasePassage
