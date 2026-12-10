/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CircleOccurrenceVariation
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualScaledAngularIntervals
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.FieldSimp

/-!
# Ford–Zaharescu variation and continuous tests for actual zero occurrences

Ford and Zaharescu, *On the distribution of imaginary parts of zeros of the
Riemann zeta function*, §1, (1.3)–(1.6), https://arxiv.org/abs/math/0405459.
We use their full variation convention on the unit circle. The finite test
family is indexed by actual positive-height zero occurrences. For a prescribed
sequence of heights and a prescribed sublogarithmic scale, unbounded normalized
pairings form a dense Gδ in the real continuous test space.
-/

noncomputable section
open MeasureTheory Set Filter Zeta23
open scoped Topology BigOperators NNReal
namespace RiemannResearch.Analysis.FordZaharescuVariation
open ActualZeroOrdinate CircleOccurrenceVariation DyadicZeroWasserstein

abbrev haar : Measure UnitAddCircle := AddCircle.haarAddCircle

private instance : NullSingletonClass haar := by
  let : Nontrivial UnitAddCircle := (ZMod.toAddCircle_injective (N := 2)).nontrivial
  infer_instance

/-- Reduction modulo one is applied to every copy of every zero. -/
def phase (α T : ℝ) (i : Copies T) : UnitAddCircle := ↑(α * i.1.1.im)

/-- The height-scaled FZ signed measure at positive cutoffs. -/
def signed (α T : ℝ) : SignedMeasure UnitAddCircle :=
  centeredMeasure haar (phase α T) (T⁻¹).toNNReal

/-- Its integral on real continuous tests. -/
def pairing (α T : ℝ) : C(UnitAddCircle, ℝ) →L[ℝ] ℝ :=
  T⁻¹ • discrepancy haar (phase α T)

theorem pairing_apply (α T : ℝ) (f : C(UnitAddCircle, ℝ)) :
    pairing α T f = (∑ i : Copies T, f (phase α T i)) / T -
      (Ncount 0 T : ℝ) / T * ∫ x, f x ∂haar := by
  change T⁻¹ * discrepancy haar (phase α T) f = _
  rw [discrepancy_apply, card_copies]
  ring

/-- Both the variation measure and its two Jordan parts come from the actual sample. -/
theorem signed_jordan_parts (α T : ℝ) :
    (signed α T).toJordanDecomposition.posPart = (T⁻¹).toNNReal • atoms (phase α T) ∧
    (signed α T).toJordanDecomposition.negPart =
      ((T⁻¹).toNNReal * Ncount 0 T) • haar := by
  simpa only [signed, card_copies] using jordan_parts haar (phase α T) ((T⁻¹).toNNReal)

theorem signed_variation (α : ℝ) {T : ℝ} (hT : 0 < T) :
    (signed α T).totalVariation.real univ = 2 * (Ncount 0 T : ℝ) / T := by
  rw [signed, variation_mass, card_copies, Real.coe_toNNReal _ (inv_nonneg.mpr hT.le)]
  ring

theorem pairing_norm (α : ℝ) {T : ℝ} (hT : 0 < T) :
    ‖pairing α T‖ = 2 * (Ncount 0 T : ℝ) / T := by
  rw [pairing, norm_smul, discrepancy_norm, card_copies, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
  ring

/-- A populated probability sample minus Haar always has full variation two. -/
theorem probability_variation (α T : ℝ) (hN : 0 < Ncount 0 T) :
    (centeredMeasure haar (phase α T) ((Ncount 0 T : ℝ≥0)⁻¹)).totalVariation.real univ = 2 := by
  rw [variation_mass, card_copies]
  push_cast
  field_simp [ne_of_gt (Nat.cast_pos.mpr hN : (0 : ℝ) < Ncount 0 T)]

/-- FZ (1.6) with the remainder transferred at the exact factor 2/T. -/
theorem variation_error_identity (α : ℝ) {T : ℝ} (hT : 0 < T) :
    (signed α T).totalVariation.real univ - Real.log (T / (2 * Real.pi * Real.exp 1)) / Real.pi =
      2 * countError T / T := by
  rw [signed_variation α hT]
  unfold countError countMain
  rw [show T / (2 * Real.pi * Real.exp 1) = T / (2 * Real.pi) / Real.exp 1 by ring,
    Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  field_simp [hT.ne', Real.pi_ne_zero]

theorem variation_error_isBigO (α : ℝ) :
    (fun T : ℝ => (signed α T).totalVariation.real univ -
      Real.log (T / (2 * Real.pi * Real.exp 1)) / Real.pi) =O[atTop]
      (fun T : ℝ => Real.log T / T) := by
  obtain ⟨C, hC, hbound⟩ := actual_cumulativeRvM
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with T h hT
  have hp : 0 < T := zero_lt_one.trans hT
  rw [variation_error_identity α hp, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg
      (div_nonneg (Real.log_nonneg hT.le) hp.le)]
  calc
    2 * |countError T| / T ≤ 2 * (C * Real.log T) / T := by gcongr
    _ = _ := by ring

/-- The leading coefficient is independent of the circle direction. -/
theorem pairing_norm_div_log_tendsto (α : ℝ) :
    Tendsto (fun T : ℝ => ‖pairing α T‖ / Real.log T) atTop (𝓝 (1 / Real.pi)) := by
  have h := tendsto_count_div_mainTerm.div_const Real.pi
  simpa only [one_div] using (h.congr' (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    rw [pairing_norm α (zero_lt_one.trans hT)]
    field_simp [Real.pi_ne_zero, (zero_lt_one.trans hT).ne', (Real.log_pos hT).ne']) :
      Tendsto (fun T : ℝ => ‖pairing α T‖ / Real.log T) atTop (𝓝 (1 / Real.pi)))

/-- On the probability normalization every fixed continuous test converges to
its Haar integral for a fixed nonzero direction. This transports the repository's
period-2π angular law to the period-one phases used in FZ. -/
theorem count_normalized_test {α : ℝ} (hα : α ≠ 0) (f : C(UnitAddCircle, ℝ)) :
    Tendsto (fun T : ℝ => (∑ i : Copies T, f (phase α T i)) / (Ncount 0 T : ℝ))
      atTop (𝓝 (∫ x, f x ∂haar)) := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let P := 2 * Real.pi
  let : Fact (0 < P) := ⟨by dsimp [P]; positivity⟩
  have hP : P ≠ 0 := by dsimp [P]; positivity
  let e := AddCircle.equivAddCircle P 1 hP one_ne_zero
  have he : Continuous e := (AddCircle.homeomorphAddCircle P 1 hP one_ne_zero).continuous
  let g : BoundedContinuousFunction OrdinateAngle ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f (e x), f.continuous.comp he⟩
  have hpres : MeasurePreserving e
      (AddCircle.haarAddCircle : Measure OrdinateAngle) haar :=
    AddMonoidHom.measurePreserving (f := e.toAddMonoidHom) he e.surjective (by simp)
  have hmean : (∫ x, g x ∂(angularHaar : Measure OrdinateAngle)) = ∫ x, f x ∂haar := by
    change (∫ x, f (e x) ∂(AddCircle.haarAddCircle : Measure OrdinateAngle)) = _
    rw [← hpres.map_eq, integral_map he.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_scaledAngularLaw_haar (mul_ne_zero hP hα))) g
  rw [hmean] at hweak
  apply hweak.congr'
  filter_upwards [eventually_count_pos] with T hN
  rw [scaledAngularLaw_measure (P * α) T hN]
  rw [integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  have hg (i : Copies T) : g (((P * α) * i.1.1.im : ℝ) : OrdinateAngle) = f (phase α T i) := by
    change f (AddCircle.equivAddCircle P 1 hP one_ne_zero _) = _
    rw [AddCircle.equivAddCircle_apply_mk]
    unfold phase
    congr 2
    field_simp [hP]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity :
    0 ≤ (Ncount 0 T : ℝ)⁻¹), smul_eq_mul, hg, ← Finset.mul_sum, div_eq_inv_mul]

/-- Logarithmic normalization sends each fixed continuous pairing to zero. -/
theorem pairing_div_log_tendsto_zero {α : ℝ} (hα : α ≠ 0) (f : C(UnitAddCircle, ℝ)) :
    Tendsto (fun T : ℝ => pairing α T f / Real.log T) atTop (𝓝 0) := by
  have h := ((pairing_norm_div_log_tendsto α).div_const 2).mul
    ((count_normalized_test hα f).sub_const (∫ x, f x ∂haar))
  simp only [sub_self, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
  have hT0 := zero_lt_one.trans hT
  rw [pairing_norm α hT0, pairing_apply]
  field_simp [hT0.ne', (Real.log_pos hT).ne', ne_of_gt (Nat.cast_pos.mpr hN : (0 : ℝ) < Ncount 0 T)]

/-- The variation measure adds twice the Haar centering back to the signed
pairing, exactly on every continuous test. -/
theorem variation_integral (α : ℝ) {T : ℝ} (hT : 0 < T) (f : C(UnitAddCircle, ℝ)) :
    (∫ x, f x ∂(signed α T).totalVariation) = pairing α T f +
      (2 * (Ncount 0 T : ℝ) / T) * ∫ x, f x ∂haar := by
  have hInt (ν : Measure UnitAddCircle) [IsFiniteMeasure ν] : Integrable f ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let j := (signed α T).toJordanDecomposition
  have hpair : (∫ x, f x ∂j.posPart) - (∫ x, f x ∂j.negPart) = pairing α T f := by
    have h := pairing_jordan haar (phase α T) (T⁻¹).toNNReal f
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hT.le)] at h
    exact h
  have hn : (∫ x, f x ∂j.negPart) = ((Ncount 0 T : ℝ) / T) * ∫ x, f x ∂haar := by
    change (∫ x, f x ∂(signed α T).toJordanDecomposition.negPart) = _
    rw [(signed_jordan_parts α T).2]
    simp [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hT.le),
      div_eq_inv_mul]
  change (∫ x, f x ∂(j.posPart + j.negPart)) = _
  rw [integral_add_measure (hInt _) (hInt _), hn]
  rw [hn] at hpair
  rw [← hpair]
  ring

/-- The normalized positive variation measure converges weakly to Haar divided
by π, at the same normalization at which the signed pairings tend to zero. -/
theorem variation_integral_div_log_tendsto {α : ℝ} (hα : α ≠ 0) (f : C(UnitAddCircle, ℝ)) :
    Tendsto (fun T : ℝ => (∫ x, f x ∂(signed α T).totalVariation) / Real.log T)
      atTop (𝓝 ((1 / Real.pi) * ∫ x, f x ∂haar)) := by
  have h := (pairing_div_log_tendsto_zero hα f).add
    ((pairing_norm_div_log_tendsto α).mul_const (∫ x, f x ∂haar))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [variation_integral α hT f, pairing_norm α hT]
  ring

private def boundedTests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ → E →L[ℝ] ℝ) : Submodule ℝ E where
  carrier := {f | ∃ C : ℝ, ∀ n, ‖L n f‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨A + B, fun n => by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hA n) (hB n))⟩
  smul_mem' := by
    rintro c x ⟨A, hA⟩
    exact ⟨‖c‖ * A, fun n => by
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hA n) (norm_nonneg c)⟩

private theorem unbounded_tests_dense_Gdelta {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ → E →L[ℝ] ℝ) (hL : ¬ ∃ C : ℝ, ∀ n, ‖L n‖ ≤ C) :
    let S := {f : E | ∀ B : ℝ, ∃ n, B < ‖L n f‖}
    Dense S ∧ IsGδ S := by
  dsimp only
  let P := boundedTests L
  have hproper : P ≠ ⊤ := by
    intro h
    apply hL
    apply banach_steinhaus
    intro f
    have hf : f ∈ P := by rw [h]; trivial
    exact hf
  have hempty : interior (P : Set E) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp fun h => hproper (P.eq_top_of_nonempty_interior' h)
  have hcompl : {f : E | ∀ B : ℝ, ∃ n, B < ‖L n f‖} = (P : Set E)ᶜ := by
    ext f
    change (∀ B : ℝ, ∃ n, B < ‖L n f‖) ↔ ¬ ∃ B : ℝ, ∀ n, ‖L n f‖ ≤ B
    push Not
    rfl
  constructor
  · rw [hcompl, dense_iff_closure_eq, closure_compl, hempty, compl_empty]
  · have hlevels : {f : E | ∀ B : ℝ, ∃ n, B < ‖L n f‖} =
        ⋂ k : ℕ, ⋃ n : ℕ, {f : E | (k : ℝ) < ‖L n f‖} := by
      ext f
      simp only [Set.mem_ofPred_eq, mem_iInter, mem_iUnion]
      constructor
      · exact fun h k => h k
      · intro h B
        obtain ⟨k, hk⟩ := exists_nat_gt B
        obtain ⟨n, hn⟩ := h k
        exact ⟨n, hk.trans hn⟩
    rw [hlevels]
    exact IsGδ.iInter fun k => (isOpen_iUnion fun n =>
      isOpen_lt continuous_const (L n).continuous.norm).isGδ

/-- For every prescribed height sequence and every positive sublogarithmic scale,
a dense Gδ of fixed real continuous tests has unbounded absolute scaled pairings. -/
theorem sublog_unbounded_tests (α : ℝ) (T r : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) (hr : ∀ n, 0 < r n)
    (hsmall : Tendsto (fun n => r n / Real.log (T n)) atTop (𝓝 0)) :
    let S := {f : C(UnitAddCircle, ℝ) | ∀ B : ℝ, ∃ n, B < |pairing α (T n) f| / r n}
    Dense S ∧ IsGδ S := by
  let L := fun n => (r n)⁻¹ • pairing α (T n)
  have hL : ¬ ∃ C : ℝ, ∀ n, ‖L n‖ ≤ C := by
    rintro ⟨C, hC⟩
    have hle : ∀ᶠ n in atTop, ‖pairing α (T n)‖ / Real.log (T n) ≤
        C * (r n / Real.log (T n)) := by
      filter_upwards [hT.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
      have hc := hC n
      rw [show L n = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le),
        ← div_eq_inv_mul, div_le_iff₀ (hr n)] at hc
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hc (Real.log_pos hn).le
    have h := le_of_tendsto_of_tendsto ((pairing_norm_div_log_tendsto α).comp hT)
      (hsmall.const_mul C) hle
    have hπ : 0 < 1 / Real.pi := by positivity
    exact (not_le_of_gt hπ) (by simpa using h)
  have hnorm (n : ℕ) (f : C(UnitAddCircle, ℝ)) : ‖L n f‖ = |pairing α (T n) f| / r n := by
    change |(r n)⁻¹ * pairing α (T n) f| = _
    rw [abs_mul, abs_inv, abs_of_pos (hr n), div_eq_inv_mul]
  simpa only [hnorm] using unbounded_tests_dense_Gdelta L hL

/-- A common dense Gδ works for any specified countable family of directions,
height sequences and sublogarithmic rates. -/
theorem countably_many_sublog_tests {I : Type*} [Countable I] (α : I → ℝ)
    (T r : I → ℕ → ℝ) (hT : ∀ i, Tendsto (T i) atTop atTop)
    (hr : ∀ i n, 0 < r i n)
    (hsmall : ∀ i, Tendsto (fun n => r i n / Real.log (T i n)) atTop (𝓝 0)) :
    let S := {f : C(UnitAddCircle, ℝ) | ∀ i, ∀ B : ℝ,
      ∃ n, B < |pairing (α i) (T i n) f| / r i n}
    Dense S ∧ IsGδ S := by
  dsimp only
  let A (i : I) := {f : C(UnitAddCircle, ℝ) | ∀ B : ℝ,
    ∃ n, B < |pairing (α i) (T i n) f| / r i n}
  have hA (i : I) : Dense (A i) ∧ IsGδ (A i) :=
    sublog_unbounded_tests (α i) (T i) (r i) (hT i) (hr i) (hsmall i)
  have eqSets : {f : C(UnitAddCircle, ℝ) | ∀ i, ∀ B : ℝ,
      ∃ n, B < |pairing (α i) (T i n) f| / r i n} = ⋂ i, A i := by
    ext f
    simp [A]
  rw [eqSets]
  exact ⟨dense_iInter_of_Gδ (fun i => (hA i).2) (fun i => (hA i).1),
    IsGδ.iInter fun i => (hA i).2⟩

/-- In particular there is a single test with unbounded height-scaled pairings
along every prescribed sequence going to infinity (the test can depend on the sequence). -/
theorem exists_unbounded_test (α : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    ∃ f : C(UnitAddCircle, ℝ), ∀ B : ℝ, ∃ n, B < |pairing α (T n) f| := by
  have hsmall : Tendsto (fun n => (1 : ℝ) / Real.log (T n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hT)
  obtain ⟨f, hf⟩ :=
    (sublog_unbounded_tests α T (fun _ => 1) hT (fun _ => one_pos) hsmall).1.nonempty
  exact ⟨f, by simpa using hf⟩

end RiemannResearch.Analysis.FordZaharescuVariation
