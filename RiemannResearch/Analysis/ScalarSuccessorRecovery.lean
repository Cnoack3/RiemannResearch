/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.ParetoHarmonicGapLaw
import RiemannResearch.Analysis.ProjectedGapIdentifiability
import RiemannResearch.Analysis.PrimeDeterminantGapModes
import RiemannResearch.Analysis.HarmonicSuccessorModes
import RiemannResearch.Analysis.NegativeModeTests
import RiemannResearch.Analysis.NegativeModeApproximation
import RiemannResearch.Analysis.ParetoGapCube
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.FixedBandGapModes
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.RH.ParetoPalmModes
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the first gap from scalar negative modes

Source: the user’s Pareto–Mellin question and the negative mode argument
in FixedBandGapLaw. The target here is only a single probability measure
on the real line. The proof uses the lifted law of a constant path solely
to apply the general Laplace uniqueness theorem.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open SinePalmGapBlockSieve
open Set ParetoGap ActualOrdinatePath GapCube NegativeModes
open DyadicFirstGapContour
open InfiniteDyadicPrimePath (count_atTop)
open RiemannResearch.RH.Pareto.ResidueMellin (mode)

def scalarMode (b : ℝ) (R : ProbabilityMeasure ℝ) (k : ℤ) :=
  ∫ y, mode k (b*y) ∂R

def firstTest (f : ℝ → ℤ → ℕ → ℤ → ℝ) (T : ℝ) (k : ℤ) :=
  mean T fun j => f T k j 0

private def repeatGap (y : ℝ) : Path := fun _ => y

private theorem repeat_cont : Continuous repeatGap :=
  continuous_pi fun _ => continuous_id

private def repeatLaw (R : ProbabilityMeasure ℝ) : ProbabilityMeasure Path :=
  R.map repeat_cont.measurable.aemeasurable

private theorem repeat_first (R : ProbabilityMeasure ℝ) :
    (repeatLaw R).map (continuous_apply (0:ℤ)).measurable.aemeasurable = R := by
  apply Subtype.ext
  change (((repeatLaw R).map (continuous_apply (0:ℤ)).measurable.aemeasurable) :
    Measure ℝ) = (R : Measure ℝ)
  rw [ProbabilityMeasure.toMeasure_map,repeatLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_pi_apply _) repeat_cont.measurable]
  exact Measure.map_id

private theorem repeat_nn {R : ProbabilityMeasure ℝ}
    (h : ∀ᵐ y ∂(R : Measure ℝ), 0 ≤ y) :
    ∀ᵐ x ∂(repeatLaw R : Measure Path), nonneg x := by
  unfold nonneg
  rw [ae_all_iff]
  intro j
  rw [ae_iff,repeatLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply repeat_cont.measurable
      (show MeasurableSet {a : Path | ¬ 0 ≤ a j} from
        (measurableSet_le measurable_const (measurable_pi_apply j)).compl)]
  exact ae_iff.mp h

private theorem dyadic_nn :
    ∀ᶠ T : ℝ in atTop, ∀ᵐ y ∂(dyadicLaw T : Measure ℝ), 0 ≤ y := by
  filter_upwards [eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0]
    with T ht hc
  rw [← marginal_eq,ae_iff,ProbabilityMeasure.toMeasure_map,Measure.map_apply
    (show Measurable (fun x : Path => x 0) from measurable_pi_apply _)
    (show MeasurableSet {y : ℝ | ¬ 0 ≤ y} from
      (measurableSet_le measurable_const measurable_id).compl)]
  exact ae_iff.mp ((actual_nn ht hc).mono fun x h => h 0)

private theorem repeat_lap (s : List ℤ) (R : ProbabilityMeasure ℝ)
    (h : ∀ᵐ y ∂(R : Measure ℝ), 0 ≤ y) {b : ℝ} (hb : 0 < b) :
    (∫ x, lap s x ∂repeatLaw R) =
    ∫ y, ∏ _ : Fin 1, damp (s.length / b) (b*|y|) ∂R := by
  have hf : Continuous (lap s) := by
    suffices ∀ t : List ℤ, Continuous (fun x : Path => (t.map x).sum) from
      Real.continuous_exp.comp (this s).neg
    intro t
    induction t with
    | nil => exact continuous_const
    | cons i t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (continuous_apply i).add ih
  rw [repeatLaw,ProbabilityMeasure.toMeasure_map,
    integral_map repeat_cont.measurable.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  have hs : (s.map (repeatGap y)).sum = (s.length:ℝ)*y := by
    clear hf
    induction s with
    | nil => simp
    | cons i t ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons]
      simp only [repeatGap,Nat.cast_add,Nat.cast_one]
      ring
  simp only [lap,hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one,
    damp,abs_of_nonneg hy]
  rw [← mul_assoc,div_mul_cancel₀ _ hb.ne']

/-- Univariate recovery at one fixed band. No joint law, stationarity or
model moment hypotheses are required. -/
theorem scalar_recovery {b : ℝ} (hb : 0 < b) {R : ProbabilityMeasure ℝ}
    (hr : ∀ᵐ y ∂(R : Measure ℝ), 0 ≤ y)
    (hz : ∀ᵐ y ∂(R : Measure ℝ), osc (b * y) ≠ 0)
    (h : ∀ m : ℕ, 0 < m → Tendsto (fun T => scalarMode b (dyadicLaw T) (-(m:ℤ)))
      atTop (𝓝 (scalarMode b R (-(m:ℤ))))) :
    Tendsto dyadicLaw atTop (𝓝 R) := by
  let X (y : ℝ) (_ : Fin 1) := b*|y|
  have hm (i : Fin 1) : Measurable (fun y => X y i) := by unfold X; fun_prop
  have hx (y : ℝ) (i : Fin 1) : 0 ≤ X y i := mul_nonneg hb.le (abs_nonneg _)
  have hz' : ∀ᵐ y ∂(R : Measure ℝ), ∀ i, osc (X y i) ≠ 0 := by
    filter_upwards [hr,hz] with y hy hz'' i
    simpa only [X,abs_of_nonneg hy] using hz''
  have hn : Negative dyadicLaw R X := by
    intro m hp
    have he (S : ProbabilityMeasure ℝ) (hs : ∀ᵐ y ∂(S : Measure ℝ), 0 ≤ y) :
        (∫ y, ∏ i, mode (-(m i:ℤ)) (X y i) ∂S) = scalarMode b S (-(m 0:ℤ)) := by
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      simp [X,abs_of_nonneg hy]
    unfold Matches
    rw [he R hr]
    apply (h (m 0) (hp 0)).congr'
    exact dyadic_nn.mono fun T ht => (he _ ht).symm
  have hl (s : List ℤ) : Matches (fun T => repeatLaw (dyadicLaw T)) (repeatLaw R) (lap s) := by
    have hp := hn.laplace hm hx hz' (fun _ => s.length / b) (fun _ => by positivity)
    unfold Matches
    rw [repeat_lap s R hr hb]
    apply hp.congr'
    exact dyadic_nn.mono fun T ht => (repeat_lap s _ ht hb).symm
  have ht : Tendsto (fun T => repeatLaw (dyadicLaw T)) atTop (𝓝 (repeatLaw R)) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro t ht
    exact tendsto_of_laplace (P := fun n => repeatLaw (dyadicLaw (t n)))
      (ht.eventually (dyadic_nn.mono fun _ hu => repeat_nn hu)) (repeat_nn hr)
      (fun s => (hl s).comp ht)
  have hu := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht
    (continuous_apply (0:ℤ))
  simpa only [repeat_first] using hu

theorem scalar_marginal (T b : ℝ) (k : ℤ) :
    frequencies b (fun _ : Fin 1 => 0) (actualLaw T) (fun _ => k) =
      scalarMode b (dyadicLaw T) k := by
  rw [scalarMode,← marginal_eq,ProbabilityMeasure.toMeasure_map,
    integral_map (show Measurable (fun x : Path => x 0) from measurable_pi_apply _).aemeasurable
      (show Continuous (fun y : ℝ => mode k (b*y)) by unfold mode; fun_prop).aestronglyMeasurable]
  simp [frequencies]

def FirstNegative (b : ℝ) (f : ℝ → ℤ → ℕ → ℤ → ℝ) (R : ProbabilityMeasure ℝ) :=
  ∀ m : ℕ, 0 < m → Tendsto (fun T => firstTest f T (-(m:ℤ))) atTop
    (𝓝 (scalarMode b R (-(m:ℤ))))

theorem first_negative_iff {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℤ → ℕ → ℤ → ℝ}
    (hf : ∀ {d : ℕ} (r k : Fin d → ℤ),
      Tendsto (fun T => averages r k f T - frequencies b r (actualLaw T) k) atTop (𝓝 0)) :
    FirstNegative b f sineFirstGapLaw ↔ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  have hh (k : ℤ) : Tendsto (fun T => firstTest f T k - scalarMode b (dyadicLaw T) k)
      atTop (𝓝 0) := by
    have hu := hf (fun _ : Fin 1 => 0) (fun _ => k)
    simp only [scalar_marginal,averages,Fin.prod_univ_one] at hu
    exact hu
  constructor
  · intro h
    apply scalar_recovery hb
    · apply ae_iff.mpr
      exact measure_mono_null (fun y hy => (lt_of_not_ge hy).le) sineFirstGapLaw_Iic_zero
    · have ha : ∀ᵐ y ∂(sineFirstGapLaw : Measure ℝ), ∀ m : ℤ, y ≠ m/b := by
        rw [ae_all_iff]
        intro m
        simp only [ae_iff,not_not]
        exact sineFirstGapLaw_atomless (m/b)
      filter_upwards [ha] with y hy
      intro hz
      unfold osc at hz
      obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp (sq_eq_zero_iff.mp hz)
      apply hy m
      rw [eq_div_iff hb.ne']
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith only [hm]
    · intro m hm
      simpa only [sub_zero,sub_sub_cancel] using (h m hm).sub (hh (-(m:ℤ)))
  · intro h m _
    let k := -(m:ℤ)
    let F := BoundedContinuousFunction.mkOfBound
      (⟨fun y => mode k (b*y),by unfold mode; fun_prop⟩ : C(ℝ,ℝ)) 1 (by
        intro x y
        change |mode k (b*x)-mode k (b*y)| ≤ 1
        rw [abs_le]
        constructor <;> linarith [(mode_unit k (b*x)).1,(mode_unit k (b*x)).2,
          (mode_unit k (b*y)).1,(mode_unit k (b*y)).2])
    have ht : Tendsto (fun T => scalarMode b (dyadicLaw T) k)
        atTop (𝓝 (scalarMode b sineFirstGapLaw k)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F
    simpa only [sub_add_cancel,zero_add] using (hh k).add ht

theorem projected_iff_sinePalm {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    FirstNegative b (projectedProbe n b) sineFirstGapLaw ↔
      Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  rw [projectedProbe_eq]
  exact first_negative_iff hb (fun r k => probe_limit (site_scale_pos hn) hb r k)

theorem centered_iff_sinePalm {α b : ℝ} (ha : 0 < α) (hb : 0 < b) :
    FirstNegative b (centered α b) sineFirstGapLaw ↔
      Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) :=
  first_negative_iff hb (fun r k => centered_limit ha hb r k)

theorem determinant_iff_sinePalm {b : ℝ} (hb : 0 < b) :
    FirstNegative b (primeProbe b) sineFirstGapLaw ↔
      Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) :=
  first_negative_iff hb (fun r k => prime_limit b r k)

/--
info: 'RiemannResearch.Analysis.HarmonicGap.projected_iff_sinePalm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projected_iff_sinePalm

/--
info: 'RiemannResearch.Analysis.HarmonicGap.centered_iff_sinePalm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_iff_sinePalm

/--
info: 'RiemannResearch.Analysis.HarmonicGap.determinant_iff_sinePalm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms determinant_iff_sinePalm

/--
info: 'RiemannResearch.Analysis.HarmonicGap.scalar_recovery'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalar_recovery

/--
info: 'RiemannResearch.Analysis.HarmonicGap.scalar_marginal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalar_marginal

/--
info: 'RiemannResearch.Analysis.HarmonicGap.first_negative_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_negative_iff

end RiemannResearch.Analysis.HarmonicGap
