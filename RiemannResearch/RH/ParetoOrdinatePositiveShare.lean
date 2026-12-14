import RiemannResearch.RH.ExactHeadResidualTail
import RiemannResearch.Analysis.ExhaustiveProjectionWalk
import RiemannResearch.RH.ParetoAnnihilatorOneSided
import RiemannResearch.RH.ResidueClosureDensity
import RiemannResearch.RH.BaezDuarteNaturalApproximation
import RiemannResearch.RH.CenteredMeanSquarefreeConverse
import RiemannResearch.RH.ParetoFirstSiteMobiusLoads
import RiemannResearch.RH.ParetoFirstSiteFourierGram
import RiemannResearch.RH.ParetoOrdinatePairError
import RiemannResearch.Analysis.CoprimeRatioPrimeWord
import RiemannResearch.Analysis.ActualInfinitePrimeTorus
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.CompactGaugeOrbitLaw
import RiemannResearch.Analysis.InfiniteTorusCharacters
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.RH.ParetoOrdinateCosineCompleteness
import RiemannResearch.RH.ParetoOrdinateCenteredFluctuations
import RiemannResearch.RH.ParetoOrdinateVarianceBounds
import RiemannResearch.RH.ParetoHilbertPhysical
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.ParetoWeights
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Completeness on every positive fraction of the ordinate sample

Use every analytic zero copy as in ParetoOrdinateCosineCompleteness. An
observation in a fixed Pareto direction is continuous on the prime torus
and real analytic along its dense logarithmic flow. If the observation
vanished along one whole translate, completeness would kill the direction.
Isolated zeros and translation invariance then give zero Haar mass. Weak
convergence promotes this fact to a uniform small-reading bound.

The finite first-site criterion leaves one arithmetic question open. Does
some positive fraction persist for every tolerance on cofinal cutoffs?
No law of gaps or independence of a chosen subset is required.
-/

noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open RiemannResearch.Analysis ActualZeroOrdinate ActualInfinitePrimeTorus
open CompactCharacter CompactGaugeOrbitLaw CoefficientStabilization

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩

/-- The continuous scalar readout on the full prime torus. Physical site
`k+1` uses the word with its prime factors, counted with repetitions. -/
def torusReading (v : ThresholdHilbert) (x : PrimeTorus) : ℝ :=
  ∑' k : ℕ, rowCoefficient v k * (character (positiveFactors (k+1)) x).re

private theorem word_norm_one (w : PrimeWord) (x : PrimeTorus) :
    ‖character w x‖ = 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rcases a with ⟨p,k⟩
    rw [character, ContinuousMap.mul_apply, norm_mul, ih, mul_one]
    exact Circle.norm_coe _

private theorem readout_abs_sum (v : ThresholdHilbert) :
    Summable (fun k => |rowCoefficient v k|) := by
  simpa only [rowCoefficient, abs_mul, abs_of_pos (paretoWeight_pos _)] using
    hilbertGibbsPhysical_abs_summable v

theorem continuous_torusReading (v : ThresholdHilbert) : Continuous (torusReading v) := by
  apply continuous_tsum (fun k => continuous_const.mul
    (Complex.continuous_re.comp (character (positiveFactors (k+1))).continuous))
    (readout_abs_sum v)
  intro k x
  change ‖rowCoefficient v k * (character (positiveFactors (k+1)) x).re‖ ≤ |rowCoefficient v k|
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans_eq
    (word_norm_one _ _))

theorem torusReading_phasePoint (v : ThresholdHilbert) (t : ℝ) :
    torusReading v (phasePoint t) = inner ℝ (cosineRow t) v := by
  rw [torusReading, hilbertGibbs_inner_physical]
  apply tsum_congr
  intro k
  have hc : hilbertGibbsPhysical (cosineRow t) k =
      Real.cos (Real.log ((k + 1 : ℕ) : ℝ) * t) := by
    change Real.sqrt (paretoWeight k) * _ / Real.sqrt (paretoWeight k) = _
    field_simp [(Real.sqrt_pos.mpr (paretoWeight_pos k)).ne']
  rw [character_phasePoint, positiveFactors_frequency _ (by omega),
    ZeroOrdinate.phase, Complex.exp_ofReal_mul_I_re, hc, rowCoefficient]
  ring

/-- The quarter power provides a common majorant for the complexified flow. -/
theorem rowCoefficient_quarter_summable (v : ThresholdHilbert) :
    Summable (fun k : ℕ => |rowCoefficient v k| * ((k:ℝ)+1)^(1/4:ℝ)) := by
  have hp : Summable (fun k : ℕ => ((k:ℝ)+1)^(-3/2:ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1))
  apply ((hilbert_coordinate_square_summable v).add hp).of_nonneg_of_le
    (fun k => by positivity)
  intro k
  let x := (k:ℝ) + 1
  have hx : 0 < x := by unfold x; positivity
  have hw : paretoWeight k * (x^(1/4:ℝ))^2 ≤ x^(-3/2:ℝ) := by
    have he : (x^(1/4:ℝ))^2 = x^(-3/2:ℝ) * (x*x) := by
      rw [← Real.rpow_mul_natCast hx.le, ← pow_two x, ← Real.rpow_natCast, ← Real.rpow_add hx]
      norm_num
    rw [he, paretoWeight]
    change 1 / (x * ((k:ℝ)+2)) * _ ≤ _
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    simpa only [mul_comm, mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (show x ≤ (k:ℝ)+2 by unfold x; linarith) hx.le)
      (Real.rpow_nonneg hx.le (-3/2))
  have hs : (|rowCoefficient v k| * x^(1/4:ℝ))^2 ≤ (v k)^2 * x^(-3/2:ℝ) := by
    rw [mul_pow, sq_abs, rowCoefficient_sq, mul_comm (paretoWeight k), mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
  change |rowCoefficient v k| * x^(1/4:ℝ) ≤ (v k)^2 + x^(-3/2:ℝ)
  have hn := Real.rpow_nonneg hx.le (-3/2)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hs, sq_nonneg ((v k)^2), sq_nonneg (x^(-3/2:ℝ)),
    mul_nonneg (sq_nonneg (v k)) hn]

/-- Complexify the flow parameter before taking the real part. -/
private def liftReading (v : ThresholdHilbert) (x : PrimeTorus) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (rowCoefficient v k : ℂ) *
    (Complex.exp ((Real.log ((k+1:ℕ):ℝ) : ℂ) * z * Complex.I) *
      character (positiveFactors (k+1)) x)

private theorem lift_dom (v : ThresholdHilbert) (x : PrimeTorus) (k : ℕ)
    (z : ℂ) (hz : -(1 / 4 : ℝ) < z.im) :
    ‖(rowCoefficient v k : ℂ) *
      (Complex.exp ((Real.log ((k+1:ℕ):ℝ) : ℂ) * z * Complex.I) *
        character (positiveFactors (k+1)) x)‖ ≤
      |rowCoefficient v k| * ((k:ℝ)+1)^(1/4:ℝ) := by
  rw [norm_mul, norm_mul, word_norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp, Complex.mul_I_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  have hl := Real.log_nonneg (show 1 ≤ (k:ℝ)+1 by simp)
  nlinarith only [mul_nonneg hl (show 0 ≤ z.im + 1/4 by linarith)]

private theorem lift_analytic (v : ThresholdHilbert) (x : PrimeTorus) (t : ℝ) :
    AnalyticAt ℂ (liftReading v x) (t:ℂ) := by
  let U := {z : ℂ | -(1 / 4 : ℝ) < z.im}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (liftReading v x) U := by
    unfold liftReading
    apply Complex.differentiableOn_tsum_of_summable_norm
      (rowCoefficient_quarter_summable v) _ ho (lift_dom v x)
    intro k
    fun_prop
  exact hd.analyticOnNhd ho _ (by simp [U])

theorem analytic_torusReading_flow (v : ThresholdHilbert) (x : PrimeTorus) :
    AnalyticOnNhd ℝ (fun t : ℝ => torusReading v (phasePoint t * x)) univ := by
  have he (t : ℝ) : torusReading v (phasePoint t * x) = (liftReading v x (t:ℂ)).re := by
    have hs : Summable (fun k : ℕ => (rowCoefficient v k : ℂ) *
        (Complex.exp ((Real.log ((k+1:ℕ):ℝ) : ℂ) * (t:ℂ) * Complex.I) *
          character (positiveFactors (k+1)) x)) :=
      Summable.of_norm_bounded (rowCoefficient_quarter_summable v)
        (fun k => lift_dom v x k _ (by simp))
    rw [torusReading, liftReading, Complex.re_tsum hs]
    apply tsum_congr
    intro k
    rw [character_mul_point, character_phasePoint, positiveFactors_frequency _ (by omega),
      ZeroOrdinate.phase, Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp_rw [he]
  intro t _
  have ha : AnalyticAt ℝ (liftReading v x) (t:ℂ) := (lift_analytic v x t).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt t))

/-- The actual flow is dense, by convergence to a translation invariant
probability with full support. -/
theorem dense_phase_flow : DenseRange phasePoint := by
  let μ : Measure PrimeTorus := primeHaar
  have : μ.IsMulLeftInvariant := ⟨fun y => congrArg
    (fun p : ProbabilityMeasure PrimeTorus => (p : Measure PrimeTorus))
    (primeHaar_translation y)⟩
  have : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) univ isCompact_univ (by simp [μ])
  rw [DenseRange, dense_iff_inter_open]
  intro U hu hn
  by_contra he
  have hz : (fun T => (empiricalProbability T : Measure PrimeTorus) U) =ᶠ[atTop]
      fun _ => 0 := by
    filter_upwards [eventually_count_pos] with T hT
    rw [empiricalProbability_eq_raw _ hT, rawEmpiricalMeasure, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hnone : phasePoint (i.1.val.im) ∉ U :=
      fun h => he ⟨_, h, i.1.val.im, rfl⟩
    rw [Measure.smul_apply, Measure.dirac_apply' _ hu.measurableSet,
      Set.indicator_of_notMem hnone, smul_zero]
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_primeHaar hu
  rw [Filter.liminf_congr hz, Filter.liminf_const] at hlim
  exact (hu.measure_pos μ hn).not_ge hlim

private theorem reading_ext (v : ThresholdHilbert)
    (h : ∀ t : ℝ, inner ℝ (cosineRow t) v = 0) : v = 0 := by
  let A := (Submodule.span ℝ (Set.range actualRow))
  have hmem : v ∈ Aᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact h i.1.1.im
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hh : v ∈ A.topologicalClosureᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact (Aᗮ).le_orthogonal_orthogonal hmem
  rw [show A.topologicalClosure = ⊤ from actualRow_span_dense] at hh
  simpa using hh

private theorem isolated_reading (v : ThresholdHilbert) (hv : v ≠ 0)
    (x : PrimeTorus) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, torusReading v (phasePoint t * x) ≠ 0 := by
  by_contra h
  have hf : ∃ᶠ t : ℝ in 𝓝[≠] 0, torusReading v (phasePoint t * x) = 0 := by
    exact h
  have he : EqOn (fun t : ℝ => torusReading v (phasePoint t * x)) (fun _ => 0) univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (analytic_torusReading_flow v x) analyticOnNhd_const isPreconnected_univ
      (mem_univ 0) hf
  have hfun : (fun y : PrimeTorus => torusReading v (y * x)) = fun _ => 0 :=
    dense_phase_flow.equalizer ((continuous_torusReading v).comp
      (continuous_id.mul continuous_const)) continuous_const (funext fun t => he (mem_univ t))
  apply hv
  apply reading_ext
  intro t
  simpa only [div_mul_cancel, torusReading_phasePoint] using congrFun hfun (phasePoint t / x)

/-- A nonzero direction has a Haar-null zero set. A sequence of arbitrarily
small nonzero translations eventually misses the zero set at each point.
All the translates have exactly the same Haar measure. -/
theorem torusReading_zero_null (v : ThresholdHilbert) (hv : v ≠ 0) :
    (primeHaar : Measure PrimeTorus) {x | torusReading v x = 0} = 0 := by
  let μ : Measure PrimeTorus := primeHaar
  let A := {x | torusReading v x = 0}
  have hm : MeasurableSet A :=
    (isClosed_eq (continuous_torusReading v) continuous_const).measurableSet
  let t (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[≠] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => show t n ≠ 0 by unfold t; positivity)⟩
  let B (n : ℕ) := (fun x => phasePoint (t n) * x) ⁻¹' A
  have hmB (n : ℕ) : MeasurableSet (B n) :=
    (continuous_const.mul continuous_id : Continuous
      (fun x : PrimeTorus => phasePoint (t n) * x)).measurable hm
  have he (n : ℕ) : μ (B n) = μ A := by
    change (primeHaar : Measure PrimeTorus) ((fun x => phasePoint (t n) * x) ⁻¹' A) = _
    have hmeas : AEMeasurable (fun x : PrimeTorus => phasePoint (t n) * x)
        (primeHaar : Measure PrimeTorus) :=
      (continuous_const.mul continuous_id :
        Continuous (fun x : PrimeTorus => phasePoint (t n) * x)).measurable.aemeasurable
    rw [← ProbabilityMeasure.map_apply' primeHaar hmeas hm, primeHaar_translation]
  let U (m : ℕ) := ⋃ n ≥ m, B n
  have hU (m : ℕ) : MeasurableSet (U m) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hmB n
  have hmU : Antitone U := by
    intro i j hij
    intro x hx
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n, hij.trans hn, hx⟩
  have hE : (⋂ m, U m) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨m,hmx⟩ := eventually_atTop.1 (ht.eventually (isolated_reading v hv x))
    obtain ⟨n,hn,hh⟩ := mem_iUnion₂.mp (mem_iInter.mp hx m)
    exact hmx n hn hh
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hU n).nullMeasurableSet) hmU ⟨0, measure_ne_top _ _⟩
  rw [hE, measure_empty] at hlim
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' hlim
  intro n
  change μ A ≤ μ (U n)
  rw [← he n]
  exact measure_mono (fun x hx => mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩)

/-- A fixed tolerance can make the limiting upper mass as small as desired. -/
theorem torusReading_small (v : ThresholdHilbert) (hv : v ≠ 0)
    {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ (primeHaar : Measure PrimeTorus)
      {x | |torusReading v x| ≤ ε} < a := by
  let μ : Measure PrimeTorus := primeHaar
  let t (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  let F (n : ℕ) := {x | |torusReading v x| ≤ t n}
  have hm (n : ℕ) : MeasurableSet (F n) :=
    (isClosed_le (continuous_torusReading v).abs continuous_const).measurableSet
  have hanti : Antitone F := by
    intro i j hij x hx
    exact (show |torusReading v x| ≤ t j from hx).trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hzero : (⋂ n, F n) = {x | torusReading v x = 0} := by
    ext x
    rw [mem_iInter]
    change (∀ n, |torusReading v x| ≤ t n) ↔ torusReading v x = 0
    constructor
    · intro h
      exact abs_nonpos_iff.mp (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h)
    · intro h n
      rw [h, abs_zero]
      unfold t
      positivity
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have he : μ (⋂ n, F n) = 0 := by
    rw [hzero]
    exact torusReading_zero_null v hv
  rw [he] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const ha).exists
  exact ⟨t n, by unfold t; positivity, hn⟩

open scoped Classical in
/-- Fraction of actual positive zero occurrences in a set of heights.
An empty cutoff contributes zero. -/
def ordinateShare (T : ℝ) (S : Set ℝ) : ℝ≥0∞ :=
  ∑ i : Copies T, if copyOrdinate T i ∈ S then ENNReal.ofReal ((Ncount 0 T : ℝ)⁻¹) else 0

theorem ordinateShare_mono (T : ℝ) {S U : Set ℝ} (h : S ⊆ U) :
    ordinateShare T S ≤ ordinateShare T U := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : copyOrdinate T i ∈ S
  · simp [hi, h hi]
  · simp [hi]

theorem ordinateShare_phase (T : ℝ) (hT : 0 < Ncount 0 T)
    (A : Set PrimeTorus) (ha : MeasurableSet A) :
    ordinateShare T (phasePoint ⁻¹' A) = (empiricalProbability T : Measure PrimeTorus) A := by
  classical
  rw [empiricalProbability_eq_raw _ hT, rawEmpiricalMeasure, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, Measure.dirac_apply' _ ha]
  by_cases hi : phasePoint i.1.val.im ∈ A <;>
    simp [copyOrdinate, hi]

theorem ordinateShare_univ (T : ℝ) (hT : 0 < Ncount 0 T) : ordinateShare T univ = 1 := by
  simpa using ordinateShare_phase T hT univ MeasurableSet.univ

/-- For a nonzero Pareto observable, arbitrarily narrow bands about zero
cannot retain a fixed positive fraction along unbounded cutoffs. -/
theorem small_reading_share (v : ThresholdHilbert) (hv : v ≠ 0)
    {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in atTop,
      ordinateShare T {t | |inner ℝ (cosineRow t) v| ≤ ε} < a := by
  obtain ⟨ε,hε,hsmall⟩ := torusReading_small v hv ha
  let A := {x | |torusReading v x| ≤ ε}
  have hc : IsClosed A := isClosed_le (continuous_torusReading v).abs continuous_const
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_primeHaar hc
  have he : {t | |inner ℝ (cosineRow t) v| ≤ ε} = phasePoint ⁻¹' A := by
    ext t
    simp [A, torusReading_phasePoint]
  refine ⟨ε,hε,?_⟩
  rw [limsup_le_iff] at hlim
  filter_upwards [eventually_count_pos, hlim a hsmall] with T hT h
  rw [he, ordinateShare_phase T hT A hc.measurableSet]
  exact h

/-- Completeness survives restriction to any set of heights with
positive upper occurrence density. No independence of the selection is needed. -/
theorem positive_share_span_dense (S : Set ℝ)
    (hs : ∃ a : ℝ≥0∞, 0 < a ∧ ∃ᶠ T : ℝ in atTop, a ≤ ordinateShare T S) :
    (Submodule.span ℝ (cosineRow '' S)).topologicalClosure = ⊤ := by
  let W := Submodule.span ℝ (cosineRow '' S)
  have ho : Wᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    by_contra hn
    obtain ⟨a,ha,hfreq⟩ := hs
    obtain ⟨ε,hε,hsmall⟩ := small_reading_share v hn ha
    obtain ⟨T,hT,hl⟩ := (hfreq.and_eventually hsmall).exists
    apply hl.not_ge
    apply hT.trans
    apply ordinateShare_mono
    intro t ht
    have he := (W.mem_orthogonal v).mp hv (cosineRow t)
      (Submodule.subset_span (mem_image_of_mem cosineRow ht))
    exact (show |inner ℝ (cosineRow t) v| ≤ ε by rw [he, abs_zero]; exact hε.le)
  rw [← Submodule.orthogonal_orthogonal_eq_closure, show Wᗮ = ⊥ from ho]
  simp

/-- A finite-rank form of the criterion. The same positive fraction must
work for all tolerances, but each tolerance can use different cutoffs. -/
theorem rh_iff_frequent_finite_small_readings {r : ℝ → ℕ} (hr : Tendsto r atTop atTop) :
    RiemannHypothesis ↔
      ∃ a : ℝ≥0∞, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ in atTop,
        a ≤ ordinateShare T {t | |inner ℝ (cosineRow t) (finiteSiteResidual (r T))| ≤ ε} := by
  have hlim := finiteSiteResidual_tendsto.comp hr
  constructor
  · intro hRH
    rw [firstSiteResidual_zero_iff.mpr hRH] at hlim
    refine ⟨1, one_pos, ?_⟩
    intro ε hε
    apply Eventually.frequently
    have hzn := hlim.norm
    rw [norm_zero] at hzn
    filter_upwards [eventually_count_pos, hzn.eventually_lt_const hε]
      with T hT h
    rw [← ordinateShare_univ T hT]
    apply ordinateShare_mono
    intro t _
    change |inner ℝ (cosineRow t) (finiteSiteResidual (r T))| ≤ ε
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (cosineRow_norm_le_one t)).trans h.le)
  · rintro ⟨a,ha,hpos⟩
    apply firstSiteResidual_zero_iff.mp
    by_contra hn
    obtain ⟨ε,hε,hsmall⟩ := small_reading_share firstSiteResidual hn ha
    have hclose := (tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually_lt_const (half_pos hε)
    obtain ⟨T,hT,hl,hc⟩ := ((hpos (ε/2) (half_pos hε)).and_eventually
      (hsmall.and hclose)).exists
    apply hl.not_ge
    apply hT.trans
    apply ordinateShare_mono
    intro t ht
    change |inner ℝ (cosineRow t) (finiteSiteResidual (r T))| ≤ ε/2 at ht
    change |inner ℝ (cosineRow t) firstSiteResidual| ≤ ε
    have hd : |inner ℝ (cosineRow t) (finiteSiteResidual (r T) - firstSiteResidual)| ≤ ε/2 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (cosineRow_norm_le_one t)).trans hc.le)
    rw [inner_sub_right] at hd
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1, (abs_le.mp hd).2],
      by linarith [(abs_le.mp ht).2, (abs_le.mp hd).1]⟩

private theorem row_physical_abs (t : ℝ) (n : ℕ) (hn : 0 < n) :
    |hilbertSequence (cosineRow t) n| ≤ 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [hilbertSequence_succ]
    change |Real.sqrt (paretoWeight k) * Real.cos (Real.log ((k+1:ℕ):ℝ) * t) /
      Real.sqrt (paretoWeight k)| ≤ 1
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (paretoWeight_pos k)).ne']
    exact Real.abs_cos_le_one _

/-- For a single row a lower bound on the projected physical sequence already
implies exact membership. Its constant can depend arbitrarily on the row. -/
theorem projected_row_bounded_below_iff (t : ℝ) :
    (∃ C : ℝ, ∀ n : ℕ, 0 < n →
      C ≤ hilbertSequence (closedSpace.starProjection (cosineRow t)) n) ↔
      cosineRow t ∈ closedSpace := by
  constructor
  · rintro ⟨C,hC⟩
    have hz : closedSpaceᗮ.starProjection (cosineRow t) = 0 := by
      apply annihilator_eq_zero_of_upper_bound _ (closedSpaceᗮ.starProjection_apply_mem _)
      refine ⟨1-C, ?_⟩
      intro n hn
      rw [Submodule.starProjection_orthogonal_val]
      change hilbertSequenceLinear (_ - _) n ≤ _
      rw [map_sub, Pi.sub_apply]
      exact sub_le_sub (le_trans (le_abs_self _) (row_physical_abs t n hn)) (hC n hn)
    rw [Submodule.starProjection_orthogonal_val] at hz
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm
  · intro h
    rw [Submodule.starProjection_eq_self_iff.mpr h]
    exact ⟨-1, fun n hn => (abs_le.mp (row_physical_abs t n hn)).1⟩

/-- No uniformity of the physical lower bounds across the selected rows
is needed. Positive upper density of the good ordinates would suffice. -/
theorem rh_iff_positive_share_projected_below :
    RiemannHypothesis ↔
      ∃ a : ℝ≥0∞, 0 < a ∧ ∃ᶠ T : ℝ in atTop, a ≤ ordinateShare T
        {t | ∃ C : ℝ, ∀ n : ℕ, 0 < n →
          C ≤ hilbertSequence (closedSpace.starProjection (cosineRow t)) n} := by
  have he : RiemannHypothesis ↔ closedSpace = ⊤ :=
    (PrimePowerSchur.CenteredMeanSnake.riemannHypothesis_iff_naturalApproximation.trans
      BaezDuarte.naturalApproximation_iff_one_mem).trans closedSpace_eq_top_iff_one_mem.symm
  have hset : {t | ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      C ≤ hilbertSequence (closedSpace.starProjection (cosineRow t)) n} =
      {t | cosineRow t ∈ closedSpace} := Set.ext projected_row_bounded_below_iff
  rw [he, hset]
  constructor
  · intro h
    refine ⟨1, one_pos, Eventually.frequently ?_⟩
    filter_upwards [eventually_count_pos] with T hT
    rw [← ordinateShare_univ T hT]
    exact ordinateShare_mono T (fun t _ => show cosineRow t ∈ closedSpace by rw [h]; trivial)
  · intro hs
    have ht := positive_share_span_dense _ hs
    have hsub : Submodule.span ℝ (cosineRow '' {t | cosineRow t ∈ closedSpace}) ≤
        closedSpace := Submodule.span_le.mpr (by rintro _ ⟨t,ht,rfl⟩; exact ht)
    have hc := Submodule.topologicalClosure_minimal _ hsub
      (show IsClosed (closedSpace : Set ThresholdHilbert) from
        Submodule.isClosed_topologicalClosure _)
    rw [ht] at hc
    exact top_unique hc

/-- The canonical Möbius trial passes every unprojected cosine test uniformly,
even as the tested height varies with the trial. -/
theorem uniform_mobius_row_readings {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |inner ℝ (cosineRow t) (firstSiteMobiusError N)| < ε := by
  filter_upwards [firstSiteLoadBound_tendsto.eventually_lt_const hε] with N hN
  exact fun t => (firstSiteMobius_pairing_le N (cosineRow t) (row_physical_abs t)).trans_lt hN

/-- The missing projected reading is exactly the residual of the finite fit.
Orthogonal projection can discard cancellations in an individual test. -/
theorem projected_mobius_reading (N r : ℕ) (hr : 2 * N + 1 ≤ r) (t : ℝ) :
    inner ℝ ((finiteSpace r)ᗮ.starProjection (cosineRow t)) (firstSiteMobiusError N) =
      inner ℝ (cosineRow t) (finiteSiteResidual r) := by
  have hm : firstSiteMobiusTrial N ∈ finiteSpace r :=
    ExhaustiveWalk.walkSpan_mono residueAtom id hr (firstSiteMobiusTrial_mem N)
  have hz : (finiteSpace r)ᗮ.starProjection (firstSiteMobiusTrial N) = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hm,
      sub_self]
  rw [(finiteSpace r)ᗮ.inner_starProjection_left_eq_right, firstSiteMobiusError,
    map_sub, hz, sub_zero]
  rfl

/-- Energy in the physical tail, divided by the Pareto mass of that tail. -/
def tailAverage (N : ℕ) (u : ThresholdHilbert) : ℝ :=
  ((N : ℝ) + 1) * ‖hilbertTailShift u N‖^2

theorem tailAverage_cosine_le_one (N : ℕ) (t : ℝ) : tailAverage N (cosineRow t) ≤ 1 := by
  have he := hilbertTailShift_norm_sq_le_of_bounded (cosineRow t) N 1
    zero_le_one (row_physical_abs t)
  rw [one_pow, le_div_iff₀ (by positivity), mul_comm] at he
  exact he

/-- Cauchy–Schwarz is applied only on the support of the Möbius error. -/
theorem finite_reading_sq_le_tail (N r : ℕ) (hr : 2 * N + 1 ≤ r) (t : ℝ) :
    (inner ℝ (cosineRow t) (finiteSiteResidual r))^2 ≤
      tailAverage N ((finiteSpace r)ᗮ.starProjection (cosineRow t)) *
        firstSiteLoadBound N ^ 2 := by
  rw [← projected_mobius_reading N r hr, firstSiteLoadBound, Real.sq_sqrt (by positivity)]
  apply (hilbertTailShift_inner_sq_le _ _ N (firstSiteMobiusError_head N)).trans_eq
  rw [tailAverage]
  field_simp

/-- Failure of RH would force growth on almost all the original occurrences,
even when the cutoff and rank are chosen separately for each ordinate.
The budget may grow as long as its product with the squared load vanishes. -/
theorem adaptive_tail_escape_of_not_rh (hn : ¬ RiemannHypothesis)
    (B : ℕ → ℝ) (hb : Tendsto (fun N => B N * firstSiteLoadBound N ^ 2) atTop (𝓝 0))
    {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ M : ℕ, ∀ᶠ T : ℝ in atTop, ordinateShare T
      {t | ∃ N ≥ M, ∃ r ≥ 2*N+1,
        tailAverage N ((finiteSpace r)ᗮ.starProjection (cosineRow t)) ≤ B N} < a := by
  have hne := mt firstSiteResidual_zero_iff.mp hn
  obtain ⟨ε,hε,hsmall⟩ := small_reading_share _ hne ha
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hb.eventually_lt_const (pow_pos (half_pos hε) 2))
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp finiteSiteResidual_tendsto).eventually_lt_const
      (half_pos hε))
  refine ⟨max L K, ?_⟩
  filter_upwards [hsmall] with T hT
  apply lt_of_le_of_lt _ hT
  apply ordinateShare_mono
  rintro t ⟨N,hN,r,hr,hB⟩
  have hs := (finite_reading_sq_le_tail N r hr t).trans
    (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  have ht : |inner ℝ (cosineRow t) (finiteSiteResidual r)| ≤ ε/2 := by
    apply le_of_sq_le_sq _ (half_pos hε).le
    rw [sq_abs]
    exact hs.trans (hL N (by omega)).le
  have hd : |inner ℝ (cosineRow t) (finiteSiteResidual r - firstSiteResidual)| ≤ ε/2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (cosineRow_norm_le_one t)).trans (hK r (by omega)).le)
  rw [inner_sub_right] at hd
  change |inner ℝ (cosineRow t) firstSiteResidual| ≤ ε
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1, (abs_le.mp hd).2],
    by linarith [(abs_le.mp ht).2, (abs_le.mp hd).1]⟩

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.positive_share_span_dense' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positive_share_span_dense

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_iff_frequent_finite_small_readings' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_iff_frequent_finite_small_readings

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_iff_positive_share_projected_below' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_iff_positive_share_projected_below

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.adaptive_tail_escape_of_not_rh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_tail_escape_of_not_rh

end RiemannResearch.RH.Pareto.OrdinateCosine
