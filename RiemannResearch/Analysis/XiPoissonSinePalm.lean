import RiemannResearch.Analysis.XiPoissonJoint
import RiemannResearch.Analysis.PoissonWindowLaplace
import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Analysis.SineVoidInterval
import RiemannResearch.Analysis.SinePoissonIntegrability
import RiemannResearch.Analysis.ActualRationalJointVoid
import RiemannResearch.Analysis.ActualUnfoldedOccurrenceMeasure
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicVoidStopLoss
import RiemannResearch.Analysis.DyadicVoidComparison
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.SineFredholmSurvival
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Probability.OrderedPalmPositions
import RiemannResearch.Probability.SinePalmWindowLaw
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# From joint ξ readings to ordinary sine windows and the first Palm gap

Source: user-provided argument, *Prime powers, zeta ordinates and the twin-prime
surplus*, pp. 12–15. The joint transform limit is a hypothesis about actual
heights. The probes may have arbitrary positive widths. The GUE conclusion
is the rational finite-union avoidance criterion, and the Palm conclusion is
the first gap to the right in the bulk, including all occurrences at ties.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PoissonWindow
open MontgomeryPositiveGap AriasRodgersHeight DyadicVoid DyadicFirstGapContour
open RiemannResearch.Probability.OrderedPalm PrimeCountingWindow SinePalmGapBlockSieve

/-- Convergence is a separate arithmetic input to the theorem. -/
def JointLaplace (P : Measure Config) : Prop :=
  ∀ p : Probe, Tendsto (fun T => joint T p) atTop (𝓝 (sineCloud.laplace P p))

theorem joint_to_sine (rh : RiemannHypothesis) {P : Measure Config} [IsProbabilityMeasure P]
    (law : SineVoidLaw P) (hf : sineCloud.finite P) (hl : JointLaplace P) :
    actualRationalHoleLimit := by
  intro k a b hab
  have hc : ∀ p, Tendsto (fun T => (actual T).laplace (heightMeasure T) p)
      atTop (𝓝 (sineCloud.laplace P p)) := fun p =>
    (hl p).congr' ((eventually_gt_atTop (1:ℝ)).mono fun T ht => joint_eq rh ht p)
  have hi (i : Fin k) : Regular sineCloud P (Ioc (a i : ℝ) (b i : ℝ)) :=
    regular_Ioc (V := sineFredholmVoid)
      (fun _ hs => (sineFredholmVoid_hasDerivAt hs).continuousAt)
      (fun l r _ => law.interval l r) _ _
  have hu (s : Finset (Fin k)) :
      Regular sineCloud P (⋃ i ∈ s, Ioc (a i : ℝ) (b i : ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (regular_empty (Y := sineCloud) (ν := P))
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hi i).union ih
  rw [rationalSineHole_eq_law law]
  apply (hole_limit (actual_finite rh) hf hc (hu Finset.univ)).congr'
  simp only [rationalUnionWindow,Finset.mem_univ,iUnion_true]
  exact hole_eq_unfolded _ _ (fun i => by exact_mod_cast hab i)

private theorem height_hole {T s : ℝ} (ht : 1 < T) (hs : 0 ≤ s) :
    (heightMeasure T).real ((actual T).hole (Ioc 0 s)) = voidAt T s := by
  have hp : 0 < T := zero_lt_one.trans ht
  have hL := DyadicAnchoredSinePairs.scale_pos ht
  have he : (actual T).hole (Ioc 0 s) ∩ Ioo T (2*T) =
      flat (s / unfoldingScale T) ∩ Ioo T (2*T) := by
    ext u
    rw [mem_inter_iff,mem_inter_iff]
    by_cases hu : u ∈ Ioo T (2*T)
    · rw [no_point ht, translatedCount,zero_div,add_zero]
      change _ ↔ Ncount 0 (u+s/unfoldingScale T) = Ncount 0 u ∧ _
      rw [Ncount_add (hp.trans hu.1).le (le_add_of_nonneg_right (div_nonneg hs hL.le))]
      simp
    · simp [hu]
  rw [heightMeasure,measureReal_def,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioo,he, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)]
  have he' : volume (flat (s / unfoldingScale T) ∩ Ioo T (2*T)) =
      volume (flat (s / unfoldingScale T) ∩ Ico T (2*T)) := by
    apply measure_congr
    filter_upwards [Ioo_ae_eq_Ico (μ := volume) (a := T) (b := 2*T)] with x hx
    exact congrArg (fun p : Prop => x ∈ flat (s / unfoldingScale T) ∧ p) hx
  rw [he',voidAt,measureReal_def,div_eq_mul_inv _ T,mul_comm T⁻¹]

theorem ordinary_void_of_sine (h : actualRationalHoleLimit) {q : ℚ} (hq : 0 < q) :
    Tendsto (fun T => voidAt T q) atTop (𝓝 (sineFredholmVoid q)) := by
  let a : Fin 1 → ℚ := fun _ => 0
  let b : Fin 1 → ℚ := fun _ => q
  have hc : (rationalUnionWindow a b).carrier = Ioc (0:ℝ) (q:ℝ) := by
    simp [rationalUnionWindow,a,b]
  have he : rationalSineHole a b = sineFredholmVoid q := by
    rw [rationalSineHole,windowSeries_eq_integral]
    simp only [hc,sineFredholmVoid,sineWindowCoefficient]
  have hh := h 1 a b (fun _ => hq.le)
  rw [he,hc] at hh
  apply hh.congr'
  have hp : 0 ≤ (q:ℝ) := by positivity
  have hm := hole_eq_unfolded (fun _ : Fin 1 => 0) (fun _ => (q:ℝ)) (fun _ => hp)
  simp only [iUnion_const] at hm
  filter_upwards [hm,eventually_gt_atTop (1:ℝ)] with T hT ht
  exact hT.symm.trans (height_hole ht hp)

/-- The final arrow needs only the unrooted joint void criterion. -/
theorem sine_to_palm (h : actualRationalHoleLimit) :
    Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  apply fredholm_lower_iff_first_gap.mp
  intro q hq ε he
  have hl := (ordinary_void_of_sine h hq).sub
    (ordinary_void_of_sine h (show 0 < 2*q by positivity))
  exact (hl.eventually_const_lt (show sineFredholmVoid q - sineFredholmVoid ↑(2*q) - ε <
    sineFredholmVoid q - sineFredholmVoid ↑(2*q) by linarith)).mono fun _ ht => ht.le

theorem palm_survival_of_sine (h : actualRationalHoleLimit) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => (dyadicLaw T : Measure ℝ).real (Ioi s)) atTop
      (𝓝 (palmTwoGapVoid 0 s)) := by
  have hn : (sineFirstGapLaw : Measure ℝ) (frontier (Ioi s)) = 0 := by
    rw [frontier_Ioi,sineFirstGapLaw_atomless]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (sine_to_palm h) hn
  rw [← sineFirstGapLaw_survival hs]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- Conditional reduction for the actual ordinates, including the gap-zero threshold. -/
theorem rh_jointLaplace_sine_palm (rh : RiemannHypothesis)
    (sine : SineProcessExists) (hl : JointLaplace (ordinarySine sine)) :
    actualRationalHoleLimit ∧ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) ∧
      ∀ s : ℝ, 0 ≤ s → Tendsto (fun T => (dyadicLaw T : Measure ℝ).real (Ioi s))
        atTop (𝓝 (palmTwoGapVoid 0 s)) := by
  obtain ⟨law,hc⟩ := ordinarySine_spec sine
  have h := joint_to_sine rh law (sine_finite law hc) hl
  exact ⟨h, sine_to_palm h, fun _ hs => palm_survival_of_sine h hs⟩

end RiemannResearch.Analysis.PoissonWindow
