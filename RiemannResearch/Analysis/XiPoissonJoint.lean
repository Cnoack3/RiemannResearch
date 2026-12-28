import RiemannResearch.Analysis.PoissonWindowLaplace
import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Analysis.XiOverlapKernel
import RiemannResearch.Analysis.XiOverlapProfiles
import RiemannResearch.Analysis.XiPoissonInversion
import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.Analysis.ActualRationalJointVoid
import RiemannResearch.Analysis.ActualUnfoldedOccurrenceMeasure
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Probability.JointVoidGrid
import RiemannResearch.Probability.JointVoidLaplace
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Poisson observations of the completed zeta function

Source: user-provided argument, *Prime powers, zeta ordinates and the twin-prime
surplus*, pp. 8, 12–13, for the observation and Laplace criterion. This file
keeps both signs of the ordinates and all multiplicities. The interval events
are identified with the existing occurrence law, with no truncation at 2T.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.PoissonWindow
open XiOverlap MontgomeryPositiveGap AriasRodgersHeight
open RiemannResearch.Probability.JointVoidGrid

def actual (T : ℝ) : Cloud ℝ NontrivialZero where
  x u ρ := unfoldingScale T * (ρ.val.im - u)
  mass ρ := zeroMult ρ.val
  one_le := CompanionPoisson.mult_ge_one
  measurable _ := measurable_const.mul (measurable_const.sub measurable_id)

/-- The observable is purely analytic. Each atom uses π times the normalized
field because the same convention is used in Probe.test. -/
def observe (T u : ℝ) : Probe → ℝ
  | .atom x a w _ _ =>
    w * Real.pi *
      (A (a / unfoldingScale T) (u + x / unfoldingScale T) / (Real.pi * unfoldingScale T))
  | .add p q => observe T u p + observe T u q

theorem observation (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T) (u : ℝ) (p : Probe) :
    HasSum (fun i => (actual T).mass i * p.test ((actual T).x u i)) (observe T u p) := by
  induction p with
  | atom x a w ha hw =>
    refine ((xi_scaled rh (DyadicAnchoredSinePairs.scale_pos ht) ha u x).mul_left
      (w * Real.pi)).congr_fun ?_
    intro i
    simp only [actual, Probe.test]
    field_simp
  | add p q hp hq =>
    refine (hp.add hq).congr_fun ?_
    intro i
    rw [Probe.test, mul_add]

theorem actual_finite (rh : RiemannHypothesis) :
    ∀ᶠ T in atTop, IsProbabilityMeasure (heightMeasure T) ∧
      (actual T).finite (heightMeasure T) := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  exact ⟨heightMeasure_probability (zero_lt_one.trans ht),
    fun p => ae_of_all _ fun u => (observation rh ht u p).summable⟩

def joint (T : ℝ) (p : Probe) := ∫ u, Real.exp (-observe T u p) ∂heightMeasure T

theorem joint_eq (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T) (p : Probe) :
    joint T p = (actual T).laplace (heightMeasure T) p := by
  unfold joint Cloud.laplace
  apply integral_congr_ae
  filter_upwards with u
  rw [Cloud.value, (observation rh ht u p).tsum_eq]

private theorem no_zero (a b : ℝ) :
    Ncount a b = 0 ↔ ∀ ρ : NontrivialZero, ρ.val.im ∉ Ioc a b := by
  classical
  rw [Ncount, finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h ρ hρ
    have hmem : ρ.val ∈ (zerosIn_finite a b).toFinset :=
      by simpa using (show ρ.val ∈ zerosIn a b from ⟨ρ.property,hρ⟩)
    exact (Nat.ne_of_gt (zetaSeam.one_le_mult ρ.val ρ.property)) (h ρ.val hmem)
  · intro h z hz
    obtain ⟨hz,hl,hr⟩ : z ∈ zerosIn a b := by simpa using hz
    exact (h ⟨z,hz⟩ ⟨hl,hr⟩).elim

theorem no_point {T : ℝ} (ht : 1 < T) (a b u : ℝ) :
    u ∈ (actual T).hole (Ioc a b) ↔ translatedCount T a b u = 0 := by
  rw [translatedCount, no_zero]
  apply forall_congr'
  intro ρ
  have hs := DyadicAnchoredSinePairs.scale_pos ht
  change unfoldingScale T * (ρ.val.im-u) ∉ Ioc a b ↔ _
  rw [mem_Ioc, mem_Ioc, mul_comm, ← div_lt_iff₀ hs, ← le_div_iff₀ hs]
  exact not_congr (and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith))

/-- Exact identification of the joint avoidance event with the signed
occurrence law for every sufficiently high dyadic block. -/
theorem hole_eq_unfolded {k : ℕ} (a b : Fin k → ℝ) (hab : ∀ i, a i ≤ b i) :
    ∀ᶠ T in atTop, (heightMeasure T).real ((actual T).hole (⋃ i, Ioc (a i) (b i))) =
      (unfoldedLaw T).real {m | m (⋃ i, Ioc (a i) (b i)) = 0} := by
  classical
  have hm : ∀ᶠ T : ℝ in atTop, ∀ i, |a i| ≤ T :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ), hm,
    DyadicAnchoredSinePairs.scale_grow.eventually_ge_atTop 1] with T ht ha hL
  have hn (i) (_ : i ∈ (Finset.univ : Finset (Fin k))) : 0 ≤ T + a i / unfoldingScale T := by
    have hp : 0 < unfoldingScale T := zero_lt_one.trans_le hL
    have hb : |a i / unfoldingScale T| ≤ |a i| := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      exact le_mul_of_one_le_right (abs_nonneg _) hL
    linarith [ha i, neg_abs_le (a i / unfoldingScale T)]
  have he := unfoldedLaw_joint_hole Finset.univ a b (fun i _ => hab i) ht hn
  simp only [Finset.mem_univ, iUnion_true] at he
  rw [he, ← translated_grid_void (zero_lt_one.trans ht), voidProbability,
    ← integral_indicator_one
      ((actual T).measurable_hole (MeasurableSet.iUnion fun _ => measurableSet_Ioc))]
  apply integral_congr_ae
  filter_upwards with u
  have hv : u ∈ (actual T).hole (⋃ i, Ioc (a i) (b i)) ↔
      ∀ i ∈ (Finset.univ : Finset (Fin k)), translatedCount T (a i) (b i) u = 0 := by
    simp only [Finset.mem_univ,true_implies,← no_point ht,Cloud.hole,mem_ofPred_eq,
      mem_iUnion,not_exists]
    exact forall_comm
  rw [jointEmpty_eq_indicator]
  by_cases h : u ∈ (actual T).hole (⋃ i, Ioc (a i) (b i))
  · rw [indicator_of_mem h,if_pos (hv.mp h)]; rfl
  · rw [indicator_of_notMem h,if_neg (mt hv.mpr h)]

end RiemannResearch.Analysis.PoissonWindow
