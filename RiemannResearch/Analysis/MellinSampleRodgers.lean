import RiemannResearch.Analysis.MellinSampleHeightShift
import RiemannResearch.Analysis.MellinSampleHeightLabels
import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleField
import RiemannResearch.Analysis.MellinSamplePoles
import RiemannResearch.Analysis.PoissonWindowMesh
import RiemannResearch.Analysis.XiPoissonJoint
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A single unshifted crowd estimate for all finite center sets

Source: *Mellin sampling at zeta ordinates*, page 2, (1). The input
is the unshifted Cauchy tail with analytic multiplicities. The loss in
the exponent and the cost for small thresholds are explicit.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow XiOverlap MellinSampleOscillation

/-- Both signs of the ordinates occur, with every analytic copy. -/
def rodgersLoad (T t : ℝ) :=
  ∑' ρ : NontrivialZero, (zeroMult ρ.val : ℝ) * (1 / (1 + ((actual T).x t ρ)^2))

theorem rodgersLoad_eq (T t : ℝ) :
    rodgersLoad T t = (actual T).value (anchor 1 zero_le_one) t := by
  simp only [rodgersLoad, Cloud.value, anchor, Probe.test, K, one_pow,
    zero_sub, neg_sq, one_mul]
  rfl

theorem rodgersLoad_measurable (T : ℝ) : Measurable (rodgersLoad T) := by
  rw [show rodgersLoad T = (actual T).value (anchor 1 zero_le_one) from
    funext (rodgersLoad_eq T)]
  exact (actual T).measurable_value _

/-- The one analytic tail hypothesis. Its constants do not depend on S. -/
def RodgersTail : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ K : ℝ, 2 ≤ K →
    limsup (fun T => (heightMeasure T).real {t | K < rodgersLoad T t}) atTop ≤
      C * Real.exp (-a * (K * Real.log K))

def crowdFactor (s : Finset Center) := 1 + ∑ q ∈ s, (2 + 2 * |loc q| ^ 2)

theorem crowdFactor_ge_one (s : Finset Center) : 1 ≤ crowdFactor s := by
  unfold crowdFactor
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private theorem single_bound (q : Center) (x : ℝ) :
    (basis q).test x ≤ (2 + 2 * |loc q| ^ 2) * (anchor 1 zero_le_one).test x := by
  have he (y : ℝ) : atom x y = 1 / Real.pi * K 1 (y-x) := by
    rw [atom, K, one_pow, div_mul_div_comm, one_mul]
  have h := atom_le (le_refl |loc q|) x
  rw [he, he] at h
  simp only [basis, anchor, Probe.test, one_mul]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_of_le_one_left (K_pos one_pos _).le
    ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))

theorem heightSum_le_load (rh : RiemannHypothesis) (s : Finset Center)
    {T : ℝ} (ht : 1 < T) (t : ℝ) :
    heightSum s T t ≤ crowdFactor s * rodgersLoad T t := by
  rw [rodgersLoad_eq, crowdFactor, add_mul, one_mul, Finset.sum_mul]
  apply le_trans _ (le_add_of_nonneg_left ((actual T).value_nonneg _ _))
  unfold heightSum
  apply Finset.sum_le_sum
  intro q _
  rw [Cloud.value, Cloud.value, ← tsum_mul_left]
  apply (observation rh ht t (basis q)).summable.tsum_le_tsum _
    ((observation rh ht t (anchor 1 zero_le_one)).summable.mul_left _)
  intro ρ
  rw [mul_left_comm (2 + 2 * |loc q| ^ 2)]
  exact mul_le_mul_of_nonneg_left (single_bound q _) (zero_le_one.trans ((actual T).one_le ρ))

private theorem threshold {A K a : ℝ} (hA : 1 ≤ A) (ha : 0 < a) (hK : (2*A)^2 ≤ K) :
    2 ≤ K/A ∧
      -a * (K/A * Real.log (K/A)) ≤ -(a/(2*A)) * (K * Real.log K) := by
  have hA' : 0 < A := by linarith
  have hp : 0 < K := lt_of_lt_of_le (by positivity) hK
  refine ⟨(le_div_iff₀ hA').mpr (by nlinarith), ?_⟩
  have hl := Real.log_le_log (by positivity : 0 < A^2) (show A^2 ≤ K by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hh : Real.log K / 2 ≤ Real.log (K/A) := by
    rw [Real.log_div hp.ne' hA'.ne']
    linarith
  refine (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ K/A)) (neg_nonpos.mpr ha.le)).trans_eq ?_
  field_simp
  <;> ring

private theorem height_event_le_one {T : ℝ} (ht : 0 < T) (S : Set ℝ) :
    (heightMeasure T).real S ≤ 1 := by
  letI := heightMeasure_probability ht
  simpa [measureReal_def] using (measureReal_mono (μ := heightMeasure T) (subset_univ S))

/-- The factor (2A)² separates the range where the logarithm of K/A
is at least half the logarithm of K. Below it, use total mass one. -/
theorem heightCrowd_of_rodgers (rh : RiemannHypothesis) (h : RodgersTail) (s : Finset Center) :
    HeightCrowd s := by
  obtain ⟨C,a,hC,ha,h⟩ := h
  let A := crowdFactor s
  let B := (2*A)^2
  let b := a/(2*A)
  have hA : 1 ≤ A := crowdFactor_ge_one s
  have hA' : 0 < A := by linarith
  have hb : 0 < b := by unfold b; positivity
  refine ⟨2*C + Real.exp (b*(B*Real.log B)), b, by positivity, hb, ?_⟩
  intro K hK
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun T => measureReal_nonneg))
  rcases le_total K B with hk | hk
  · have hp : 0 < K := by linarith
    have hu : K * Real.log K ≤ B * Real.log B :=
      mul_le_mul hk (Real.log_le_log hp hk) (Real.log_nonneg (by linarith)) (by linarith)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    refine (height_event_le_one ht _).trans ?_
    rw [add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left hu hb.le]
  · obtain ⟨h2,hb'⟩ := threshold hA ha hk
    let E (T : ℝ) := {t | K/A < rodgersLoad T t}
    have hd : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·)
        (fun T => (heightMeasure T).real (E T)) := by
      apply isBoundedUnder_of_eventually_le (a := (1:ℝ))
      filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
      exact height_event_le_one ht _
    have he : ∀ᶠ T : ℝ in atTop, (heightMeasure T).real (E T) <
        2 * (C * Real.exp (-a * (K/A * Real.log (K/A)))) :=
      eventually_lt_of_limsup_lt ((h (K/A) h2).trans_lt
        (by linarith [show 0 < C * Real.exp (-a * (K/A * Real.log (K/A))) by positivity])) hd
    filter_upwards [he, eventually_gt_atTop (1:ℝ)] with T ht ht'
    have hsub : (heightField s).crowd T K ⊆ E T := by
      intro t hmem
      change K < heightSum s T (t + MellinSampleTranslation.spacing T * 0) at hmem
      rw [mul_zero, add_zero] at hmem
      apply (div_lt_iff₀ hA').mpr
      rw [mul_comm]
      exact hmem.trans_le (heightSum_le_load rh s ht' t)
    letI := heightMeasure_probability (show 0 < T by linarith)
    apply ((measureReal_mono hsub).trans ht.le).trans
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right (Real.exp_pos _).le)
      (Real.exp_le_exp.mpr hb') (Real.exp_pos _).le (by positivity)

theorem height_estimates_of_rodgers (rh : RiemannHypothesis) (hr : RodgersTail)
    {s : Finset Center} {B : ℝ} (hB : 0 ≤ B) (hp : PoleWitness B) (hh : HeightHole s) :
    fieldEstimates heights s :=
  height_estimates rh hB hp (heightCrowd_of_rodgers rh hr s) hh

end RiemannResearch.Analysis.UnitProbe.MellinSampling
