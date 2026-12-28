import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.SineFredholmSurvival
import RiemannResearch.Analysis.SinePalmJointGapFredholm
import RiemannResearch.Analysis.GUEHermitePalmPositivity
import RiemannResearch.Analysis.SuperexponentialDecay
import RiemannResearch.Analysis.AllConductorPrimorial
import RiemannResearch.Analysis.PrimorialProjectionRate
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.TwinDivisorLiminf
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# Growing sine Palm windows and the primorial projection

Source: user's Fredholm question. The even extension uses the right
gap of the reduced Palm process. No statistical hypothesis on zeta
ordinates is used. The modulus and window may grow at different rates.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.PalmPrimorial
open PrimeCountingWindow PrimorialProjection TwinCRT TwinDivisorProgressions

/-- Even extension of the one-sided reduced Palm Fredholm survival. -/
def palm (t : ℝ) := palmTwoGapVoid 0 |t|

theorem palm_zero : palm 0 = 1 := by
  rw [palm,abs_zero,SinePalmJointGap.palmTwoGapVoid_zero_zero]

theorem palm_continuous : Continuous palm := by
  refine (continuous_palm_survival.comp (continuous_abs :
    Continuous (fun t : ℝ => |t|))).congr ?_
  intro t
  simp only [Function.comp_apply, max_eq_left (abs_nonneg t), palm]

theorem palm_bounds (t : ℝ) : 0 ≤ palm t ∧ palm t ≤ 1 ∧ palm t ≤ Real.exp (1 - |t|) := by
  have h : palm t ≤ 1 :=
    (palm_survival_antitone (le_refl (0:ℝ)) (abs_nonneg t) (abs_nonneg t)).trans_eq
      SinePalmJointGap.palmTwoGapVoid_zero_zero
  refine ⟨palmTwoGapVoid_nonneg (abs_nonneg t), h, ?_⟩
  rcases le_total 1 |t| with ht|ht
  · exact palm_survival_exp_bound ht
  · exact h.trans (Real.one_le_exp_iff.mpr (sub_nonneg.mpr ht))

theorem palm_L1 : Integrable palm := by
  apply (integrable_exp_neg_abs.const_mul (Real.exp 1)).mono' palm_continuous.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (palm_bounds t).1,← Real.exp_add,← sub_eq_add_neg]
    exact (palm_bounds t).2.2

theorem palm_L2 : Integrable (fun t => palm t ^ 2) := by
  apply palm_L1.mono' (palm_continuous.pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
    exact mul_le_of_le_one_right (palm_bounds t).1 (palm_bounds t).2.1

/-- The profile cut to a closed symmetric window. -/
def cut (B t : ℝ) := if |t| ≤ B then palm t else 0

/-- The absolute error between a truncated profile of amplitude a and
a full profile of amplitude b. -/
def err (B a b t : ℝ) := |a * cut B t - b * palm t|

theorem err_limit {B a b : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (he : Tendsto (fun X => a X - b X) atTop (𝓝 0))
    {K : ℝ} (hk : 0 ≤ K) (hb : ∀ᶠ X in atTop, |b X| ≤ K) (k : ℕ) :
    Tendsto (fun X => ∫ t : ℝ, err (B X) (a X) (b X) t ^ (k+1))
      atTop (𝓝 0) := by
  let M := K + 1
  have hm : 0 ≤ M := by unfold M; positivity
  have hc (B : ℝ) : Measurable (cut B) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      palm_continuous.measurable measurable_const
  have hmeas (X : ℕ) : Measurable (err (B X) (a X) (b X)) :=
    ((measurable_const.mul (hc (B X))).sub
      (measurable_const.mul palm_continuous.measurable)).abs
  suffices Tendsto (fun X => ∫ t : ℝ, err (B X) (a X) (b X) t ^ (k+1))
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) by simpa using this
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun t => M ^ (k+1) * palm t)
    (Eventually.of_forall fun X => ((hmeas X).pow_const _).aestronglyMeasurable)
    ?_ (palm_L1.const_mul _) ?_
  · filter_upwards [hb,(Metric.tendsto_nhds.mp he) 1 zero_lt_one] with X hx hx'
    rw [Real.dist_eq,sub_zero] at hx'
    refine Eventually.of_forall fun t => ?_
    have ht := (palm_bounds t).1
    have hu : err (B X) (a X) (b X) t ≤ M * palm t := by
      unfold err cut
      split
      · rw [← sub_mul,abs_mul,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_right (by unfold M; linarith) ht
      · rw [mul_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_right (by unfold M; linarith) ht
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    refine (pow_le_pow_left₀ (abs_nonneg _) hu (k+1)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one ht (palm_bounds t).2.1 (Nat.succ_ne_zero k)) (by positivity)
  · refine Eventually.of_forall fun t => ?_
    have h := ((he.mul_const (palm t)).abs.pow (k+1))
    rw [zero_mul,abs_zero,zero_pow (Nat.succ_ne_zero k)] at h
    refine h.congr' ?_
    filter_upwards [hB.eventually (eventually_ge_atTop |t|)] with X hX
    simp only [err,cut,if_pos hX,sub_mul]

theorem window_limit {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) (k : ℕ) :
    Tendsto (fun X => ∫ t : ℝ, |cut (B X) t - palm t| ^ (k+1))
      atTop (𝓝 0) := by
  simpa only [err,one_mul] using err_limit (a := fun _ => 1) (b := fun _ => 1)
    hB (by simp) zero_le_one (Eventually.of_forall fun _ => by simp) k

def recovered (s : Finset OddPrime) (X : ℕ) :=
  residual X (wheel s) (guinandRow X) (fun n => guinandRow X (n+2)) + S

/-- The prime number theorem for both progressions is used through
band_uniform_of_GRH. The reference amplitude is the exact signed wheel. -/
theorem primorial_limit (rh : RiemannHypothesis) (g : AllConductorPrimorial.allConductorGRH)
    {s : ℕ → Finset OddPrime} (hs : Tendsto s atTop atTop)
    (hq : ∀ᶠ X : ℕ in atTop, wheel (s X) ^ 4 ≤ X)
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) (k : ℕ) :
    Tendsto (fun X => ∫ t : ℝ, err (B X) (recovered (s X) X)
      (signedWheel X (s X) (guinandRow X)) t ^ (k+1)) atTop (𝓝 0) := by
  have hw : ∀ᶠ X in atTop, signedWheel X (s X) (guinandRow X) = W X := by
    filter_upwards [band_signed_eventually,hq] with X hx hxq
    rw [guinand_eq_band rh, hx _ hxq]
  obtain ⟨K,hk,h⟩ := density_bound
  apply err_limit hB _ (show 0 ≤ K+1 by positivity) _ k
  · refine ((band_uniform_of_GRH (AllConductorPrimorial.grh_iff.mp g)).limit hs hq).congr' ?_
    filter_upwards [hw] with X hx
    rw [hx,recovered,guinand_eq_band rh]
  · filter_upwards [hw,h,(Metric.tendsto_nhds.mp weights_vanish) 1 zero_lt_one]
      with X hx hd hX
    rw [Real.dist_eq,sub_zero] at hX
    change |W X - pairDensity X| < 1 at hX
    rw [hx]
    exact abs_le.mpr (by constructor <;> linarith [abs_lt.mp hX, density_nonneg X])

run_cmd do
  for decl in [``palm_zero,
      ``palm_continuous,
      ``palm_bounds,
      ``palm_L1,
      ``palm_L2,
      ``err_limit,
      ``window_limit,
      ``primorial_limit] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.PalmPrimorial
end
