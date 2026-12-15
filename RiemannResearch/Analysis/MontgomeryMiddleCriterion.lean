import RiemannResearch.Analysis.MontgomeryMiddleAverage
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryIntegratedGapDensity
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomerySignedDyadicBounds
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import Mathlib.Tactic

/-!
# A middle-interval criterion and its endpoint

Only an upper bound for the integrated pair *surplus* at one dyadic
multiple is needed for each initial width and tolerance. The fixed
moment theorem of Fujii supplies it externally, as formalized in the
separate transfer file. This file isolates the exact quantifiers.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open MontgomeryPrimeTrace

def MiddleAnchor : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ᶠ T : ℝ in atTop,
    -ε ≤ integratedGapDeficit T ((2:ℝ)^n * q)

theorem AveragedMiddleLower.iterate (h : AveragedMiddleLower) (n : ℕ) (q : ℚ)
    (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, integratedGapDeficit T ((2:ℝ)^n*q) ≤
      integratedGapDeficit T q + ε := by
  induction n generalizing ε with
  | zero =>
    simp only [pow_zero,one_mul]
    exact Eventually.of_forall fun _ => le_add_of_nonneg_right he.le
  | succ n ih =>
    have hu := h (2^n*q) (by positivity) (ε/2) (half_pos he)
    push_cast at hu
    filter_upwards [hu,ih (ε/2) (half_pos he)] with T hh hb
    rw [pow_succ',mul_assoc]
    linarith only [hh,hb]

theorem AveragedMiddleLower.deficit_upper (h : AveragedMiddleLower)
    (q : ℚ) (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, integratedGapDeficit T q ≤ ε := by
  have hz : Tendsto (fun n : ℕ => (q:ℝ)/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hs : Tendsto (fun n : ℕ => Real.pi^2/18*((q:ℝ)/(2:ℝ)^n)^3) atTop (𝓝 0) := by
    simpa using (hz.pow 3).const_mul (Real.pi^2/18)
  obtain ⟨n,hn⟩ := (hs.eventually_le_const (half_pos he)).exists
  have hi := h.iterate n (q/2^n) (by positivity) _ (half_pos he)
  push_cast at hi
  rw [show (2:ℝ)^n*((q:ℝ)/(2:ℝ)^n) = q by field_simp] at hi
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  filter_upwards [hi,eventually_gt_atTop (1:ℝ)] with T ht hT
  linarith only [ht,hn,integratedGapDeficit_cubic hT
    (show 0 < (q:ℝ)/(2:ℝ)^n by positivity)]

theorem positiveGapPCC_of_averagedMiddle (h : AveragedMiddleLower) (hu : MiddleAnchor) :
    PositiveGapPCC := by
  apply positiveGapPCC_iff_rationalIntegratedGapDeficit.mpr
  intro q hq
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := hu q hq (ε/3) (by positivity)
  filter_upwards [hn,h.iterate n q hq (ε/3) (by positivity),
    h.deficit_upper q hq (half_pos he)] with T hb hi ht
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [hb,hi,ht,he]

theorem PositiveGapPCC.middleAnchor (h : PositiveGapPCC) : MiddleAnchor := by
  intro q hq ε he
  refine ⟨0,?_⟩
  simp only [pow_zero,one_mul]
  exact (positiveGapPCC_iff_rationalIntegratedGapDeficit.mp h q hq).eventually_const_le
    (neg_neg_of_pos he)

theorem positiveGapPCC_iff_averagedMiddle_anchor :
    PositiveGapPCC ↔ AveragedMiddleLower ∧ MiddleAnchor :=
  ⟨fun h => ⟨h.middleLower.averaged,h.middleAnchor⟩,fun h =>
    positiveGapPCC_of_averagedMiddle h.1 h.2⟩

theorem positiveGapPCC_iff_middleLower_anchor :
    PositiveGapPCC ↔ MiddleLower ∧ MiddleAnchor :=
  ⟨fun h => ⟨h.middleLower,h.middleAnchor⟩,fun h =>
    positiveGapPCC_of_averagedMiddle h.1.averaged h.2⟩

end RiemannResearch.Analysis.MontgomeryPositiveGap
