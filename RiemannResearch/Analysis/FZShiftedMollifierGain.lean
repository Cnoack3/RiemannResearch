import RiemannResearch.Analysis.FZAnnularJensen
import RiemannResearch.Analysis.FZMeshEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.FZShiftedEnergy
import Mathlib.Tactic

/-!
# Exact cancellation of the moving mollifier's divisor

Use the same polynomial as in the shifted square average. A strict
upper bound for that average rules out the zero polynomial. No
lower bound at any of the disk centers is needed.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric MeromorphicOn ConreyBaluyot MontgomeryPoisson

def shiftPolynomial (T : ℝ) :=
  integerMollifier (1 / 2 + (logStrike T:ℝ) / Real.log T) (movingScale T 2) (movingLength T 2)

theorem shiftPolynomial_analytic (T z) : AnalyticAt ℂ (shiftPolynomial T) z :=
  analyticAt_integerMollifier _ _ _ _

theorem gridProduct_at_shift (T t : ℝ) :
    gridProduct T (logStrike T) 2 t =
      (riemannZeta * shiftPolynomial T)
        (((1 / 2 + (logStrike T:ℝ) / Real.log T : ℝ):ℂ) + (t:ℂ) * Complex.I) := rfl

theorem shiftPolynomial_finite_order :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℂ, analyticOrderAt (shiftPolynomial T) u ≠ ⊤ := by
  obtain ⟨C, hC, h⟩ := scaled_grid_energy
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (2 * C)),
    eventually_gt_atTop (0:ℝ)] with T he hl ht
  have hn : ∃ z : ℂ, shiftPolynomial T z ≠ 0 := by
    by_contra! hz
    have hi : gridEnergy T (logStrike T) 2 = T / 2 := by
      unfold gridEnergy
      simp_rw [gridProduct_at_shift, Pi.mul_apply, hz, mul_zero, zero_sub, norm_neg, norm_one,
        one_pow]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hi] at he
    nlinarith [mul_lt_mul_of_pos_right hl ht]
  obtain ⟨z, hz⟩ := hn
  have hf : AnalyticOnNhd ℂ (shiftPolynomial T) univ := fun w _ => shiftPolynomial_analytic T w
  intro u
  exact hf.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ z) (mem_univ u)
    (by rw [(shiftPolynomial_analytic T z).analyticOrderAt_eq_zero.mpr hz]; simp)

theorem divisor_eq_nat {f : ℂ → ℂ} {U : Set ℂ} {u : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hu : u ∈ U) :
    divisor f U u = (analyticOrderNatAt f u : ℤ) := by
  rw [hf.divisor_apply hu, analyticOrderNatAt]
  generalize analyticOrderAt f u = n
  induction n using ENat.recTopCoe <;> simp

theorem circleGain_mul {f g : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z (2 * r)))
    (hg : AnalyticOnNhd ℂ g (closedBall z (2 * r)))
    (hf' : ∀ u ∈ closedBall z (2 * r), analyticOrderAt f u ≠ ⊤)
    (hg' : ∀ u ∈ closedBall z (2 * r), analyticOrderAt g u ≠ ⊤) :
    circleGain (f * g) z r = circleGain f z r + circleGain g z r := by
  classical
  let U := closedBall z (2 * r)
  have hF := (divisor f U).finiteSupport (isCompact_closedBall ..)
  have hG := (divisor g U).finiteSupport (isCompact_closedBall ..)
  have hP := (divisor (f * g) U).finiteSupport (isCompact_closedBall ..)
  let S := insert z (hF.toFinset ∪ hG.toFinset ∪ hP.toFinset)
  have hz : z ∈ S := Finset.mem_insert_self ..
  have hs : Function.support (divisor f U) ⊆ (S : Set ℂ) := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (hF.mem_toFinset.mpr hu)))
  have ht : Function.support (divisor g U) ⊆ (S : Set ℂ) := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (hG.mem_toFinset.mpr hu)))
  have hv : Function.support (divisor (f * g) U) ⊆ (S : Set ℂ) := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (hP.mem_toFinset.mpr hu))
  have hfg : AnalyticOnNhd ℂ (f * g) U := hf.mul hg
  rw [circleGain_eq hr hfg hz hv, circleGain_eq hr hf hz hs,
    circleGain_eq hr hg hz ht, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hdiv : divisor (f * g) U u = divisor f U u + divisor g U u := by
    by_cases hu : u ∈ U
    · rw [divisor_eq_nat hfg hu, divisor_eq_nat hf hu, divisor_eq_nat hg hu,
        analyticOrderNatAt_mul (hf u hu) (hg u hu) (hf' u hu) (hg' u hu), Nat.cast_add]
    rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (divisor f U) hu,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (divisor g U) hu, zero_add]
  rw [hdiv, Int.cast_add, add_mul]

theorem shiftPolynomial_cancellation :
    ∀ᶠ T : ℝ in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 < r → (1:ℂ) ∉ closedBall z (2 * r) →
      circleGain riemannZeta z r = circleGain (riemannZeta * shiftPolynomial T) z r -
        circleGain (shiftPolynomial T) z r := by
  filter_upwards [shiftPolynomial_finite_order] with T hT
  intro z r hr hp
  have hf : AnalyticOnNhd ℂ riemannZeta (closedBall z (2 * r)) := fun w hw =>
    analyticAt_riemannZeta (by rintro rfl; exact hp hw)
  have hg : AnalyticOnNhd ℂ (shiftPolynomial T) (closedBall z (2 * r)) :=
    fun w _ => shiftPolynomial_analytic T w
  have hzeta : ∀ u ∈ closedBall z (2 * r), analyticOrderAt riemannZeta u ≠ ⊤ :=
    fun u hu => analyticOrderAt_riemannZeta_ne_top (by rintro rfl; exact hp hu)
  rw [circleGain_mul hr hf hg hzeta (fun w _ => hT w), add_sub_cancel_right]

theorem diskCount_le_shifted_difference :
    ∀ᶠ T : ℝ in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 < r → (1:ℂ) ∉ closedBall z (2 * r) →
      diskCount T z r ≤ (circleGain (riemannZeta * shiftPolynomial T) z r -
        circleGain (shiftPolynomial T) z r) / Real.log 2 := by
  filter_upwards [shiftPolynomial_cancellation] with T hT
  intro z r hr hp
  rw [← hT z r hr hp]
  exact diskCount_le_circleGain T hr hp

#print axioms shiftPolynomial_cancellation
#print axioms diskCount_le_shifted_difference

end RiemannResearch.Analysis.FZInterval
