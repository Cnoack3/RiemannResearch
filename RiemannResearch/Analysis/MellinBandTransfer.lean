import RiemannResearch.Analysis.MellinBandAverage
import RiemannResearch.Analysis.MellinSampleCauchyLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.MellinBandDefs
import RiemannResearch.Analysis.MellinBandIntegrals
import RiemannResearch.Analysis.MellinBandPrimes
import RiemannResearch.Analysis.MellinSampleCauchy
import RiemannResearch.Analysis.XiOverlapProfiles
import RiemannResearch.Analysis.XiOverlapKernel

/-! # Removing the physical Cauchy factor from the averaged formula -/

noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight

open XiOverlap MellinSampleCauchy

def budget := 12 + |primeBudget| + |Real.log Real.pi| + |Real.log 2|

theorem budget_ge : 1 ≤ budget := by
  unfold budget
  linarith [abs_nonneg primeBudget, abs_nonneg (Real.log Real.pi), abs_nonneg (Real.log 2)]

theorem unit_load (rh : RiemannHypothesis) (t : ℝ) :
    HasSum (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) * (1/(1+(ρ.val.im-t)^2))) (logDeriv XiPrime.xi (point 1 t)).re := by
  have h := (xi_scaled rh one_pos one_pos t 0).mul_right Real.pi
  simpa only [K, div_one, add_zero, zero_sub, neg_sq, one_mul, one_pow, mul_one,
    div_mul_cancel₀ _ Real.pi_ne_zero] using h

theorem unit_upper (rh : RiemannHypothesis) {t : ℝ} (ht : 1 ≤ t) :
    (∑' ρ : NontrivialZero, (zeroMult ρ.val : ℝ) * (1/(1+(ρ.val.im-t)^2))) ≤
      Real.log t / 2 + budget := by
  rw [(unit_load rh t).tsum_eq]
  unfold budget
  linarith [(abs_le.mp (vertical_estimate le_rfl (by norm_num : (1:ℝ) ≤ 3/2) ht)).2,
    le_abs_self primeBudget]

theorem profile_summable (rh : RiemannHypothesis) {F : ℝ → ℝ} {C L : ℝ}
    (hC : 1 ≤ C) (hf : ∀ z, |F z| ≤ C/(1+z^2)) (hl : 1 ≤ L) (t : ℝ) :
    Summable (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) * F (L * (ρ.val.im - t))) := by
  refine ((unit_load rh t).summable.mul_left C).of_norm_bounded ?_
  intro ρ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm C,
    ← mul_div_assoc, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (hf _).trans
  rw [mul_pow]
  apply div_le_div_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ L^2 by nlinarith)
    (sq_nonneg (ρ.val.im-t))]

private theorem remove_bound {F : ℝ → ℝ} {C L : ℝ}
    (hC : 1 ≤ C) (hf : ∀ z, |F z| ≤ C/(1+z^2)) (hl : 1 ≤ L) (x : ℝ) :
    |2 * F (L*x) - 2 * F (L*x)/(1+x^2)| ≤ (2*C/L^2) * (1/(1+x^2)) := by
  have hp : 0 < L := by linarith
  rw [show 2 * F (L*x) - 2 * F (L*x)/(1+x^2) = 2*F (L*x)*x^2/(1+x^2) by
    field_simp; ring, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : 0 < 1+x^2), abs_of_nonneg (sq_nonneg x),
    ← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf (L*x))
    (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg x)).trans
  rw [mul_pow]
  have hc : 0 < C := by linarith
  field_simp
  <;> nlinarith

theorem remove_cauchy (rh : RiemannHypothesis) {h : ℝ → ℝ} {C L t : ℝ}
    (hC : 1 ≤ C) (hf : ∀ z, |spectrum h z| ≤ C/(1+z^2)) (hl : 1 ≤ L) (ht : 1 ≤ t)
    (hi : weightedTrace h L t = ∑' ρ : NontrivialZero, (zeroMult ρ.val : ℝ) *
      (2 * spectrum h (L * (ρ.val.im - t)) / (1+(ρ.val.im-t)^2))) :
    |2 * statisticAt (spectrum h) L t - weightedTrace h L t| ≤
      2*C*budget + C * (Real.log t/L^2) := by
  let f (ρ : NontrivialZero) := (zeroMult ρ.val : ℝ) * spectrum h (L * (ρ.val.im - t))
  let g (ρ : NontrivialZero) := (zeroMult ρ.val : ℝ) *
    (2 * spectrum h (L * (ρ.val.im - t)) / (1+(ρ.val.im-t)^2))
  let a (ρ : NontrivialZero) := (zeroMult ρ.val : ℝ) * (1/(1+(ρ.val.im-t)^2))
  have hc : 0 < C := by linarith
  have ha : Summable a := (unit_load rh t).summable
  have hn (ρ : NontrivialZero) : ‖2 * f ρ - g ρ‖ ≤ (2*C/L^2) * a ρ := by
    unfold a f g
    rw [Real.norm_eq_abs, mul_left_comm (2:ℝ), ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm (2*C/L^2)]
    exact mul_le_mul_of_nonneg_left (remove_bound hC hf hl _) (by positivity)
  have hd := (ha.mul_left (2*C/L^2)).of_norm_bounded hn
  have hs : Summable (fun ρ => 2 * f ρ) := (profile_summable rh hC hf hl t).mul_left 2
  have hg : Summable g := by simpa only [sub_sub_cancel] using hs.sub hd
  rw [hi]
  change |2 * (∑' ρ, f ρ) - ∑' ρ, g ρ| ≤ _
  rw [← tsum_mul_left, ← hs.tsum_sub hg, ← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hd.norm).trans
  apply (hd.norm.tsum_le_tsum hn (ha.mul_left (2*C/L^2))).trans
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (unit_upper rh ht) (by positivity : 0 ≤ 2*C/L^2)).trans
  have hh : 2*C*budget/L^2 ≤ 2*C*budget :=
    div_le_self (by have := budget_ge; positivity) (by nlinarith)
  rw [show 2*C/L^2 * (Real.log t / 2 + budget) =
    2*C*budget/L^2 + C*(Real.log t/L^2) by ring]
  exact add_le_add hh le_rfl

theorem trace_estimate (rh : RiemannHypothesis) (hs : ShortFormula) {h : ℝ → ℝ}
    (ha : admissibleHat h) {C : ℝ} (hC : 1 ≤ C)
    (hf : ∀ z, |spectrum h z| ≤ C/(1+z^2))
    (hav : ∀ L t : ℝ, IntervalIntegrable (fun b => h b * traceAt (b*L) t) volume 0 1 ∧
      weightedTrace h L t = ∑' ρ : NontrivialZero, (zeroMult ρ.val : ℝ) *
        (2 * spectrum h (L * (ρ.val.im - t)) / (1+(ρ.val.im-t)^2))) :
    TraceEstimate (spectrum h) := by
  obtain ⟨D,hD,hs⟩ := hs
  obtain ⟨hc,_,A,hA,hh⟩ := ha
  let W := (A+1)*4
  let U := 2*C*budget + (A+1)*D + 48*W
  let V := C + (A+1)
  let B := max (max (36*W^2) 1) (max U V)
  have hB : 1 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hU : U ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hV : V ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  intro L hl
  have hp : 0 < L := by linarith
  obtain ⟨N,p,a,hp',hi,hx,hm,he⟩ := finite_primes hl (show 1 ≤ W by unfold W; linarith)
    (frequencyWeight h L) (coefficient_bound hp hc hA hh)
  refine ⟨N,p,a,hp',hi,hx,hm.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro t ht
  have ht' := (Real.one_le_exp_iff.mpr hp.le).trans ht
  have h₁ := remove_cauchy rh hC hf hl ht' (hav L t).2
  have h₂ := averaged_short hD hs hc hA hh hl ht (hav L t).1
  have h₃ : |realSum L (frequencyWeight h L) t - (phaseSum p a t).re| ≤ 48*W := he t
  rw [abs_le] at h₁ h₂ h₃ ⊢
  have hv := mul_le_mul_of_nonneg_right hV (div_nonneg (Real.log_nonneg ht') (sq_nonneg L))
  unfold U at hU
  unfold V at hv
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hv, hU]

end RiemannResearch.Analysis.UnitProbe.MellinSampling
