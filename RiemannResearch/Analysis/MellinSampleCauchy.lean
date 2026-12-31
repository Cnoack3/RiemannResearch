import RiemannResearch.Analysis.XiOverlapProfiles
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.StirlingVert
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical Cauchy profile of the actual completed log derivative

For the endpoint transfer on page 7 of *Mellin sampling at zeta ordinates*.
The archimedean contribution follows by the proved vertical Stirling estimate.
The absolute Dirichlet series at 3/2 controls the full strip uniformly.
-/

noncomputable section
open Filter Zeta23 Zeta23.XiPrime
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleCauchy
open XiOverlap

def coeff (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ)
def primeBudget : ℝ := ∑' n : ℕ, ‖LSeries.term coeff (3 / 2) n‖

theorem logDeriv_bound {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    |(logDeriv riemannZeta s).re| ≤ primeBudget := by
  have hs' : 1 < s.re := by linarith
  have hb : 1 < (3 / 2 : ℂ).re := by norm_num
  have hle : (3 / 2 : ℂ).re ≤ s.re := by simpa using hs
  have h₀ : Summable (LSeries.term coeff (3 / 2)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hb
  have h₁ : Summable (LSeries.term coeff s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs'
  have he : LSeries coeff s = -logDeriv riemannZeta s := by
    rw [logDeriv_apply, ← neg_div]
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs'
  apply (Complex.abs_re_le_norm _).trans
  rw [← norm_neg, ← he]
  exact (norm_tsum_le_tsum_norm h₁.norm).trans
    (h₁.norm.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re coeff hle) h₀.norm)

private theorem inv_bound {s : ℂ} (h : 1 ≤ |s.im|) : |((1 : ℂ) / s).re| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [one_div, norm_inv]
  exact inv_le_one_of_one_le₀ (h.trans (Complex.abs_im_le_norm _))

theorem digamma_bound {a t : ℝ} (ha : 1 ≤ a) (hb : a ≤ 3 / 2) (ht : 1 ≤ t) :
    |(Complex.digamma (point a t / 2)).re - (Real.log t - Real.log 2)| ≤ 20 := by
  have h := StirlingVert.re_digamma_stirling' (a := (1 / 2 + a) / 2)
    (by linarith) (by linarith)
    (t := t / 2) (by rw [abs_of_pos (by linarith : 0 < t / 2)]; linarith)
  rw [abs_of_pos (by linarith : 0 < t / 2),
    Real.log_div (by linarith : t ≠ 0) two_ne_zero] at h
  have he : point a t / 2 =
      (((1 / 2 + a) / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) := by
    unfold point
    push_cast
    ring
  rw [he]
  apply h.trans
  rw [div_le_iff₀ (by nlinarith : 0 < (t / 2) ^ 2)]
  nlinarith

theorem vertical_estimate {a t : ℝ} (ha : 1 ≤ a) (hb : a ≤ 3 / 2) (ht : 1 ≤ t) :
    |(logDeriv xi (point a t)).re - Real.log t / 2| ≤
      12 + primeBudget + |Real.log Real.pi| + |Real.log 2| := by
  have hs : 3 / 2 ≤ (point a t).re := by simp [point]; linarith
  have hp : 0 < (point a t).re := by linarith
  have hne : point a t ≠ 1 := by intro e; rw [e] at hs; norm_num at hs
  have hz := riemannZeta_ne_zero_of_one_le_re (show 1 ≤ (point a t).re by linarith)
  have h₁ := inv_bound (s := point a t) (by simpa [point] using ht.trans (le_abs_self t))
  have h₂ := inv_bound (s := point a t - 1) (by simpa [point] using ht.trans (le_abs_self t))
  have h₃ := logDeriv_bound hs
  have h₄ := digamma_bound ha hb ht
  rw [logDeriv_xi_eq hp hne hz, Lfn_eq_digamma hp]
  simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.neg_re, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    zero_div, zero_mul, sub_zero]
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith [le_abs_self (Real.log Real.pi), neg_le_abs (Real.log Real.pi),
    le_abs_self (Real.log 2), neg_le_abs (Real.log 2)]

theorem cauchy_limit {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 3 / 2) :
    Tendsto (fun t => (logDeriv xi (point a t)).re / (Real.log t / (2 * Real.pi)))
      atTop (𝓝 Real.pi) := by
  let B := 12 + primeBudget + |Real.log Real.pi| + |Real.log 2|
  have hz : Tendsto (fun t => (2 * Real.pi * B) / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (1 : ℝ), hz.eventually (gt_mem_nhds hε)] with t ht hu
  have hl := Real.log_pos ht
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hu
  rw [show (logDeriv xi (point a t)).re / (Real.log t / (2 * Real.pi)) - Real.pi =
    2 * Real.pi * ((logDeriv xi (point a t)).re - Real.log t / 2) / Real.log t by
      field_simp, abs_div, abs_mul, abs_of_pos hl,
    abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (vertical_estimate ha hb ht.le) (by positivity)) hl.le

end RiemannResearch.Analysis.MellinSampleCauchy
