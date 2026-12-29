import RiemannResearch.Analysis.UnitProbeContour
import RiemannResearch.Analysis.UnitProbeMellinEnergy
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.DistinctProbeProducts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Uniform cancellation for Mellin characters of physical height

The same one-sided estimate holds for a comparison family of unit norm.
These tests and the nonlinear ones in UnitProbeMellinTail use different
arguments of the Mellin character.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open AriasRodgersHeight

/-- A height Mellin mode at frequency γ. -/
def wave (γ : ℝ) (z : ℂ) := Complex.exp (-Complex.I * (γ:ℂ) * Complex.log z)

lemma wave_bound {γ : ℝ} (hg : 0 ≤ γ) {z : ℂ} (hz : z.im ≤ 0) (hx : 0 < z.re) :
    ‖wave γ z‖ ≤ 1 := by
  have ha : z.arg ≤ 0 := by
    by_cases h : z.im < 0
    · exact (Complex.arg_neg_iff.mpr h).le
    have he : z = (z.re:ℂ) := Complex.ext rfl (le_antisymm hz (not_lt.mp h))
    rw [he,Complex.arg_ofReal_of_nonneg hx.le]
  rw [wave,Complex.norm_exp,Real.exp_le_one_iff]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  rw [← Complex.log_im] at ha
  have h := mul_nonpos_of_nonneg_of_nonpos hg ha
  linarith

private def mode (G : ℂ → ℂ) (γ : ℝ) (z : ℂ) : ℂ :=
  G z * wave γ z / 2

private lemma mode_norm (G : ℂ → ℂ) {γ : ℝ} (hg : 0 ≤ γ)
    {z : ℂ} (hz : z.im ≤ 0) (hx : 0 < z.re) :
    ‖mode G γ z‖ ≤ ‖G z‖ / 2 := by
  rw [mode,norm_div,norm_mul,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (wave_bound hg hz hx)) (by norm_num)

private theorem mode_estimate {T ε : ℝ} (hp : 0 < T) (he : 0 < ε) (hT : 8 / ε < T)
    (G : ℂ → ℂ) (hd : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ G z)
    (hb : ∀ z : ℂ, z.im ≤ 0 → ‖G z‖ ≤ 2)
    (hu : ∀ u ∈ Icc T (2*T), ‖G ((u:ℂ) - Complex.I)‖ ≤ ε/2)
    (γ : ℝ) (hg : 0 ≤ γ) :
    ‖∫ u : ℝ, G u * wave γ u ∂heightMeasure T‖ < ε := by
  let F := mode G γ
  let B := ∫ u : ℝ in T..2*T, F ((u:ℂ) - Complex.I)
  let A₀ := ∫ u : ℝ in T..2*T, F u
  have hab : ‖A₀ - B‖ ≤ 2 := by
    apply shift_bound T hp
    · intro z hx _ hz
      have hl : DifferentiableAt ℂ Complex.log z :=
        Complex.differentiableAt_log (Or.inl (hp.trans_le hx))
      exact ((hd z hz).mul ((hl.const_mul (-Complex.I * (γ:ℂ))).cexp)).div_const 2
    · intro z hx _ hz
      apply (mode_norm G hg hz (hp.trans_le hx)).trans
      linarith [hb z hz]
  have hb : ‖B‖ ≤ ε/4 * T := by
    have hh : ∀ u ∈ uIoc T (2*T), ‖F ((u:ℂ) - Complex.I)‖ ≤ ε/4 := by
      rw [uIoc_of_le (show T ≤ 2*T by linarith)]
      intro u h
      apply (mode_norm G hg (by simp) (by simpa using hp.trans h.1)).trans
      linarith [hu u (Ioc_subset_Icc_self h)]
    simpa only [B,show 2*T-T=T by ring,abs_of_pos hp] using
      intervalIntegral.norm_integral_le_of_norm_le_const hh
  have hA : ‖A₀‖ ≤ 2 + ε/4 * T := by
    have h := norm_add_le (A₀ - B) B
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add hab hb)
  have heq : (∫ u : ℝ in T..2*T, G u * wave γ u) =
      A₀ * 2 := by
    unfold A₀ F mode
    rw [intervalIntegral.integral_div,div_mul_cancel₀]
    norm_num
  rw [height_interval hp,heq,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,
    Complex.norm_ofNat,div_lt_iff₀ hp]
  nlinarith [(div_lt_iff₀ he).mp hT]

/-- Uniformity includes every positive ordinate, even a moving one. -/
theorem mode_limit (rh : RiemannHypothesis) (s : Finset Center) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ γ : ℝ, 0 ≤ γ →
      ‖∫ u : ℝ, (amplitude s T u - (baseline s:ℂ)) * wave γ u ∂heightMeasure T‖ < ε := by
  filter_upwards [edge_uniform s (ε/2) (by positivity),eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (8/ε)] with T hu ht hT
  refine mode_estimate (zero_lt_one.trans ht) he hT
    (fun z => amplitude s T z - (baseline s:ℂ))
    (fun z hz => (amplitude_diff rh s ht hz).sub_const _) ?_ hu
  intro z hz
  have hbase : ‖(baseline s:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,baseline,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num)
  exact (norm_sub_le _ _).trans (by linarith [amplitude_bound rh s ht hz])

/-- A comparison family for testing the strength of the preceding estimate.
It has no arithmetic hypotheses and makes no assertion about actual zeros. -/
def escaping (T : ℝ) (z : ℂ) := Complex.exp (-Complex.I * (T:ℂ) * z)

lemma escaping_norm (T : ℝ) (z : ℂ) : ‖escaping T z‖ = Real.exp (T*z.im) := by
  rw [escaping,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem uniform_samples_without_energy :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ γ : ℝ, 0 ≤ γ →
      ‖∫ u : ℝ, escaping T u * wave γ u ∂heightMeasure T‖ < ε) ∧
    ∀ T : ℝ, 0 < T → (∫ u : ℝ, ‖escaping T u‖^2 ∂heightMeasure T) = 1 := by
  constructor
  · intro ε he
    have hh := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (8/ε),
      hh.eventually (gt_mem_nhds (half_pos he))] with T ht hT hu
    apply mode_estimate ht he hT (escaping T)
    · intro z _
      unfold escaping
      fun_prop
    · intro z hz
      rw [escaping_norm]
      exact (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos ht.le hz)).trans (by norm_num)
    · intro u _
      change Real.exp (-T) < ε/2 at hu
      simpa [escaping_norm] using hu.le
  · intro T ht
    have := heightMeasure_probability ht
    simp [escaping_norm]

end RiemannResearch.Analysis.UnitProbe
