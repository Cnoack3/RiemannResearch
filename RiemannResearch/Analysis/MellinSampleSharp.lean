import RiemannResearch.Analysis.LiCriterionImport.Hadamard.OrderOne.ZeroCountingBounds
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting real zeros by angular growth

Integrating the vertical growth bound on a circle retains the factor 2/π.
Jensen's formula at radius e times the enclosing radius then charges at
least one unit per zero. The center need not be real.
-/

noncomputable section
open Filter MeasureTheory Set Metric Real
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleSharp
open Hadamard

theorem integral_abs_sin : (∫ θ in (0:ℝ)..2*π, |sin θ|) = 4 := by
  have h : Continuous (fun θ => |sin θ|) := continuous_sin.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 π)
    (h.intervalIntegrable π (2*π))]
  have h₁ : (∫ θ in (0:ℝ)..π, |sin θ|) = ∫ θ in (0:ℝ)..π, sin θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pi_pos.le]
    exact fun θ hθ => abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have h₂ : (∫ θ in π..2*π, |sin θ|) = ∫ θ in π..2*π, -sin θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [pi_pos] : π ≤ 2 * π)]
    intro θ hθ
    have hh := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ - π by linarith [hθ.1])
      (by linarith [hθ.2])
    rw [sin_sub_pi] at hh
    exact abs_of_nonpos (neg_nonneg.mp hh)
  rw [h₁, h₂, intervalIntegral.integral_neg, integral_sin, integral_sin,
    cos_zero, cos_pi, cos_two_pi]
  norm_num

theorem upper_average {g : ℂ → ℂ} (hd : Differentiable ℂ g)
    {C a A r : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hr : 0 < r)
    (hg : ∀ z, ‖g z‖ ≤ C * exp (a * (|z.im| + A))) :
    circleAverage (fun z => log ‖g z‖) 0 r ≤ log C + a * A + 2 * a * r / π := by
  have hc : 0 < C := by linarith
  have hA' : AnalyticOnNhd ℂ g (sphere 0 |r|) := fun z _ => hd.analyticAt z
  have hi : CircleIntegrable (fun z => log ‖g z‖) 0 r :=
    hA'.meromorphicOn.circleIntegrable_log_norm
  have hi' : Continuous (fun θ => a * r * |sin θ|) := continuous_const.mul continuous_sin.abs
  let B := log C + a * A
  have hθ (θ : ℝ) :
      log ‖g (circleMap 0 r θ)‖ ≤ B + a * r * |sin θ| := by
    let z : ℂ := circleMap 0 r θ
    have him : |z.im| = r * |sin θ| := by
      have he : z.im = r * sin θ := by simp [z, circleMap_zero, Complex.mul_im]
      rw [he, abs_mul, abs_of_pos hr]
    by_cases hz : g z = 0
    · change log ‖g z‖ ≤ _
      rw [hz, norm_zero, log_zero]
      exact add_nonneg (add_nonneg (log_nonneg hC) (by positivity)) (by positivity)
    have hp := log_le_log (norm_pos_iff.mpr hz) (hg z)
    rw [log_mul hc.ne' (exp_pos _).ne', log_exp, him] at hp
    unfold B
    exact hp.trans_eq (by ring)
  rw [circleAverage_def, smul_eq_mul, inv_mul_le_iff₀ (by positivity : 0 < 2*π)]
  refine le_trans (b := ∫ θ in (0:ℝ)..2*π, B + a * r * |sin θ|) ?_ ?_
  · exact intervalIntegral.integral_mono_on (by positivity) hi
      ((continuous_const.add hi').intervalIntegrable _ _) (fun θ _ => hθ θ)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi'.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_abs_sin]
  unfold B
  apply le_of_eq
  field_simp
  ring

theorem lower_average {g : ℂ → ℂ} (hd : Differentiable ℂ g) (h0 : g 0 ≠ 0)
    {R : ℝ} (hR : 0 < R) (S : Finset ℂ) (hS : ∀ z ∈ S, ‖z‖ ≤ R ∧ g z = 0) :
    (S.card : ℝ) + log ‖g 0‖ ≤ circleAverage (fun z => log ‖g z‖) 0 (exp 1 * R) := by
  classical
  let r := exp 1 * R
  have hr : 0 < r := by unfold r; positivity
  have hle : R ≤ r := le_mul_of_one_le_left hR.le (one_le_exp (by norm_num))
  have ha : AnalyticOnNhd ℂ g (closedBall 0 |r|) := fun z _ => hd.analyticAt z
  rw [ha.circleAverage_log_norm hr.ne' h0]
  apply add_le_add_left
  let D := MeromorphicOn.divisor g (closedBall 0 |r|)
  let w : ℂ → ℝ := fun z => (D z : ℝ) * log (r * ‖0-z‖⁻¹)
  let hfin := D.finiteSupport (isCompact_closedBall 0 |r|)
  let T := S ∪ hfin.toFinset
  have hsupp : Function.support w ⊆ (T : Set ℂ) := by
    intro z hz
    apply Finset.mem_union.mpr
    right
    apply hfin.mem_toFinset.mpr
    change D z ≠ 0
    intro hz'
    exact hz (by simp [w, hz'])
  change (S.card : ℝ) ≤ ∑ᶠ z, w z
  rw [finsum_eq_sum_of_support_subset w hsupp]
  refine le_trans (b := ∑ z ∈ S, w z) ?_ ?_
  · have h1 : (S.card : ℝ) = ∑ _z ∈ S, (1:ℝ) := by simp
    rw [h1]
    refine Finset.sum_le_sum (fun z hz => ?_)
    obtain ⟨hn, hg⟩ := hS z hz
    have hm : z ∈ closedBall (0 : ℂ) |r| := by
      rw [mem_closedBall, dist_zero_right, abs_of_pos hr]
      exact hn.trans hle
    have hne : D z ≠ 0 := OrderOne.mem_divisor_support_of_zero hd hm h0 hg
    have hp : 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha z
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => h0 (e ▸ hg))
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast (show 1 ≤ D z by omega)
    rw [zero_sub, norm_neg, ← div_eq_mul_inv, le_log_iff_exp_le (by positivity)]
    exact (le_div_iff₀ hz').mpr (mul_le_mul_of_nonneg_left hn (exp_pos _).le)
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    intro z _ _
    by_cases hz : D z = 0
    · simp [w, hz]
    have hm : z ∈ closedBall (0 : ℂ) |r| := D.supportWithinDomain hz
    have hp : 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha z
    apply mul_nonneg (by exact_mod_cast hp)
    rw [zero_sub, norm_neg]
    by_cases he : z = 0
    · simp [he]
    rw [mem_closedBall, dist_zero_right, abs_of_pos hr] at hm
    rw [← div_eq_mul_inv]
    exact log_nonneg ((one_le_div (norm_pos_iff.mpr he)).mpr hm)

theorem sharp_count (f : ℂ → ℂ) (hf : Differentiable ℂ f) {C a : ℝ}
    (hC : 1 ≤ C) (ha : 0 ≤ a) (hg : ∀ z, ‖f z‖ ≤ C * Real.exp (a * |z.im|))
    (hn : ∃ z, f z ≠ 0) {b : ℝ} (hb : 2 * Real.exp 1 * a / Real.pi < b) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Finset ℝ, (∀ x ∈ S, |x| ≤ R ∧ f x = 0) →
      (S.card : ℝ) ≤ b * R := by
  classical
  obtain ⟨c, hc⟩ := hn
  let g : ℂ → ℂ := fun z => f (z + c)
  have hd : Differentiable ℂ g := hf.comp (differentiable_id.add_const c)
  have h0 : g 0 ≠ 0 := by simpa [g] using hc
  have hbound (z : ℂ) : ‖g z‖ ≤ C * exp (a * (|z.im| + |c.im|)) := by
    refine (hg (z + c)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ C)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha)
  let k := 2 * exp 1 * a / π
  let B := log C + a * |c.im| + k * ‖c‖ - log ‖g 0‖
  have hbk : 0 < b - k := sub_pos.mpr hb
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (B / (b-k))]
    with R hR hlarge S hS
  let v : ℝ → ℂ := fun x => (x : ℂ) - c
  have hv : Function.Injective v := fun _ _ h => Complex.ofReal_injective (sub_left_inj.mp h)
  have hS' : ∀ z ∈ S.image v, ‖z‖ ≤ R + ‖c‖ ∧ g z = 0 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxR, hxz⟩ := hS x hx
    constructor
    · refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rwa [Complex.norm_real, Real.norm_eq_abs]
    · simpa only [g, v, sub_add_cancel] using hxz
  have hpos : 0 < R + ‖c‖ := by positivity
  have h := (lower_average hd h0 hpos (S.image v) hS').trans
    (upper_average hd hC ha (abs_nonneg _) (mul_pos (exp_pos _) hpos) hbound)
  rw [Finset.card_image_of_injective S hv, show 2 * a * (exp 1 * (R + ‖c‖)) / π =
    k * (R + ‖c‖) by unfold k; ring] at h
  have h' := (div_le_iff₀ hbk).mp hlarge
  unfold B at h'
  linarith

end RiemannResearch.Analysis.MellinSampleSharp
