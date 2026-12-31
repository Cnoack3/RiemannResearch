import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative propagation from a real sublevel set

Source: *Mellin sampling at zeta ordinates*, pp. 3–4. Iterate analytic
divided differences. Removing a short interval after each choice of a
node preserves a positive supply of nodes. On the outer circle a divided
difference costs a factor of at most 1/15. This proves the geometric
remainder by the maximum principle without a contour integral formula.
-/

noncomputable section
open MeasureTheory Real Set Metric
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleOscillation

private theorem divided_bound {f : ℂ → ℂ} {z v : ℂ} {M δ d : ℝ}
    (hz : ‖f z‖ ≤ M) (hv : ‖f v‖ ≤ δ) (hd : 0 < d) (hd' : d ≤ ‖z - v‖) :
    ‖dslope f v z‖ ≤ (M+δ) / d := by
  apply (le_div_iff₀ hd).mpr
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right hd' (norm_nonneg _)).trans
  rw [← norm_smul, sub_smul_dslope]
  exact (norm_sub_le _ _).trans (add_le_add hz hv)

theorem propagation {f : ℂ → ℂ} {z : ℂ} {M δ d : ℝ} {E : Set ℝ} (n : ℕ)
    (hf : DifferentiableOn ℂ f (closedBall 0 16))
    (hM : ∀ w : ℂ, ‖w‖ = 16 → ‖f w‖ ≤ M) (hδ : 0 ≤ δ)
    (hz : ‖z‖ ≤ 5) (hd : 0 < d) (hu : d ≤ 1)
    (hE : E ⊆ Ioc (0:ℝ) 1) (hsize : 2 * d * n < volume.real E)
    (hsmall : ∀ x ∈ E, ‖f x‖ ≤ δ) :
    ‖f z‖ ≤ δ * (16/d)^n + M * (6/15 : ℝ)^n := by
  induction n generalizing f M δ E with
  | zero =>
    have h : DiffContOnCl ℂ f (ball 0 16) :=
      ⟨hf.mono ball_subset_closedBall, hf.continuousOn.mono closure_ball_subset_closedBall⟩
    have hm : ‖f z‖ ≤ M := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h ?_ ?_
      · intro w hw
        have he := frontier_ball_subset_sphere hw
        rw [mem_sphere, dist_zero_right] at he
        exact hM w he
      · apply subset_closure
        rw [mem_ball, dist_zero_right]
        linarith
    simp only [pow_zero, mul_one]
    linarith
  | succ n ih =>
    have hpos : 0 < volume.real E := lt_of_le_of_lt (by positivity) hsize
    obtain ⟨x,hx⟩ : E.Nonempty := by
      by_contra! hn
      rw [hn, measureReal_empty] at hpos
      exact lt_irrefl _ hpos
    let F := E \ Icc (x-d) (x+d)
    have hm : 2 * d * n < volume.real F := by
      have hsub : E ⊆ F ∪ Icc (x-d) (x+d) := by unfold F; grind
      have hfin : volume F ≠ ⊤ :=
        measure_ne_top_of_subset (show F ⊆ Ioc (0:ℝ) 1 from sdiff_subset.trans hE) (by simp)
      have h := (measureReal_mono hsub
        (measure_union_lt_top hfin.lt_top (by simp)).ne).trans (measureReal_union_le _ _)
      rw [Real.volume_real_Icc, max_eq_left (by linarith)] at h
      rw [Nat.cast_succ] at hsize
      linarith
    have hx' : ‖(x:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hE hx).1]
      exact (hE hx).2
    have hdiff : DifferentiableOn ℂ (dslope f (x:ℂ)) (closedBall 0 16) := by
      refine (Complex.differentiableOn_dslope ?_).mpr hf
      refine Filter.mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
      rw [mem_ball, dist_zero_right]
      linarith
    have houter (w : ℂ) (hw : ‖w‖ = 16) :
        ‖dslope f (x:ℂ) w‖ ≤ (M+δ) / 15 := by
      apply divided_bound (hM w hw) (hsmall x hx) (by norm_num)
      linarith [norm_sub_norm_le w (x:ℂ)]
    have hinner (y : ℝ) (hy : y ∈ F) : ‖dslope f (x:ℂ) y‖ ≤ (δ+δ) / d := by
      apply divided_bound (hsmall y hy.1) (hsmall x hx) hd
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_contra! h
      exact hy.2 ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
    have hi := ih hdiff houter (by positivity) (sdiff_subset.trans hE) hm hinner
    have ht : ‖f z‖ ≤ 6 * ‖dslope f (x:ℂ) z‖ + δ := by
      have h := norm_add_le ((z-(x:ℂ)) • dslope f (x:ℂ) z) (f x)
      rw [sub_smul_dslope, sub_add_cancel] at h
      apply h.trans
      rw [← sub_smul_dslope f (x:ℂ) z, norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)) (hsmall x hx)
    have he : 1 ≤ (16/d)^n := one_le_pow₀ ((one_le_div hd).mpr (by linarith))
    have he' : (6/15 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have he'' : δ ≤ δ * d⁻¹ * (16/d)^n := by
      have hinv : 1 ≤ d⁻¹ := one_le_inv₀ hd |>.mpr hu
      exact le_trans (le_mul_of_one_le_right hδ hinv)
        (le_mul_of_one_le_right (by positivity) he)
    rw [pow_succ, pow_succ]
    simp only [div_eq_mul_inv] at *
    linarith [mul_le_mul_of_nonneg_left he' hδ]

end RiemannResearch.Analysis.MellinSampleOscillation
