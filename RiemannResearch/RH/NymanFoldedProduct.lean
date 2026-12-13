import RiemannResearch.RH.NymanFoldedGram
import RiemannResearch.RH.NymanFoldedSpectrum
import RiemannResearch.RH.NymanFoldedGrid
import RiemannResearch.RH.NymanContinuousSpace
import RiemannResearch.Analysis.CompressedSpectralCutoff
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # A product bound for the escaping Gram spectrum

Let R be cell compression and C=I-R. A test against K R C y bounds
the cube of the mean error by the exact-mean cost times the idempotence
defect. This proof uses the actual grid and no coefficient bound.
-/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
open RiemannResearch.Analysis.CompressedSpectralCutoff
namespace RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid

/-- Signed pairing before applying any norm inequalities. -/
theorem fluctuation_mixed (Q : ℕ) (x y : cells Q) :
    ⟪fluctuation Q (cellEquiv Q x), fluctuation Q y⟫_ℂ =
      ⟪x - cellEquiv Q x, y⟫_ℂ := by
  rw [fluctuation_gram]
  change ⟪(cellEquiv Q).symm (cellEquiv Q x) - cellEquiv Q x,y⟫_ℂ = _
  rw [LinearEquiv.symm_apply_apply]

private theorem complement_contract (Q : ℕ) (v : cells Q) :
    ‖v - cellEquiv Q v‖ ≤ ‖v‖ := by
  have h := (cells Q).norm_starProjection_apply_le ((headSpace Q)ᗮ.starProjection (v : Hilbert))
  refine le_trans ?_ (h.trans ((headSpace Q)ᗮ.norm_starProjection_apply_le (v : Hilbert)))
  rw [Submodule.starProjection_orthogonal_val, map_sub,
    Submodule.starProjection_eq_self_iff.mpr v.property]
  exact le_rfl

theorem fluctuation_test (Q : ℕ) (y : cells Q) :
    let v := y - cellEquiv Q y
    ⟪fluctuation Q (cellEquiv Q v), fluctuation Q y⟫_ℂ = ⟪v,v⟫_ℂ := by
  let v := y - cellEquiv Q y
  have he : ⟪cellEquiv Q v, y⟫_ℂ = ⟪v,cellEquiv Q y⟫_ℂ :=
    compression_symm (cells Q) (headSpace Q) v y
  change ⟪fluctuation Q (cellEquiv Q v), fluctuation Q y⟫_ℂ = ⟪v,v⟫_ℂ
  rw [fluctuation_mixed, inner_sub_left, he, ← inner_sub_right]

/-- Sharp cubic interpolation. The constant one is independent of Q. -/
theorem cubic_error (Q : ℕ) (y : cells Q) :
    ‖y - cellEquiv Q y‖ ^ 3 ≤
      ‖fluctuation Q y‖ ^ 2 * ‖cellEquiv Q (y - cellEquiv Q y)‖ := by
  let v := y - cellEquiv Q y
  let t := fluctuation Q (cellEquiv Q v)
  have h₁ : ‖v‖ ^ 2 ≤ ‖t‖ * ‖fluctuation Q y‖ := by
    have he : ⟪t, fluctuation Q y⟫_ℂ = ⟪v,v⟫_ℂ := fluctuation_test Q y
    have hh := norm_inner_le_norm t (fluctuation Q y) (𝕜 := ℂ)
    rw [he, inner_self_eq_norm_sq_to_K] at hh
    simpa using hh
  have h₂ : ‖t‖ ^ 2 ≤ ‖v‖ * ‖cellEquiv Q v‖ := by
    have he : ⟪t,t⟫_ℂ = ⟪v - cellEquiv Q v,cellEquiv Q v⟫_ℂ :=
      fluctuation_mixed Q v (cellEquiv Q v)
    have hh := (norm_inner_le_norm (v - cellEquiv Q v) (cellEquiv Q v) (𝕜 := ℂ)).trans
      (mul_le_mul_of_nonneg_right (complement_contract Q v) (norm_nonneg _))
    rw [← he, inner_self_eq_norm_sq_to_K] at hh
    simpa using hh
  change ‖v‖ ^ 3 ≤ ‖fluctuation Q y‖ ^ 2 * ‖cellEquiv Q v‖
  rcases eq_or_ne v 0 with hz | hz
  · simp [hz]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = (‖v‖ ^ 2) ^ 2 := by ring
    _ ≤ (‖t‖ * ‖fluctuation Q y‖)^2 := pow_le_pow_left₀ (by positivity) h₁ 2
    _ = ‖t‖^2 * ‖fluctuation Q y‖^2 := mul_pow _ _ _
    _ ≤ (‖v‖ * ‖cellEquiv Q v‖) * ‖fluctuation Q y‖^2 :=
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring
/-- Physical squared fluctuation cost of imposing all cell means exactly. -/
def exactCost (Q : ℕ) (x : Hilbert) : ℝ :=
  ‖fluctuation Q ((cells Q).orthogonalProjectionOnto x)‖ ^ 2

theorem cubic_defect (Q : ℕ) (x : Hilbert) :
    ‖(cells Q).starProjection x - resolvent Q x‖ ^ 3 ≤ exactCost Q x * defect Q x := by
  have h := cubic_error Q ((cells Q).orthogonalProjectionOnto x)
  rw [map_sub] at h
  exact h

/-- Smallness along a cofinal set suffices. No speed of convergence is imposed on
either factor separately. The small-product hypothesis remains open on the constant. -/
theorem gramHigh_zero_of_product {x : Hilbert}
    (hp : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N, exactCost Q x * defect Q x < ε)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Q => gramHigh Q a x) atTop (𝓝 0) := by
  suffices he : x - closedSpace.starProjection x = 0 by
    rw [← he]
    exact gramHigh_tendsto ha x
  by_contra hn
  have hd := pow_pos (norm_pos_iff.mpr hn) 3
  have ht := ((cells_tendsto x).sub (resolvent_tendsto x)).norm.pow 3
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds (half_lt_self hd)))
  obtain ⟨Q, hQ, hsmall⟩ := hp _ (half_pos hd) N
  exact (not_lt_of_ge (cubic_defect Q x)) (hsmall.trans (hN Q hQ))

theorem rh_of_constant_product
    (hp : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N,
      exactCost Q unitVector * defect Q unitVector < ε) : RiemannHypothesis := by
  apply gramHigh_constant_zero_iff_rh.mp
  simpa using (gramHigh_zero_of_product hp zero_lt_one).norm.pow 2
/-- The growing interval in the spectrum of K* K has a finite-data endpoint. -/
def level (Q : ℕ) (x : Hilbert) : ℝ := (moving Q x)⁻¹ - 1

theorem level_tendsto_atTop (x : Hilbert) :
    Tendsto (fun Q => level Q x) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hb : 0 < |b| + 1 := by positivity
  filter_upwards [(moving_tendsto_zero x).eventually
    (gt_mem_nhds (one_div_pos.mpr hb))] with Q h
  change moving Q x < 1 / (|b| + 1) at h
  unfold level
  rw [le_sub_iff_add_le]
  apply le_trans (show b + 1 ≤ |b| + 1 by linarith [le_abs_self b])
  rw [le_inv_comm₀ hb (moving_pos Q x)]
  simpa [one_div] using h.le

theorem gramHigh_level (x : Hilbert) :
    ∀ᶠ Q in atTop, gramHigh Q (level Q x) x = high Q (moving Q x) x := by
  filter_upwards [(level_tendsto_atTop x).eventually (eventually_gt_atTop 0)] with Q hQ
  rw [gramHigh_eq Q hQ, level, show 1 + ((moving Q x)⁻¹ - 1) = (moving Q x)⁻¹ by ring, one_div, inv_inv]

/-- Unconditional vanishing on the growing Gram interval [1,level). -/
theorem gramHigh_growing_band (x : Hilbert) :
    Tendsto (fun Q => gramHigh Q 1 x - gramHigh Q (level Q x) x) atTop (𝓝 0) := by
  apply (growing_band_tendsto_zero x).congr'
  filter_upwards [gramHigh_level x] with Q h
  rw [h, gramHigh_eq Q zero_lt_one, one_add_one_eq_two]
end RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid
