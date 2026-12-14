import RiemannResearch.RH.NymanFoldedProduct
import RiemannResearch.RH.NymanFoldedGram
import RiemannResearch.RH.NymanFoldedGrid
import RiemannResearch.RH.NymanFoldedSpectrum
import RiemannResearch.RH.NymanContinuousSpace
import RiemannResearch.RH.LegalTailNymanProjection
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import RiemannResearch.Analysis.CompressedSpectralCutoff
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar leakage on the folded Nyman grid

Source: user-provided argument for the mixed test and the cofinal implication.
The defect comparison uses an orthogonal reflection. Both product hypotheses
remain open for the constant.
-/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
open RiemannResearch.Analysis.CompressedSpectralCutoff
open RiemannResearch.RH.Pareto.PrimePowerSchur
namespace RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid

/-- Physical fluctuation of the least-squares head. -/
def spill (Q : ℕ) (x : Hilbert) : Hilbert :=
  (headSpace Q).starProjection ((cells Q).starProjection x) - resolvent Q x

def leakage (Q : ℕ) (x : Hilbert) : ℝ := ‖spill Q x‖ ^ 2

/-- Squared distance of the prescribed cell input to the clipped head. -/
def headGap (Q : ℕ) (x : Hilbert) : ℝ :=
  ‖(cells Q).starProjection x - (headSpace Q).starProjection ((cells Q).starProjection x)‖ ^ 2

theorem fluctuation_compressed (Q : ℕ) (y : cells Q) :
    fluctuation Q (cellEquiv Q y) =
      (headSpace Q).starProjection (y : Hilbert) - (cellEquiv Q y : Hilbert) := by
  unfold fluctuation synthesize
  rw [LinearEquiv.symm_apply_apply]

theorem spill_eq (Q : ℕ) (x : Hilbert) :
    spill Q x = fluctuation Q (cellEquiv Q ((cells Q).orthogonalProjectionOnto x)) :=
  (fluctuation_compressed Q _).symm

theorem spill_pair (Q : ℕ) (x : Hilbert) :
    ⟪spill Q x, fluctuation Q ((cells Q).orthogonalProjectionOnto x)⟫_ℂ =
      (headGap Q x : ℂ) := by
  let y := (cells Q).orthogonalProjectionOnto x
  let p := (headSpace Q).starProjection (y : Hilbert)
  have he : ⟪cellEquiv Q y, y⟫_ℂ = ⟪p, (y : Hilbert)⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y p
  have ho : ⟪(y : Hilbert) - p, p⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (((headSpace Q).mem_orthogonal _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := headSpace Q) (y : Hilbert))
      p ((headSpace Q).starProjection_apply_mem _))
  rw [spill_eq, fluctuation_mixed]
  change ⟪y - cellEquiv Q y, y⟫_ℂ = ((‖(y : Hilbert) - p‖ ^ 2 : ℝ) : ℂ)
  calc
    _ = ⟪(y : Hilbert) - p, (y : Hilbert) - p⟫_ℂ := by
      rw [inner_sub_left, he, inner_sub_right, ho, sub_zero, inner_sub_left]
      rfl
    _ = _ := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] <;> rfl

/-- Second Gram moment in terms of the compression alone. -/
theorem leakage_moment (Q : ℕ) (x : Hilbert) :
    ⟪resolvent Q x - (cells Q).starProjection ((headSpace Q).starProjection
      (resolvent Q x)), (cells Q).starProjection x⟫_ℂ = (leakage Q x : ℂ) := by
  let y := (cells Q).orthogonalProjectionOnto x
  let R := cellEquiv Q
  have he : ⟪R (y - R y), y⟫_ℂ = ⟪y - R y, R y⟫_ℂ :=
    compression_symm (cells Q) (headSpace Q) _ _
  rw [map_sub] at he
  change ⟪R y - R (R y), y⟫_ℂ = _
  rw [he, ← fluctuation_mixed, inner_self_eq_norm_sq_to_K, leakage, spill_eq, Complex.ofReal_pow]
  rfl

/-- Scalar leakage bound with the physical normalization. -/
theorem scalar_leakage (Q : ℕ) (x : Hilbert) :
    headGap Q x ^ 2 ≤ exactCost Q x * leakage Q x := by
  have hh := norm_inner_le_norm (spill Q x)
    (fluctuation Q ((cells Q).orthogonalProjectionOnto x)) (𝕜 := ℂ)
  rw [spill_pair, Complex.norm_real, Real.norm_eq_abs] at hh
  have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs, mul_pow, mul_comm] at h
  exact h

theorem leakage_le_defect_mul (Q : ℕ) (x : Hilbert) :
    leakage Q x ≤ defect Q x * ‖(cells Q).starProjection x‖ := by
  have h := norm_inner_le_norm
    (resolvent Q x - (cells Q).starProjection ((headSpace Q).starProjection
      (resolvent Q x))) ((cells Q).starProjection x) (𝕜 := ℂ)
  rw [leakage_moment, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ leakage Q x from sq_nonneg _)] at h
  exact h

theorem constant_product_le_cubic (Q : ℕ) :
    exactCost Q unitVector * leakage Q unitVector ≤
      exactCost Q unitVector * defect Q unitVector := by
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ exactCost Q unitVector from sq_nonneg _)
  refine (leakage_le_defect_mul _ _).trans ?_
  have h := (cells Q).norm_starProjection_apply_le unitVector
  rw [unitVector_norm] at h
  exact mul_le_of_le_one_right (norm_nonneg _) h

/-- The exact Pythagorean remainder in the opposite comparison. Reflecting
the spill in the head doubles the projected idempotence defect. -/
theorem leakage_reflection (Q : ℕ) (x : Hilbert) :
    leakage Q x = 4 * defect Q x ^ 2 +
      ‖(cells Q)ᗮ.starProjection ((headSpace Q).reflection (spill Q x))‖ ^ 2 := by
  let M := cells Q
  let V := headSpace Q
  let p := V.starProjection (M.starProjection x)
  let w := resolvent Q x - M.starProjection (V.starProjection (resolvent Q x))
  have hp : V.starProjection p = p :=
    Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem _)
  have hm : M.starProjection (resolvent Q x) = resolvent Q x :=
    Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem _)
  have he : M.starProjection (V.reflection (spill Q x)) = w + w := by
    rw [Submodule.reflection_apply, two_smul, map_sub, map_add]
    change M.starProjection (V.starProjection (p - resolvent Q x)) +
      M.starProjection (V.starProjection (p - resolvent Q x)) -
      M.starProjection (p - resolvent Q x) = w + w
    rw [map_sub, hp, map_sub, map_sub, hm, show M.starProjection p = resolvent Q x by rfl,
      sub_self, sub_zero]
  have ht := Submodule.norm_sq_eq_add_norm_sq_starProjection (V.reflection (spill Q x)) M
  rw [LinearIsometryEquiv.norm_map, he, ← two_smul ℝ w, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2), mul_pow, show (2:ℝ)^2 = 4 by norm_num] at ht
  exact ht

theorem four_defect_sq_le_leakage (Q : ℕ) (x : Hilbert) :
    4 * defect Q x ^ 2 ≤ leakage Q x := by
  rw [leakage_reflection]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem headGap_tendsto (x : Hilbert) :
    Tendsto (fun Q => headGap Q x) atTop (𝓝 (‖x - closedSpace.starProjection x‖ ^ 2)) :=
  ((cells_tendsto x).sub
    (project_varying headSpace (cells_tendsto x) (head_tendsto x))).norm.pow 2

theorem leakage_tendsto_zero (x : Hilbert) :
    Tendsto (fun Q => leakage Q x) atTop (𝓝 0) := by
  have h := (project_varying headSpace (cells_tendsto x) (head_tendsto x)).sub
    (resolvent_tendsto x)
  simpa [leakage, spill] using h.norm.pow 2

theorem headGap_constant_sq_tendsto :
    Tendsto (fun Q => headGap Q unitVector ^ 2) atTop
      (𝓝 ((1 - ⨆ K, normalizedLegalTailMeanCapacity K) ^ 2)) := by
  have h := tendsto_nhds_unique
    (gramHigh_tendsto (a := 1) zero_lt_one unitVector |>.norm.pow 2)
    (gramHigh_constant_tendsto (a := 1) zero_lt_one)
  rw [← h]
  exact (headGap_tendsto _).pow 2

/-- Cofinal smallness of the scalar product forces membership in the closed span. -/
theorem mem_closedSpace_of_leakage_product {x : Hilbert}
    (hp : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N, exactCost Q x * leakage Q x < ε) :
    x ∈ closedSpace := by
  apply Submodule.starProjection_eq_self_iff.mp
  by_contra hn
  have ht := (headGap_tendsto x).pow 2
  have hd := pow_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))) 2) 2
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds (half_lt_self hd)))
  obtain ⟨Q,hQ,hs⟩ := hp _ (half_pos hd) N
  exact (not_lt_of_ge (scalar_leakage Q x)) (hs.trans (hN Q hQ))

/-- Conditional research reduction. The displayed estimate is open. -/
theorem rh_of_constant_leakage_product
    (hp : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N,
      exactCost Q unitVector * leakage Q unitVector < ε) : RiemannHypothesis := by
  apply gramHigh_constant_zero_iff_rh.mp
  have h := (gramHigh_tendsto (a := 1) zero_lt_one unitVector).norm.pow 2
  rw [Submodule.starProjection_eq_self_iff.mpr (mem_closedSpace_of_leakage_product hp),
    sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  exact h

/-- The scalar head gap contains the squared cell error and all leakage. -/
theorem headGap_pythagoras (Q : ℕ) (x : Hilbert) :
    headGap Q x = ‖(cells Q).starProjection x - resolvent Q x‖ ^ 2 + leakage Q x := by
  let M := cells Q
  let p := (headSpace Q).starProjection (M.starProjection x)
  have hm : M.starProjection (M.starProjection x) = M.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x)
  have hz : Mᗮ.starProjection (M.starProjection x - p) = -spill Q x := by
    rw [Submodule.starProjection_orthogonal_val, map_sub, hm]
    change M.starProjection x - p - (M.starProjection x - M.starProjection p) =
      -(p - M.starProjection p)
    abel
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (M.starProjection x - p) M
  rw [map_sub, hm, hz, norm_neg] at h
  exact h

/-- The precise nonnegative remainder discarded by scalar Cauchy--Schwarz. -/
theorem scalar_leakage_remainder (Q : ℕ) (x : Hilbert) (hL : leakage Q x ≠ 0) :
    exactCost Q x * leakage Q x - headGap Q x ^ 2 =
      leakage Q x *
        ‖fluctuation Q ((cells Q).orthogonalProjectionOnto x) -
          (headGap Q x / leakage Q x) • spill Q x‖ ^ 2 := by
  have hi : ⟪fluctuation Q ((cells Q).orthogonalProjectionOnto x), spill Q x⟫_ℝ =
      headGap Q x := by
    have hr := norm_sub_sq_real (spill Q x)
      (fluctuation Q ((cells Q).orthogonalProjectionOnto x))
    have hc := norm_sub_sq (𝕜 := ℂ) (spill Q x)
      (fluctuation Q ((cells Q).orthogonalProjectionOnto x))
    rw [spill_pair] at hc
    change ‖spill Q x - fluctuation Q ((cells Q).orthogonalProjectionOnto x)‖ ^ 2 =
      ‖spill Q x‖ ^ 2 - 2 * headGap Q x +
        ‖fluctuation Q ((cells Q).orthogonalProjectionOnto x)‖ ^ 2 at hc
    rw [real_inner_comm]
    linarith only [hr, hc]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, hi]
  change exactCost Q x * leakage Q x - headGap Q x ^ 2 =
    leakage Q x * (exactCost Q x - 2 * (headGap Q x / leakage Q x * headGap Q x) +
      (headGap Q x / leakage Q x) ^ 2 * leakage Q x)
  field_simp [hL]
  <;> ring

/-- Reflection of the cell input gives a second exact leakage identity. -/
theorem input_reflection_energy (Q : ℕ) (x : Hilbert) :
    ‖(cells Q).starProjection x‖ ^ 2 =
      ‖resolvent Q x + resolvent Q x - (cells Q).starProjection x‖ ^ 2 +
        4 * leakage Q x := by
  let M := cells Q
  let V := headSpace Q
  let y := M.starProjection x
  have hm : M.starProjection y = y :=
    Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x)
  have he : M.starProjection (V.reflection y) = resolvent Q x + resolvent Q x - y := by
    rw [Submodule.reflection_apply, two_smul, map_sub, map_add, hm]
    rfl
  have ho : Mᗮ.starProjection (V.reflection y) = spill Q x + spill Q x := by
    rw [Submodule.starProjection_orthogonal_val, he, Submodule.reflection_apply, two_smul]
    change (V.starProjection y + V.starProjection y - y) -
      (resolvent Q x + resolvent Q x - y) =
      (V.starProjection y - resolvent Q x) + (V.starProjection y - resolvent Q x)
    abel
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (V.reflection y) M
  rw [LinearIsometryEquiv.norm_map, he, ho, ← two_smul ℝ (spill Q x),
    norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_pow] at h
  norm_num only [show (2:ℝ)^2 = 4 by norm_num] at h
  exact h

theorem leakage_le_quarter_norm (Q : ℕ) (x : Hilbert) :
    leakage Q x ≤ ‖x‖ ^ 2 / 4 := by
  have h := input_reflection_energy Q x
  have hm := pow_le_pow_left₀ (norm_nonneg _) ((cells Q).norm_starProjection_apply_le x) 2
  have hz := sq_nonneg ‖resolvent Q x + resolvent Q x - (cells Q).starProjection x‖
  linarith only [h, hm, hz]

/-- A positive capacity deficit forces an eventual lower bound for the product. -/
theorem eventual_constant_leakage_barrier {b : ℝ}
    (hb : b < (1 - ⨆ K, normalizedLegalTailMeanCapacity K) ^ 2) :
    ∀ᶠ Q : ℕ in atTop, b < exactCost Q unitVector * leakage Q unitVector := by
  filter_upwards [headGap_constant_sq_tendsto.eventually (lt_mem_nhds hb)] with Q hQ
  exact hQ.trans_le (scalar_leakage Q unitVector)

end RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid
