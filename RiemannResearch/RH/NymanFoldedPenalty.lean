import RiemannResearch.RH.NymanFoldedCellEnergy
import RiemannResearch.RH.NymanFoldedLeakage
import RiemannResearch.RH.NymanFoldedProduct
import RiemannResearch.RH.NymanFoldedGrid
import RiemannResearch.RH.NymanFoldedSpectrum
import RiemannResearch.RH.NymanContinuousSpace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Varying the price of folded Nyman fluctuations

Source: the user-provided scalar leakage argument and the general-price
calculation in `RiemannResearch/NYMAN_FOLDED_SPECTRUM.md`, section
"Changing the fluctuation penalty". We complete the square using the actual
head and cell projections. The division-free identity holds for every real
price; positive prices give bounded suprema of savings and quantitative
comparison with squared leakage.

For prices below one the normalized difference of optimal losses converges
to leakage as the price tends to one. The cofinal RH implication retains its
explicit small-product hypothesis. No vanishing product or leakage rate is
assumed unconditionally.
-/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid

/-- The cell-mean loss with fluctuation price `s`. -/
def penaltyLoss (Q : ℕ) (s : ℝ) (x v : Hilbert) : ℝ :=
  ‖(cells Q).starProjection x - v‖ ^ 2 -
    (1 - s) * ‖(cells Q)ᗮ.starProjection v‖ ^ 2

/-- The price acts only on the within-cell fluctuation energy. -/
theorem penaltyLoss_pythagoras (Q : ℕ) (s : ℝ) (x v : Hilbert) :
    penaltyLoss Q s x v =
      ‖(cells Q).starProjection x - (cells Q).starProjection v‖ ^ 2 +
        s * ‖(cells Q)ᗮ.starProjection v‖ ^ 2 := by
  let M := cells Q
  have hm : M.starProjection (M.starProjection x) = M.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x)
  have ho : Mᗮ.starProjection (M.starProjection x - v) = -Mᗮ.starProjection v := by
    rw [map_sub, Submodule.starProjection_orthogonal_val, hm, sub_self, zero_sub]
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (M.starProjection x - v) M
  rw [map_sub, hm, ho, norm_neg] at h
  unfold penaltyLoss
  rw [h]
  ring


theorem penaltyLoss_half (Q : ℕ) (x v : Hilbert) :
    penaltyLoss Q (1 / 2) x v = halfPriceLoss Q x v := by
  unfold penaltyLoss halfPriceLoss
  ring

/-- Completing the square without division. This holds at every real price. -/
theorem penalty_remainder (Q : ℕ) (s : ℝ) (x : Hilbert)
    {v : Hilbert} (hv : v ∈ headSpace Q) :
    s * (headGap Q x - penaltyLoss Q s x v) =
      (1 - s) * leakage Q x -
      s * ‖(cells Q).starProjection v - resolvent Q x‖ ^ 2 -
      ‖s • (cells Q)ᗮ.starProjection v - spill Q x‖ ^ 2 := by
  let V := headSpace Q
  let M := cells Q
  let y := M.starProjection x
  let p := V.starProjection y
  let a := Mᗮ.starProjection v
  let z := spill Q x
  have hz : Mᗮ.starProjection p = z := Submodule.starProjection_orthogonal_val p
  have h₁ := Submodule.norm_sq_eq_add_norm_sq_starProjection (y - v) V
  rw [Submodule.starProjection_orthogonal_val, map_sub,
    Submodule.starProjection_eq_self_iff.mpr hv,
    show y - v - (V.starProjection y - v) = y - p by unfold p; abel] at h₁
  have h₂ := Submodule.norm_sq_eq_add_norm_sq_starProjection (v - p) M
  rw [map_sub, map_sub, hz, norm_sub_rev v p] at h₂
  change ‖y - v‖ ^ 2 = ‖p - v‖ ^ 2 + ‖y - p‖ ^ 2 at h₁
  change ‖p - v‖ ^ 2 =
    ‖M.starProjection v - M.starProjection p‖ ^ 2 + ‖a - z‖ ^ 2 at h₂
  change s * (‖y - p‖ ^ 2 - (‖y - v‖ ^ 2 - (1 - s) * ‖a‖ ^ 2)) =
    (1 - s) * ‖z‖ ^ 2 - s * ‖M.starProjection v - M.starProjection p‖ ^ 2 -
    ‖s • a - z‖ ^ 2
  rw [h₁, h₂, norm_sub_sq_real a z, norm_sub_sq_real (s • a) z,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  ring

theorem penalty_saving_le (Q : ℕ) (x : Hilbert) {s : ℝ} (hs : 0 < s)
    {v : Hilbert} (hv : v ∈ headSpace Q) :
    headGap Q x - penaltyLoss Q s x v ≤ ((1 - s) * leakage Q x) / s := by
  have h := penalty_remainder Q s x hv
  apply (le_div_iff₀ hs).mpr
  have h₀ := mul_nonneg hs.le
    (sq_nonneg ‖(cells Q).starProjection v - resolvent Q x‖)
  have h₁ := sq_nonneg ‖s • (cells Q)ᗮ.starProjection v - spill Q x‖
  nlinarith only [h, h₀, h₁]

/-- Difference of optimal losses at price one and price `s`. -/
def penaltyDrop (Q : ℕ) (s : ℝ) (x : Hilbert) : ℝ :=
  ⨆ v : headSpace Q, headGap Q x - penaltyLoss Q s x v

theorem penaltyDrop_half (Q : ℕ) (x : Hilbert) :
    penaltyDrop Q (1 / 2) x = priceDrop Q x := by
  simp only [penaltyDrop, priceDrop, penaltyLoss_half]

theorem penaltyDrop_bounds (Q : ℕ) (x : Hilbert) {s : ℝ} (hs : 0 < s) :
    (1 - s) * leakage Q x ≤ penaltyDrop Q s x ∧
    penaltyDrop Q s x ≤ ((1 - s) * leakage Q x) / s := by
  let f := fun v : headSpace Q => headGap Q x - penaltyLoss Q s x v
  have hu (v : headSpace Q) : f v ≤ ((1 - s) * leakage Q x) / s :=
    penalty_saving_le Q x hs v.property
  refine ⟨?_, ciSup_le hu⟩
  let v := (headSpace Q).orthogonalProjectionOnto ((cells Q).starProjection x)
  have h := le_ciSup (show BddAbove (Set.range f) from
    ⟨_, by rintro _ ⟨w, rfl⟩; exact hu w⟩) v
  have he : (cells Q)ᗮ.starProjection (v : Hilbert) = spill Q x :=
    Submodule.starProjection_orthogonal_val _
  have hf : f v = (1 - s) * leakage Q x := by
    unfold f penaltyLoss
    rw [he]
    change headGap Q x - (headGap Q x - (1 - s) * leakage Q x) = _
    ring
  rw [hf] at h
  exact h

/-- Normalized change in optimal loss. The value at price one is excluded below. -/
def normalizedPenaltyDrop (Q : ℕ) (s : ℝ) (x : Hilbert) : ℝ :=
  penaltyDrop Q s x / (1 - s)

theorem normalizedPenaltyDrop_bounds (Q : ℕ) (x : Hilbert) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    leakage Q x ≤ normalizedPenaltyDrop Q s x ∧
    normalizedPenaltyDrop Q s x ≤ leakage Q x / s := by
  obtain ⟨hl, hu⟩ := penaltyDrop_bounds Q x hs
  unfold normalizedPenaltyDrop
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hs')).mpr
    simpa only [mul_comm] using hl
  · apply (div_le_iff₀ (sub_pos.mpr hs')).mpr
    calc
      penaltyDrop Q s x ≤ ((1 - s) * leakage Q x) / s := hu
      _ = (leakage Q x / s) * (1 - s) := by ring

theorem normalizedPenaltyDrop_error (Q : ℕ) (x : Hilbert) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    0 ≤ normalizedPenaltyDrop Q s x - leakage Q x ∧
    normalizedPenaltyDrop Q s x - leakage Q x ≤ ((1 - s) * leakage Q x) / s := by
  have h := normalizedPenaltyDrop_bounds Q x hs hs'
  refine ⟨sub_nonneg.mpr h.1, ?_⟩
  calc
    normalizedPenaltyDrop Q s x - leakage Q x ≤ leakage Q x / s - leakage Q x :=
      sub_le_sub_right h.2 _
    _ = ((1 - s) * leakage Q x) / s := by field_simp [hs.ne']

/-- From prices below one, the normalized loss difference tends to leakage. -/
theorem normalizedPenaltyDrop_tendsto {ι : Type*} {l : Filter ι}
    (Q : ℕ) (x : Hilbert) {s : ι → ℝ}
    (hs : ∀ᶠ n in l, 0 < s n ∧ s n < 1) (ht : Tendsto s l (𝓝 1)) :
    Tendsto (fun n => normalizedPenaltyDrop Q (s n) x) l (𝓝 (leakage Q x)) := by
  have hquot : Tendsto (fun n => leakage Q x / s n) l (𝓝 (leakage Q x / (1 : ℝ))) :=
    tendsto_const_nhds.div ht (by norm_num)
  have hup : Tendsto (fun n => leakage Q x / s n - leakage Q x) l (𝓝 0) := by
    simpa only [div_one, sub_self] using hquot.sub_const (leakage Q x)
  have hz : Tendsto (fun n => normalizedPenaltyDrop Q (s n) x - leakage Q x)
      l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [hs] with n hn
      exact sub_nonneg.mpr (normalizedPenaltyDrop_bounds Q x hn.1 hn.2).1
    · filter_upwards [hs] with n hn
      exact sub_le_sub_right (normalizedPenaltyDrop_bounds Q x hn.1 hn.2).2 _
  simpa only [sub_add_cancel, zero_add] using hz.add_const (leakage Q x)

/-- At each fixed price in `(0,1)`, the normalized product condition is equivalent. -/
theorem leakage_product_iff_normalizedPenaltyDrop_product (x : Hilbert) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N, exactCost Q x * leakage Q x < ε) ↔
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N,
      exactCost Q x * normalizedPenaltyDrop Q s x < ε) := by
  constructor
  · intro hp ε hε N
    obtain ⟨Q, hQ, h⟩ := hp (ε * s) (mul_pos hε hs) N
    refine ⟨Q, hQ, ?_⟩
    calc
      exactCost Q x * normalizedPenaltyDrop Q s x ≤
          exactCost Q x * (leakage Q x / s) :=
        mul_le_mul_of_nonneg_left (normalizedPenaltyDrop_bounds Q x hs hs').2
          (show 0 ≤ exactCost Q x from sq_nonneg _)
      _ = (exactCost Q x * leakage Q x) / s := by ring
      _ < ε := (div_lt_iff₀ hs).mpr h
  · intro hp ε hε N
    obtain ⟨Q, hQ, h⟩ := hp ε hε N
    refine ⟨Q, hQ, ?_⟩
    exact (mul_le_mul_of_nonneg_left (normalizedPenaltyDrop_bounds Q x hs hs').1
      (show 0 ≤ exactCost Q x from sq_nonneg _)).trans_lt h

/-- Moving prices require normalization by their distance from one. -/
theorem rh_of_constant_moving_penalty_product {s : ℕ → ℝ}
    (hs : ∀ᶠ Q in atTop, 0 < s Q ∧ s Q < 1)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N,
      exactCost Q unitVector * normalizedPenaltyDrop Q (s Q) unitVector < ε) :
    RiemannHypothesis := by
  apply rh_of_constant_leakage_product
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hs
  intro ε hε N
  obtain ⟨Q, hQ, h⟩ := hp ε hε (max N N₀)
  have hprice := hN₀ Q ((le_max_right _ _).trans hQ)
  refine ⟨Q, (le_max_left _ _).trans hQ, ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (normalizedPenaltyDrop_bounds Q unitVector hprice.1 hprice.2).1
    (show 0 ≤ exactCost Q unitVector from sq_nonneg _)).trans_lt h

/-- Reflection makes the one-sided slope estimate uniform in the mesh. -/
theorem normalizedPenaltyDrop_uniform_error (Q : ℕ) (x : Hilbert) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    0 ≤ normalizedPenaltyDrop Q s x - leakage Q x ∧
    normalizedPenaltyDrop Q s x - leakage Q x ≤
      (1 - s) * ‖x‖ ^ 2 / (4 * s) := by
  refine ⟨(normalizedPenaltyDrop_error Q x hs hs').1, ?_⟩
  calc
    normalizedPenaltyDrop Q s x - leakage Q x ≤ ((1 - s) * leakage Q x) / s :=
      (normalizedPenaltyDrop_error Q x hs hs').2
    _ = ((1 - s) / s) * leakage Q x := by ring
    _ ≤ ((1 - s) / s) * (‖x‖ ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (leakage_le_quarter_norm Q x)
        (div_nonneg (sub_nonneg.mpr hs'.le) hs.le)
    _ = _ := by ring


end RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid
