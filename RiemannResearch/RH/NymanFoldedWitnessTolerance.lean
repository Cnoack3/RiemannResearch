import RiemannResearch.RH.NymanFoldedLeakage
import RiemannResearch.Analysis.CompressedSpectralCutoff
import RiemannResearch.RH.NymanFoldedSpectrum
import RiemannResearch.RH.NymanFoldedGrid
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # The cost of approximating cell means on the folded Nyman grid -/

noncomputable section
open RiemannResearch.Analysis.CompressedSpectralCutoff
open Filter
open scoped Topology InnerProductSpace
namespace RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid

/-- A head witness can miss the prescribed cell means. The signed pairing
splits into its mean error and its within-cell fluctuation. -/
theorem headGap_witness_pair (Q : ℕ) (x : Hilbert) {v : Hilbert} (hv : v ∈ headSpace Q) :
    let M := (cells Q).starProjection
    let y := M x
    let w := y - (headSpace Q).starProjection y
    (headGap Q x : ℂ) = ⟪M w, y - M v⟫_ℂ + ⟪spill Q x, v - M v⟫_ℂ := by
  let M := (cells Q).starProjection
  let y := M x
  let p := (headSpace Q).starProjection y
  let w := y - p
  have horth : w ∈ (headSpace Q)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hzero (a : Hilbert) (ha : a ∈ headSpace Q) : ⟪w,a⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (((headSpace Q).mem_orthogonal _).mp horth a ha)
  have hm (a : Hilbert) : M (M a) = M a :=
    Submodule.starProjection_eq_self_iff.mpr ((cells Q).starProjection_apply_mem a)
  have he : M (y - M v) = y - M v := by change M (M x - M v) = _; rw [map_sub, hm, hm]
  have hf : M (v - M v) = 0 := by rw [map_sub, hm, sub_self]
  have hw : w = M w - spill Q x := by
    change y - p = M (y - p) - (p - M p)
    rw [map_sub, show M y = y from hm x]
    abel
  have hz : ⟪M w, v - M v⟫_ℂ = 0 := by
    rw [Submodule.inner_starProjection_left_eq_right, hf, inner_zero_right]
  change (↑(‖w‖ ^ 2) : ℂ) = ⟪M w, y - M v⟫_ℂ + ⟪spill Q x, v - M v⟫_ℂ
  calc
    _ = ⟪w, y-v⟫_ℂ := by
      rw [inner_sub_right, hzero v hv, sub_zero, show y = w+p by dsimp [w]; abel,
        inner_add_right, hzero p ((headSpace Q).starProjection_apply_mem _),
        add_zero, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    _ = ⟪w, y-M v⟫_ℂ - ⟪w, v-M v⟫_ℂ := by rw [← inner_sub_right]; congr 1; abel
    _ = _ := by
      have h₁ : ⟪M w, y-M v⟫_ℂ = ⟪w, y-M v⟫_ℂ := by
        rw [Submodule.inner_starProjection_left_eq_right, he]
      have h₂ : ⟪w, v-M v⟫_ℂ = -⟪spill Q x, v-M v⟫_ℂ := by
        conv_lhs => rw [hw, inner_sub_left, hz, zero_sub]
      rw [h₁, h₂, sub_neg_eq_add]

theorem headGap_witness_bound (Q : ℕ) (x : Hilbert) {v : Hilbert} (hv : v ∈ headSpace Q) :
    let M := (cells Q).starProjection
    headGap Q x ≤ ‖M x - (headSpace Q).starProjection (M x)‖ * ‖M x - M v‖ +
      ‖spill Q x‖ * ‖v - M v‖ := by
  let M := (cells Q).starProjection
  let w := M x - (headSpace Q).starProjection (M x)
  have h := congrArg norm (headGap_witness_pair Q x hv)
  change ‖(headGap Q x : ℂ)‖ = ‖⟪M w, M x-M v⟫_ℂ + ⟪spill Q x, v-M v⟫_ℂ‖ at h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ headGap Q x from sq_nonneg _)] at h
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((cells Q).norm_starProjection_apply_le w) (norm_nonneg _))) (norm_inner_le_norm _ _))

/-- Below the distance to the closed space every sufficiently accurate
cell-mean witness incurs a positive fluctuation product, uniformly in the witness. -/
theorem eventual_witness_barrier (x : Hilbert) {r b : ℝ}
    (hb : b < ‖x - closedSpace.starProjection x‖ * (‖x - closedSpace.starProjection x‖ - r)) :
    ∀ᶠ Q : ℕ in atTop, ∀ v ∈ headSpace Q,
      ‖(cells Q).starProjection x - (cells Q).starProjection v‖ ≤ r →
        b < ‖spill Q x‖ * ‖v - (cells Q).starProjection v‖ := by
  let w (Q : ℕ) := (cells Q).starProjection x -
    (headSpace Q).starProjection ((cells Q).starProjection x)
  have hw : Tendsto (fun Q => ‖w Q‖) atTop (𝓝 ‖x - closedSpace.starProjection x‖) :=
    ((cells_tendsto x).sub (project_varying headSpace (cells_tendsto x) (head_tendsto x))).norm
  have ht := (headGap_tendsto x).sub (hw.mul_const r)
  have hh := ht.eventually (lt_mem_nhds (show b < ‖x - closedSpace.starProjection x‖^2 -
      ‖x - closedSpace.starProjection x‖ * r by linarith only [hb]))
  filter_upwards [hh] with Q hQ
  intro v hv he
  have h := headGap_witness_bound Q x hv
  have hm := mul_le_mul_of_nonneg_left he (norm_nonneg (w Q))
  change b < headGap Q x - ‖w Q‖ * r at hQ
  change headGap Q x ≤ ‖w Q‖ * _ + _ at h
  linarith only [hQ,h,hm]

/-- Any fixed positive fluctuation budget resolves the limiting distance:
all strictly smaller tolerances eventually fail, and all strictly larger
tolerances eventually have finite rational-grid witnesses. -/
theorem bounded_fluctuation_threshold (x : Hilbert) {B : ℝ} (hB : 0 < B) :
    (∀ r < ‖x - closedSpace.starProjection x‖, ∀ᶠ Q : ℕ in atTop, ∀ v ∈ headSpace Q,
      ‖v - (cells Q).starProjection v‖ ≤ B →
        r < ‖(cells Q).starProjection x - (cells Q).starProjection v‖) ∧
    (∀ r > ‖x - closedSpace.starProjection x‖, ∀ᶠ Q : ℕ in atTop, ∃ u ∈ grid Q,
      ‖clip Q u - (cells Q).starProjection (clip Q u)‖ < B ∧
        ‖(cells Q).starProjection x - (cells Q).starProjection (clip Q u)‖ < r) := by
  let p (Q : ℕ) := (headSpace Q).starProjection ((cells Q).starProjection x)
  have hp := project_varying headSpace (cells_tendsto x) (head_tendsto x)
  have hs : Tendsto (fun Q => ‖spill Q x‖) atTop (𝓝 0) := by
    simpa only [spill, sub_self, norm_zero] using (hp.sub (resolvent_tendsto x)).norm
  constructor
  · intro r hr
    by_cases hr0 : r < 0
    · exact Filter.Eventually.of_forall fun Q v _ _ => hr0.trans_le (norm_nonneg _)
    let d := ‖x - closedSpace.starProjection x‖
    have hd : 0 < d := (le_of_not_gt hr0).trans_lt hr
    have hb : 0 < d * (d-r) := mul_pos hd (sub_pos.mpr hr)
    let b := d*(d-r)/2
    have hsmall : Tendsto (fun Q => ‖spill Q x‖ * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using hs.mul_const B
    filter_upwards [eventual_witness_barrier x (r := r) (b := b) (half_lt_self hb),
      hsmall.eventually (gt_mem_nhds (half_pos hb))] with Q hQ hsmallQ
    intro v hv hcost
    by_contra! he
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hcost (norm_nonneg _)).trans hsmallQ.le))
      (hQ v hv he)
  · intro r hr
    have he := ((cells_tendsto x).sub (resolvent_tendsto x)).norm
    filter_upwards [hs.eventually (gt_mem_nhds hB), he.eventually (gt_mem_nhds hr)] with Q hq hq'
    let M := (cells Q).starProjection
    let U : Set Hilbert := {v | ‖v - M v‖ < B} ∩ {v | ‖M x - M v‖ < r}
    have hopen : IsOpen U := (isOpen_lt ((continuous_id.sub M.continuous).norm)
      continuous_const).inter (isOpen_lt ((continuous_const.sub M.continuous).norm) continuous_const)
    have hpU : p Q ∈ U := ⟨hq,hq'⟩
    have hc : p Q ∈ closure (((grid Q).map (clip Q) : Submodule ℂ Hilbert) : Set Hilbert) :=
      (headSpace Q).starProjection_apply_mem _
    obtain ⟨v,hvU,u,hu,rfl⟩ := (mem_closure_iff.mp hc) U hopen hpU
    exact ⟨u,hu,hvU⟩

/-- Cofinal approximation of the cell means with a fixed positive fluctuation
budget characterizes membership, using finite rational-grid trials. -/
theorem mem_closedSpace_iff_bounded_grid_means (x : Hilbert) {B : ℝ} (hB : 0 < B) :
    x ∈ closedSpace ↔ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ Q ≥ N, ∃ u ∈ grid Q,
      ‖clip Q u - (cells Q).starProjection (clip Q u)‖ < B ∧
      ‖(cells Q).starProjection x - (cells Q).starProjection (clip Q u)‖ < ε := by
  obtain ⟨lower,upper⟩ := bounded_fluctuation_threshold x hB
  constructor
  · intro hx ε hε N
    have h := upper ε (by simpa [Submodule.starProjection_eq_self_iff.mpr hx] using hε)
    obtain ⟨Q,hQ,hv⟩ := ((eventually_ge_atTop N).and h).exists
    exact ⟨Q,hQ,hv⟩
  · intro h
    apply Submodule.starProjection_eq_self_iff.mp
    by_contra hne
    let d := ‖x - closedSpace.starProjection x‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lower (d/2) (half_lt_self hd))
    obtain ⟨Q,hQ,u,hu,hb,he⟩ := h (d/2) (half_pos hd) N
    have hv : clip Q u ∈ headSpace Q := Submodule.le_topologicalClosure _ ⟨u,hu,rfl⟩
    exact (not_lt_of_ge (hN Q hQ _ hv hb.le).le) he

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid.headGap_witness_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms headGap_witness_pair

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid.headGap_witness_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms headGap_witness_bound

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid.eventual_witness_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventual_witness_barrier

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid.bounded_fluctuation_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bounded_fluctuation_threshold

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid.mem_closedSpace_iff_bounded_grid_means' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_closedSpace_iff_bounded_grid_means

end RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid
