/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HarmonicEndpointJumps
import RiemannResearch.Analysis.HarmonicEdgeList
import RiemannResearch.Analysis.HarmonicCentralDiagonal
import RiemannResearch.Analysis.HarmonicCutoffTransfer
import RiemannResearch.Analysis.HarmonicDensityNumbers
import RiemannResearch.Analysis.CircleHarmonicLimits
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.HarmonicCover
import RiemannResearch.Analysis.ActualLewkoBellottiBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adaptive localization at the moving harmonic boundary

Source: the Compact Orbit endpoint problem and the layer-cake localization in
HarmonicEdgeList. The moving strip is chosen using the margin g itself.
This uses an outer count and a bounded boundary overshoot, both explicit
hypotheses, with the unconditional central exceptional-set estimate.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ENNReal NNReal
namespace RiemannResearch.Analysis.HorizontalCircle
open ActualZeroOrdinate ZeroOrdinate HorizontalEdge HorizontalBlocks HorizontalTransferDensity

/-- The boundary may be crossed by O(1/log T). -/
def BoundedBoundaryOvershoot : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ i : Copies T, -B ≤ boundaryDistance T i

theorem overshoot_of_outside (hv : BellottiKorobovVinogradovCount) :
    BoundedBoundaryOvershoot := by
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [outside_boundary hv,eventually_gt_atTop (1:ℝ)] with T hz ht i
  rw [neg_zero]
  exact mul_nonneg (Real.log_pos ht).le (sub_nonneg.mpr (hz i).le)

/-- A bounded overshoot costs at most a constant in the frequency margin. -/
theorem shifted_edge_bound {T b u g B : ℝ} (ht : 1 < T) (hw : width T < 1 / 4)
    (hb : 0 ≤ B) (hg : 0 ≤ g)
    (hz : ∀ i : Copies T, -B ≤ boundaryDistance T i)
    (hu : |u| ≤ HorizontalHarmonicCover.cutoff T g) :
    ‖edgeSum T b u‖ ≤ ((edgeList T b).card:ℝ) * Real.exp (-(g - 8*B)/2) := by
  have hl := Real.log_pos ht
  have ht' : 0 < T := zero_lt_one.trans ht
  let w := width T - B / Real.log T
  have hw' : w < 1/2 := by
    unfold w
    linarith only [hw,div_nonneg hb hl.le]
  have hx : |u| * (1 - 2 * width T) ≤ 2 * Real.log T - g :=
    (le_div_iff₀ (by linarith only [hw] : 0 < 1 - 2 * width T)).mp hu
  have hy : |u| ≤ 4 * Real.log T := by
    nlinarith only [hx, hg,mul_le_mul_of_nonneg_left hw.le (abs_nonneg u)]
  have hu' : |u| ≤ (2 * Real.log T - (g-8*B)) / (1-2*w) := by
    apply (le_div_iff₀ (by linarith only [hw'])).mpr
    have hh := mul_le_mul_of_nonneg_right hy (div_nonneg hb hl.le)
    rw [mul_assoc,mul_div_cancel₀ _ hl.ne'] at hh
    unfold w
    linarith only [hx,hh]
  rw [edgeSum,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht']
  apply (div_le_iff₀ ht').mpr
  refine (_root_.norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ edgeList T b, Real.exp (Real.log T) * Real.exp (-(g-8*B)/2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [atom_norm]
      have h := hz i
      unfold boundaryDistance at h
      have hd := (div_le_iff₀ hl).mpr (show -B ≤
        (radialCoordinate i.1.1 - width T) * Real.log T by rwa [mul_comm])
      rw [neg_div] at hd
      unfold radialCoordinate at hd
      exact edge_cosh_weight_le hw' hu' (abs_nonneg _) (by unfold w; linarith only [hd])
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Real.exp_log ht']; ring

/-- The outer count alone controls a strip cut to match the diverging margin. -/
theorem adaptive_edge_decay (ho : OuterCount) (hz : BoundedBoundaryOvershoot)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    ∃ b : ℝ → ℝ, (∀ᶠ T : ℝ in atTop, width T ≤ b T ∧ b T < 13 / 60) ∧
      Tendsto (fun T => Real.log T * (b T - width T)) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
        |u| ≤ HorizontalHarmonicCover.cutoff T (g T) → ‖edgeSum T (b T) u‖ < ε := by
  obtain ⟨C,hc,h⟩ := ho
  obtain ⟨B,hb,hd⟩ := hz
  let r := fun T => min (g T / 8) (Real.log T / 16)
  let b := fun T => width T + r T / Real.log T
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [hg.eventually_ge_atTop (8*x),
      Real.tendsto_log_atTop.eventually_ge_atTop (16*x)] with T hT hl
    exact le_min (by linarith) (by linarith)
  have hband : ∀ᶠ T : ℝ in atTop, width T ≤ b T ∧ b T < 13/60 := by
    filter_upwards [hr.eventually_ge_atTop 0,eventually_gt_atTop (1:ℝ),
      width_limit.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num)] with T hT ht hw
    have hl := Real.log_pos ht
    have hu : r T / Real.log T ≤ 1/16 :=
      (div_le_iff₀ hl).mpr ((min_le_right _ _).trans_eq (by ring))
    exact ⟨le_add_of_nonneg_right (div_nonneg hT hl.le),by unfold b; linarith⟩
  have heq : ∀ᶠ T : ℝ in atTop, r T = Real.log T * (b T - width T) := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    simp [b,mul_div_cancel₀ _ (Real.log_pos ht).ne']
  refine ⟨b,hband,hr.congr' heq,?_⟩
  have hv : Tendsto (fun T => C * Real.exp (4*B - g T/4)) atTop (𝓝 0) := by
    have hx : Tendsto (fun T => 4*B - g T/4) atTop atBot := by
      apply tendsto_atBot.mpr
      intro x
      filter_upwards [hg.eventually_ge_atTop (16*B-4*x)] with T hT
      linarith
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp hx).const_mul C
  intro ε hε
  filter_upwards [h,hd,hband,heq,hg.eventually_ge_atTop 0,hr.eventually_ge_atTop 0,
    hv.eventually_lt_const hε,eventually_gt_atTop (1:ℝ)] with T ht hz' hT he hgT hrT hs hp u hu
  have hl := Real.log_pos hp
  have hcard : ((edgeList T (b T)).card : ℝ) ≤ C * Real.exp (199/100 * r T) := by
    apply le_trans _ (ht (r T) hrT)
    rw [edgeList,← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : radialCoordinate i.1.1 ≤ b T
    · have hdist : boundaryDistance T i ≤ r T := by
        rw [he]
        exact mul_le_mul_of_nonneg_left (sub_le_sub hi le_rfl) hl.le
      rw [if_pos hi,if_pos ⟨hi.trans_lt hT.2,hdist⟩]
    rw [if_neg hi]
    split <;> norm_num
  refine (shifted_edge_bound hp (by linarith only [hT.1,hT.2]) hb hgT hz' hu).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans_lt (lt_of_le_of_lt ?_ hs)
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [show r T ≤ g T/8 from min_le_left _ _,hgT])) hc.le

theorem transfer_of_overshoot {α : ℝ} (ha : CoreLimit α)
    (ho : OuterCount) (hz : BoundedBoundaryOvershoot) : HarmonicTransfer α := by
  refine ⟨?_,fun _ hm => multiple_limit ha ho hm,thin_limit ha ho,endpoint_iff ha ho⟩
  intro g hg ε he
  obtain ⟨b,hb,hr,hd⟩ := adaptive_edge_decay ho hz g hg
  filter_upwards [localized_limit ha ho hb hr _ (half_pos he),hd _ (half_pos he),
    hg.eventually_ge_atTop 0,width_limit.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)]
    with T hT ht h0 hw k hk
  have hden : 0 < 1 - 2*(1-bellottiAbscissa T) := by unfold width at hw; linarith
  have hu : |freq α k| ≤ HorizontalHarmonicCover.cutoff T 0 :=
    hk.trans (div_le_div_of_nonneg_right (by linarith only [h0]) hden.le)
  have heq : correction T (freq α k) = residual b T (freq α k) +
      edgeSum T (b T) (freq α k) := (sub_add_cancel _ _).symm
  rw [heq]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hT k hu) (ht _ hk)).trans_eq (by ring))

/-- Full transfer and the endpoint dichotomy from two outer-strip hypotheses.
The central count is the unconditional Ingham bound. -/
theorem common_set_of_overshoot (ho : OuterCount) (hz : BoundedBoundaryOvershoot) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ ((731/1095:ℝ≥0):ℝ≥0∞) ∧
      ∀ α : ℝ, 0 < α → α ∉ E →
        HarmonicTransfer α ∧ NonzeroBand α (fun _ => 0) ordinate ∧
        (∀ g : ℝ → ℝ, Tendsto g atTop atTop → NonzeroBand α g landau) ∧
        NonzeroBand α (fun _ => 0) (fun T u => landau T u - edgeSum T (thin T) u) ∧
        (InBand α (fun _ => 0) correction ↔ BoundaryEscape) ∧
        ((∃ β : ℝ, 0 < β ∧ InBand β (fun _ => 0) correction) →
          InBand α (fun _ => 0) correction) := by
  obtain ⟨A,ha,hd,h⟩ := ingham_central_transfer
  obtain ⟨B,hb,h0,hb'⟩ := ordinate_exceptional_zero
  refine ⟨A ∪ B,union_subset ha hb,?_,?_⟩
  · rw [dimH_union,h0,max_eq_left (by simp)]
    exact hd
  intro α hα he
  have hx := h α hα (fun h' => he (Or.inl h'))
  have hy := hb' α hα (fun h' => he (Or.inr h'))
  have ht := transfer_of_overshoot hx ho hz
  have hi := endpoint_iff_escape hα hx ho
  refine ⟨ht,hy,moving_landau ht hy,landau_endpoint ht hy,hi,?_⟩
  rintro ⟨β,hβ,ht'⟩
  exact hi.mpr (escape_of_one_scale hβ ht')

/--
info: 'RiemannResearch.Analysis.HorizontalCircle.overshoot_of_outside'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms overshoot_of_outside

/--
info: 'RiemannResearch.Analysis.HorizontalCircle.shifted_edge_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shifted_edge_bound

/--
info: 'RiemannResearch.Analysis.HorizontalCircle.adaptive_edge_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_edge_decay

/--
info: 'RiemannResearch.Analysis.HorizontalCircle.transfer_of_overshoot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transfer_of_overshoot

/--
info: 'RiemannResearch.Analysis.HorizontalCircle.common_set_of_overshoot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms common_set_of_overshoot

end RiemannResearch.Analysis.HorizontalCircle
