import RiemannResearch.RH.ParetoOrdinatePositiveShare
import RiemannResearch.RH.ParetoOrdinateCosineCompleteness
import RiemannResearch.RH.ParetoOrdinatePairError
import RiemannResearch.RH.ParetoOrdinateCenteredFluctuations
import RiemannResearch.RH.ParetoFirstSiteMobiusLoads
import RiemannResearch.RH.ParetoFirstSiteFourierGram
import RiemannResearch.RH.ExactHeadResidualTail
import RiemannResearch.RH.ParetoCompactHead
import RiemannResearch.RH.ParetoCompactCutoffLimits
import RiemannResearch.RH.ParetoMobiusHeadInterpolation
import RiemannResearch.RH.MobiusCoefficientStabilization
import RiemannResearch.RH.ParetoGibbsTailBasis
import RiemannResearch.RH.ParetoHilbertPhysical
import RiemannResearch.RH.ParetoWeights
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.Analysis.ExhaustiveProjectionWalk
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-rank bounds for the complete projected Pareto tail

Source: user-provided projected-tail problem on RH iff, 14 December 2026.
The split follows the projection geometry of NymanFoldedLeakage, now for
physical Pareto cutoffs and nested legal ranks. The tail is infinite.
No zero-density or RH assumption enters the estimates. The small-product
hypotheses at the end remain open.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis.ExhaustiveWalk

/-- Residual operator at legal rank r. -/
def rankResidual (r : ℕ) : ThresholdHilbert →L[ℝ] ThresholdHilbert :=
  (finiteSpace r)ᗮ.starProjection

theorem rankResidual_eq (r : ℕ) (x : ThresholdHilbert) :
    rankResidual r x = x - (finiteSpace r).starProjection x :=
  Submodule.starProjection_orthogonal_val _

theorem rankResidual_norm_le (r : ℕ) (x : ThresholdHilbert) :
    ‖rankResidual r x‖ ≤ ‖x‖ :=
  (finiteSpace r)ᗮ.norm_starProjection_apply_le x

/-- The head/shift split is exact for every vector. -/
theorem head_shift_split (N : ℕ) (x : ThresholdHilbert) :
    ‖compactHead N x‖^2 + ‖hilbertTailShift x N‖^2 = ‖x‖^2 := by
  rw [compactHead_norm_sq_eq_physical_sum, hilbertTailShift_norm_sq]
  simp only [hilbertGibbsPhysical_square]
  ring

theorem shift_norm_le (N : ℕ) (x : ThresholdHilbert) :
    ‖hilbertTailShift x N‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [head_shift_split N x, sq_nonneg ‖compactHead N x‖]

theorem shift_sub (N : ℕ) (x y : ThresholdHilbert) :
    hilbertTailShift (x-y) N = hilbertTailShift x N - hilbertTailShift y N := by
  ext i
  rfl

theorem shift_smul (N : ℕ) (b : ℝ) (x : ThresholdHilbert) :
    hilbertTailShift (b • x) N = b • hilbertTailShift x N := by
  ext i
  rfl

theorem rankResidual_drop {k r : ℕ} (h : k ≤ r) (x : ThresholdHilbert) :
    ‖rankResidual k x‖^2 = ‖rankResidual r x‖^2 +
      ‖rankResidual k x - rankResidual r x‖^2 := by
  rw [rankResidual_eq, rankResidual_eq, sub_sub_sub_cancel_left]
  exact nested_projection_energy _ _ (walkSpan_mono residueAtom id h) x

/-- Exact loss for subtracting any multiple of an earlier residual.
At b=1 this is the energy drop. At b=1/2 it is the reflection identity. -/
theorem projected_tail_centered {k r : ℕ} (h : k ≤ r)
    (x : ThresholdHilbert) (N : ℕ) (b : ℝ) :
    let u := rankResidual k x
    let v := rankResidual r x
    ‖hilbertTailShift v N - b • hilbertTailShift u N‖^2 +
        ‖compactHead N (v - b • u)‖^2 =
      (1-b)^2 * ‖v‖^2 + b^2 * (‖u‖^2 - ‖v‖^2) := by
  let u := rankResidual k x
  let v := rankResidual r x
  have hd : ‖u‖^2 = ‖v‖^2 + ‖u-v‖^2 := rankResidual_drop h x
  rw [norm_sub_sq_real, real_inner_comm v u] at hd
  have hi : inner ℝ v u = ‖v‖^2 := by linarith only [hd]
  change ‖hilbertTailShift v N - b • hilbertTailShift u N‖^2 +
      ‖compactHead N (v - b • u)‖^2 = (1-b)^2 * ‖v‖^2 + b^2 * (‖u‖^2 - ‖v‖^2)
  rw [← shift_smul, ← shift_sub, add_comm, head_shift_split, norm_sub_sq_real,
    inner_smul_right, hi, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The optimal scalar centering preserves the head loss; no division by
a potentially vanishing residual energy is required. -/
theorem projected_tail_determinant {k r : ℕ} (h : k ≤ r)
    (x : ThresholdHilbert) (N : ℕ) :
    let u := rankResidual k x
    let v := rankResidual r x
    let z := ‖u‖^2 • v - ‖v‖^2 • u
    ‖hilbertTailShift z N‖^2 + ‖compactHead N z‖^2 =
      ‖u‖^2 * ‖v‖^2 * (‖u‖^2 - ‖v‖^2) := by
  let u := rankResidual k x
  let v := rankResidual r x
  have hd : ‖u‖^2 = ‖v‖^2 + ‖u-v‖^2 := rankResidual_drop h x
  rw [norm_sub_sq_real, real_inner_comm v u] at hd
  have hi : inner ℝ v u = ‖v‖^2 := by linarith only [hd]
  change ‖hilbertTailShift (‖u‖^2 • v - ‖v‖^2 • u) N‖^2 +
      ‖compactHead N (‖u‖^2 • v - ‖v‖^2 • u)‖^2 =
      ‖u‖^2 * ‖v‖^2 * (‖u‖^2 - ‖v‖^2)
  rw [add_comm, head_shift_split, norm_sub_sq_real, real_inner_smul_left, inner_smul_right, hi]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem earlier_tail_sq_le (N k : ℕ) (x : ThresholdHilbert) :
    ‖hilbertTailShift ((finiteSpace k).starProjection x) N‖^2 ≤
      16 * ((k+1 : ℕ) : ℝ)^3 * ‖x‖^2 / ((N : ℝ)+1) := by
  let p := (finiteSpace k).starProjection x
  have he : ‖hilbertTailShift p N‖^2 = ‖p - compactHead N p‖^2 := by
    linarith only [head_shift_split N p, compactHead_pythagoras N p]
  rw [he]
  exact (finiteSpace_complete_tail_norm_sq_le_cubic k N p
    ((finiteSpace k).starProjection_apply_mem _)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((finiteSpace k).norm_starProjection_apply_le x) 2)
      (by positivity)) (by positivity))

/-- Tail norm after projection, with two freely chosen ranks. -/
theorem projected_tail_two_rank (k r : ℕ) (x : ThresholdHilbert) (N : ℕ) :
    ‖hilbertTailShift (rankResidual r x) N‖ ≤
      ‖hilbertTailShift (rankResidual k x) N‖ + ‖rankResidual k x - rankResidual r x‖ := by
  have e : rankResidual r x = rankResidual k x - (rankResidual k x - rankResidual r x) := by
    abel
  conv_lhs => rw [e, shift_sub]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (shift_norm_le _ _))

/-- A quantitative unconditional bound for every height. -/
theorem earlier_cosine_tail (N k : ℕ) (t : ℝ) :
    ‖hilbertTailShift (rankResidual k (cosineRow t)) N‖^2 ≤
      25 * ((k+1 : ℕ) : ℝ)^3 / ((N : ℝ)+1) := by
  let x := cosineRow t
  let p := (finiteSpace k).starProjection x
  let C := ((k+1 : ℕ) : ℝ)^3 / ((N : ℝ)+1)
  have hx : ‖hilbertTailShift x N‖^2 ≤ C := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (N:ℝ)+1)).mpr
    rw [mul_comm]
    have h1 : 1 ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact (tailAverage_cosine_le_one N t).trans (one_le_pow₀ h1)
  have hp : ‖hilbertTailShift p N‖^2 ≤ 16 * C := by
    apply (earlier_tail_sq_le N k x).trans
    have hn : ‖x‖^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (cosineRow_norm_le_one t) 2
    unfold C
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hn) (by positivity)
  rw [rankResidual_eq, shift_sub]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (hilbertTailShift x N)
    (hilbertTailShift p N)) 2
  change ‖hilbertTailShift x N - hilbertTailShift p N‖^2 ≤ _
  rw [mul_div_assoc]
  change _ ≤ 25 * C
  nlinarith only [h, hx, hp, sq_nonneg (4 * ‖hilbertTailShift x N‖ - ‖hilbertTailShift p N‖)]


/-- Projection of the dyadic Möbius error is exactly the finite residual. -/
theorem residual_mobius_error {N r : ℕ} (hr : 2 * N + 1 ≤ r) :
    rankResidual r (firstSiteMobiusError N) = finiteSiteResidual r := by
  have hm : firstSiteMobiusTrial N ∈ finiteSpace r :=
    walkSpan_mono residueAtom id hr (firstSiteMobiusTrial_mem N)
  have hz : rankResidual r (firstSiteMobiusTrial N) = 0 := by
    rw [rankResidual_eq, Submodule.starProjection_eq_self_iff.mpr hm, sub_self]
  rw [firstSiteMobiusError, map_sub, hz, sub_zero]
  rfl

theorem first_site_tail_pairing {N r : ℕ} (hr : 2 * N + 1 ≤ r) :
    inner ℝ (hilbertTailShift (finiteSiteResidual r) N)
      (hilbertTailShift (firstSiteMobiusError N) N) = ‖finiteSiteResidual r‖^2 := by
  have hq : (finiteSpace r)ᗮ.starProjection (finiteSiteResidual r) = finiteSiteResidual r :=
    Submodule.starProjection_eq_self_iff.mpr ((finiteSpace r)ᗮ.starProjection_apply_mem _)
  rw [hilbertTailShift_inner _ _ N (firstSiteMobiusError_head N), ← real_inner_self_eq_norm_sq]
  calc
    _ = inner ℝ ((finiteSpace r)ᗮ.starProjection (finiteSiteResidual r))
        (firstSiteMobiusError N) := by rw [hq]
    _ = _ := by
      rw [(finiteSpace r)ᗮ.inner_starProjection_left_eq_right]
      exact congrArg (inner ℝ (finiteSiteResidual r)) (residual_mobius_error hr)

/-- The full Cauchy remainder. No positivity of either factor is needed. -/
theorem first_site_tail_defect {N r : ℕ} (hr : 2 * N + 1 ≤ r) (b : ℝ) :
    ‖hilbertTailShift (firstSiteMobiusError N) N -
      b • hilbertTailShift (finiteSiteResidual r) N‖^2 =
      ‖firstSiteMobiusError N‖^2 - 2*b*‖finiteSiteResidual r‖^2 +
        b^2*‖hilbertTailShift (finiteSiteResidual r) N‖^2 := by
  have he : ‖hilbertTailShift (firstSiteMobiusError N) N‖^2 = ‖firstSiteMobiusError N‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using hilbertTailShift_inner
      (firstSiteMobiusError N) (firstSiteMobiusError N) N (firstSiteMobiusError_head N)
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, first_site_tail_pairing hr,
    he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The projected first atom and the residual have opposite physical tails. -/
theorem first_site_tail_eq {N : ℕ} (hN : 0 < N) (r : ℕ) :
    hilbertTailShift (finiteSiteResidual r) N =
      -hilbertTailShift ((finiteSpace r).starProjection (paretoPointHilbert 0)) N := by
  have hh : compactHead N (paretoPointHilbert 0) = paretoPointHilbert 0 := by
    apply compactHead_fixed_of_support
    intro j hj
    rw [hilbertSequence_paretoPoint, paretoPointSequence, if_neg (by omega)]
  have hz := head_shift_split N (paretoPointHilbert 0)
  rw [hh] at hz
  have he : hilbertTailShift (paretoPointHilbert 0) N = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [hz]
  rw [finiteSiteResidual, Submodule.starProjection_orthogonal_val, shift_sub, he, zero_sub]

/-- Unconditional first-site lower bound on the product in the RH test. -/
theorem first_site_tail_product {N r : ℕ} (hr : 2 * N + 1 ≤ r) :
    ‖finiteSiteResidual r‖^4 ≤
      ‖hilbertTailShift (finiteSiteResidual r) N‖^2 * ‖firstSiteMobiusError N‖^2 := by
  have h := hilbertTailShift_inner_sq_le (finiteSiteResidual r)
    (firstSiteMobiusError N) N (firstSiteMobiusError_head N)
  have hp := first_site_tail_pairing hr
  rw [hilbertTailShift_inner _ _ N (firstSiteMobiusError_head N)] at hp
  rw [hp, ← pow_mul] at h
  exact h

/-- The limiting first-site energy is below every finite one. -/
theorem first_site_limit_le (k : ℕ) :
    ‖firstSiteResidual‖^4 ≤ ‖finiteSiteResidual k‖^4 := by
  apply le_of_tendsto (finiteSiteResidual_tendsto.norm.pow 4)
  filter_upwards [eventually_ge_atTop k] with r hr
  have hd : ‖finiteSiteResidual k‖^2 = ‖finiteSiteResidual r‖^2 +
      ‖finiteSiteResidual k - finiteSiteResidual r‖^2 :=
    rankResidual_drop hr (paretoPointHilbert 0)
  have hm : ‖finiteSiteResidual r‖ ≤ ‖finiteSiteResidual k‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hd]; exact le_add_of_nonneg_right (sq_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) hm 4

/-- One test vector suffices. Both N and the admissible rank can be
chosen after the desired accuracy is specified. -/
theorem rh_iff_cofinal_first_tail_product :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N ≥ M, ∃ r ≥ 2 * N + 1,
      ‖hilbertTailShift ((finiteSpace r).starProjection (paretoPointHilbert 0)) N‖^2 *
        ‖firstSiteMobiusError N‖^2 < ε := by
  constructor
  · intro h ε hε M
    let N := M+1
    have ht := (finiteSiteResidual_tendsto.norm.pow 2).mul_const (‖firstSiteMobiusError N‖^2)
    rw [firstSiteResidual_zero_iff.mpr h, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul] at ht
    obtain ⟨r,hr,hs⟩ := ((eventually_ge_atTop (2 * N + 1)).and (ht.eventually_lt_const hε)).exists
    refine ⟨N, Nat.le_succ _, r, hr, ?_⟩
    have he := congrArg norm (first_site_tail_eq (show 0 < N by omega) r)
    rw [norm_neg] at he
    rw [← he]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (shift_norm_le N (finiteSiteResidual r)) 2) (sq_nonneg _)) hs
  · intro h
    by_contra hn
    have hd := pow_pos (norm_pos_iff.mpr (mt firstSiteResidual_zero_iff.mp hn)) 4
    obtain ⟨N,hN,r,hr,hs⟩ := h _ hd 1
    have hu := first_site_tail_product hr
    rw [first_site_tail_eq (by omega : 0 < N), norm_neg] at hu
    exact (not_lt_of_ge ((first_site_limit_le r).trans hu)) hs

/-- Unconditional comparison. The second term tends to zero at every
fixed earlier rank. The first retains the full unnormalized error cost. -/
theorem first_site_two_rank {N k r : ℕ} (hN : 0 < N) (h : k ≤ r) :
    ‖hilbertTailShift (finiteSiteResidual r) N‖^2 * ‖firstSiteMobiusError N‖^2 ≤
      2 * (‖finiteSiteResidual k‖^2 - ‖finiteSiteResidual r‖^2) * ‖firstSiteMobiusError N‖^2 +
      16 * ((k+1 : ℕ) : ℝ)^3 * firstSiteLoadBound N ^ 2 := by
  let e := paretoPointHilbert 0
  have he : ‖e‖^2 = 1/2 := by
    unfold e
    rw [← real_inner_self_eq_norm_sq, inner_paretoPoint]
    norm_num [paretoWeight]
  have hp := earlier_tail_sq_le N k e
  rw [he] at hp
  have hk : ‖hilbertTailShift (finiteSiteResidual k) N‖^2 ≤
      8 * ((k+1 : ℕ) : ℝ)^3 / ((N:ℝ)+1) := by
    rw [first_site_tail_eq hN, norm_neg]
    apply hp.trans_eq
    ring
  have hd : ‖finiteSiteResidual k‖^2 = ‖finiteSiteResidual r‖^2 +
      ‖finiteSiteResidual k - finiteSiteResidual r‖^2 := rankResidual_drop h e
  have ht : ‖hilbertTailShift (finiteSiteResidual r) N‖ ≤
      ‖hilbertTailShift (finiteSiteResidual k) N‖ + ‖finiteSiteResidual k - finiteSiteResidual r‖ :=
    projected_tail_two_rank k r e N
  have hb : ‖hilbertTailShift (finiteSiteResidual r) N‖^2 ≤
      2 * (‖finiteSiteResidual k‖^2 - ‖finiteSiteResidual r‖^2) +
      2 * (8 * ((k+1 : ℕ) : ℝ)^3 / ((N:ℝ)+1)) := by
    nlinarith only [hk, hd, pow_le_pow_left₀ (norm_nonneg _) ht 2,
      sq_nonneg (‖hilbertTailShift (finiteSiteResidual k) N‖ -
        ‖finiteSiteResidual k - finiteSiteResidual r‖)]
  apply (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖firstSiteMobiusError N‖)).trans_eq
  rw [firstSiteLoadBound, Real.sq_sqrt (by positivity)]
  ring

/-- Sufficient two-rank condition. The unresolved term is the rate of the
drop compared with the unnormalized Möbius energy. -/
theorem rh_of_cofinal_two_rank
    (hs : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N ≥ M, ∃ r ≥ 2 * N + 1, ∃ k ≤ r,
      2 * (‖finiteSiteResidual k‖^2 - ‖finiteSiteResidual r‖^2) * ‖firstSiteMobiusError N‖^2 +
        16 * ((k+1 : ℕ) : ℝ)^3 * firstSiteLoadBound N ^ 2 < ε) : RiemannHypothesis := by
  apply rh_iff_cofinal_first_tail_product.mpr
  intro ε hε M
  obtain ⟨N,hN,r,hr,k,hk,hb⟩ := hs ε hε (M+1)
  refine ⟨N, by omega, r, hr, ?_⟩
  have hu := first_site_two_rank (by omega : 0 < N) hk
  rw [first_site_tail_eq (by omega : 0 < N), norm_neg] at hu
  exact hu.trans_lt hb

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.projected_tail_determinant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projected_tail_determinant

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.first_site_tail_defect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_site_tail_defect

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_iff_cofinal_first_tail_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_iff_cofinal_first_tail_product

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.first_site_two_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_site_two_rank

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_of_cofinal_two_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_cofinal_two_rank

end RiemannResearch.RH.Pareto.OrdinateCosine
