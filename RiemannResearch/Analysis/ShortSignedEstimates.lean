/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicContourLoss
import RiemannResearch.Analysis.FredholmContourIntegration
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.OrdinateLagPhase
import RiemannResearch.Analysis.SineFredholmSurvival
import RiemannResearch.Analysis.GUEHermiteOrdinaryVoid
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.ShortBandFredholmContour
import RiemannResearch.Analysis.SineMarginalContour
import RiemannResearch.Analysis.SinePalmMarginal
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional signed contour estimates at and near zero

Source: the requested ShortSigned comparison. The exact losses distinguish
reconstruction and the arithmetic question. The first moment is sufficient
for all bounds on the left endpoints of the frequency intervals.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open PrimeCountingWindow SinePalmFirstGapContour OrdinateLagPhase DyadicFirstGapContour
open InfiniteDyadicPrimePath (count count_atTop)

/-- The residual at the upper boundary in the second integration. -/
def boundaryPhase (q R : ℝ) : ℂ := (sineFredholmVoid R : ℂ) * phase q R

theorem boundary_norm (q : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    ‖boundaryPhase q R‖ ≤ Real.exp (-R) := by
  have h := sineFredholmVoid_bounds hr
  rw [boundaryPhase,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg h.1]
  exact h.2

/-- Both identities keep signs and the endpoint, including the contribution
from gaps longer than the cutoff. -/
theorem signed_components {T R : ℝ} (ht : 1 < T) (hn : 0 < count T) (hr : 0 ≤ R)
    (q : ℝ) :
    (signedFredholmDifference T q R).re =
      q^2 * (voidTransform q R).re - cosLoss T q R - q * (boundaryPhase q R).im ∧
    (signedFredholmDifference T q R).im =
      q * (meanGap T - 1) + q^2 * (voidTransform q R).im -
        sinLoss T q R + q * (boundaryPhase q R).re := by
  rw [signedFredholmDifference_eq,fredholm_second q hr]
  simp only [boundaryPhase,pow_two,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,contour_re ht hn hr,
    contour_im ht hn hr]
  constructor <;> ring

/-- Uniform, with no gap-moment assumption beyond the exact empirical mean. -/
theorem signed_upper {T R q : ℝ} (ht : 1 < T) (hn : 0 < count T) (hr : 0 ≤ R)
    (hq : 0 ≤ q) :
    (signedFredholmDifference T q R).re + cosLoss T q R ≤
      q^2 + q * Real.exp (-R) ∧
    (signedFredholmDifference T q R).im + sinLoss T q R ≤
      q * (meanGap T - 1) + q^3 + q * Real.exp (-R) := by
  obtain ⟨he,hi⟩ := signed_components ht hn hr q
  have hv : (voidTransform q R).re ≤ 1 :=
    (Complex.re_le_norm _).trans (voidTransform_norm q hr)
  have hu : (voidTransform q R).im ≤ q := (le_abs_self _).trans
    ((voidTransform_im q hr).trans_eq (abs_of_nonneg hq))
  have hx : -(boundaryPhase q R).im ≤ Real.exp (-R) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (boundary_norm q hr))
  have hy := (Complex.re_le_norm _).trans (boundary_norm q hr)
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left hv (sq_nonneg q),
      mul_le_mul_of_nonneg_left hx hq]
  · linarith only [hi,mul_le_mul_of_nonneg_left hu (sq_nonneg q),
      mul_le_mul_of_nonneg_left hy hq]

theorem fixed_signed_upper {R : ℝ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q →
      (signedFredholmDifference T q (R T)).re ≤ q^2 + ε*q ∧
      (signedFredholmDifference T q (R T)).im ≤ q^3 + ε*q := by
  have hu : Tendsto (fun T => -R T) atTop atBot := by
    apply tendsto_atBot.mpr
    intro a
    filter_upwards [hR.eventually_ge_atTop (-a)] with T ht
    linarith only [ht]
  have hh := Real.tendsto_exp_atBot.comp hu
  filter_upwards [eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0,
    hR.eventually_ge_atTop 0,hh.eventually_lt_const (half_pos he),
    meanGap_tendsto_one.eventually_lt_const (lt_add_of_pos_right _ (half_pos he))]
    with T ht hn hr h1 h2 q hq
  change Real.exp (-R T) < ε/2 at h1
  obtain ⟨h3,h4⟩ := signed_upper ht hn hr hq
  constructor
  · linarith only [h3,cosLoss_nn T q (R T),
      mul_le_mul_of_nonneg_left (h1.le.trans (half_le_self he.le)) hq]
  · linarith only [h4,sinLoss_nn ht hq hr,mul_le_mul_of_nonneg_left h1.le hq,
      mul_le_mul_of_nonneg_left h2.le hq]

/-- Resolves the full signed comparison for any moving frequency tending
to zero. The convergence is uniform over all nonnegative cutoffs. -/
theorem shrinking_signed {q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    {R : ℝ → ℝ} (hr : ∀ᶠ T in atTop, 0 ≤ R T) :
    Tendsto (fun T => signedFredholmDifference T (q T) (R T)) atTop (𝓝 0) := by
  have hh := (hq.abs.mul meanGap_tendsto_one).add ((hq.abs.add hq.abs).add (hq.pow 2))
  simp only [abs_zero,zero_mul,zero_add,zero_pow (by norm_num : 2 ≠ 0)] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0,hr]
    with T ht hn hR
  have he : ‖boundaryPhase (q T) (R T)‖ ≤ 1 :=
    (boundary_norm _ hR).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR))
  have hx : ‖fredholmIntegral (q T) (R T) - 1‖ ≤ |q T| + |q T| + q T ^ 2 := by
    rw [fredholm_second _ hR, show ∀ a b c : ℂ, 1+a-b-c-1 = a-b-c by
      intros; ring]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · apply (norm_sub_le _ _).trans
      change ‖(q T : ℂ) * Complex.I‖ + ‖(q T : ℂ) * Complex.I * boundaryPhase (q T) (R T)‖ ≤ _
      rw [norm_mul _ (boundaryPhase _ _), norm_mul,Complex.norm_I,
        mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) he)
    · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) (voidTransform_norm _ hR)
  rw [signedFredholmDifference_eq,← sub_sub_sub_cancel_right _ _ (1:ℂ)]
  exact (norm_sub_le _ _).trans (add_le_add (contour_dist_one ht hn hR _) hx)

/-- The matching targets of the two nonnegative arithmetic losses. -/
def cosineTarget (q : ℝ) :=
  1 - (charFun (SinePalmGapBlockSieve.sineFirstGapLaw : Measure ℝ) q).re

def sineTarget (q : ℝ) :=
  q - (charFun (SinePalmGapBlockSieve.sineFirstGapLaw : Measure ℝ) q).im

theorem losses_iff {R : ℝ → ℝ} (hr : Tendsto R atTop atTop) (q : ℝ) :
    Tendsto (fun T => signedFredholmDifference T q (R T)) atTop (𝓝 0) ↔
      Tendsto (fun T => cosLoss T q (R T)) atTop (𝓝 (cosineTarget q)) ∧
      Tendsto (fun T => sinLoss T q (R T)) atTop (𝓝 (sineTarget q)) := by
  let L := charFun (SinePalmGapBlockSieve.sineFirstGapLaw : Measure ℝ) q
  have hc := canonical_tendsto q R hr
  have hd : ∀ᶠ T in atTop, (contourIntegral T q (R T)).re =
      1 - cosLoss T q (R T) ∧ (contourIntegral T q (R T)).im =
        q * meanGap T - sinLoss T q (R T) := by
    filter_upwards [eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0,
      hr.eventually_ge_atTop 0] with T hT hn hR
    exact ⟨contour_re hT hn hR q,contour_im hT hn hR q⟩
  simp_rw [signedFredholmDifference_eq]
  constructor
  · intro h
    have ha := h.add hc
    simp only [sub_add_cancel,zero_add] at ha
    have hre := (Complex.continuous_re.tendsto _).comp ha
    have him := (Complex.continuous_im.tendsto _).comp ha
    constructor
    · apply (hre.const_sub 1).congr'
      filter_upwards [hd] with T ht
      simp only [Function.comp_apply,ht.1,sub_sub_cancel]
    · have hi := (meanGap_tendsto_one.const_mul q).sub him
      rw [mul_one] at hi
      apply hi.congr'
      filter_upwards [hd] with T ht
      simp only [Function.comp_apply,ht.2,sub_sub_cancel]
  · rintro ⟨h₁,h₂⟩
    have hre : Tendsto (fun T => (contourIntegral T q (R T)).re) atTop (𝓝 L.re) := by
      have hu := h₁.const_sub 1
      simp only [cosineTarget,sub_sub_cancel] at hu
      exact hu.congr' (hd.mono fun _ ht => ht.1.symm)
    have him : Tendsto (fun T => (contourIntegral T q (R T)).im) atTop (𝓝 L.im) := by
      have hu := (meanGap_tendsto_one.const_mul q).sub h₂
      simp only [sineTarget,mul_one,sub_sub_cancel] at hu
      exact hu.congr' (hd.mono fun _ ht => ht.2.symm)
    have h := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul_const Complex.I)
    have hh : Tendsto (fun T => contourIntegral T q (R T)) atTop (𝓝 L) := by
      simpa only [Function.comp_apply,Complex.re_add_im] using h
    simpa only [L,sub_self] using hh.sub hc

/-- For any prescribed family of diverging cutoffs it suffices to identify
the two real losses at the positive rational frequencies in one band. -/
theorem short_iff_losses {B : ℝ} (hB : 0 < B) {R : ℚ → ℝ → ℝ}
    (hr : ∀ q, Tendsto (R q) atTop atTop) :
    ShortSigned B ↔ ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < B →
      Tendsto (fun T => cosLoss T (q:ℝ) (R q T)) atTop (𝓝 (cosineTarget q)) ∧
      Tendsto (fun T => sinLoss T (q:ℝ) (R q T)) atTop (𝓝 (sineTarget q)) := by
  constructor
  · intro h q _ _
    exact (losses_iff (hr q) q).mp ((canonical_iff_signed _ (hr q)).mp
      ((short_iff_sinePalm hB).mp h) _)
  · intro h q hq hq'
    exact ⟨R q,hr q,(losses_iff (hr q) q).mpr (h q hq hq')⟩

/-- Joint estimates at q and 2q. The two empirical terms left over after
cancellation are nonnegative, even for a finite cutoff. -/
theorem adjacent_upper {T q R : ℝ} (ht : 1 < T) (hn : 0 < count T)
    (hq : 0 ≤ q) (hr : 0 ≤ R) :
    4*(signedFredholmDifference T q R).re - (signedFredholmDifference T (2*q) R).re ≤
      12*q^4 + 6*q*Real.exp (-R) ∧
    8*(signedFredholmDifference T q R).im - (signedFredholmDifference T (2*q) R).im ≤
      6*q*(meanGap T - 1) + 24*q^5 + 10*q*Real.exp (-R) := by
  obtain ⟨a,b⟩ := signed_components ht hn hr q
  obtain ⟨c,d⟩ := signed_components ht hn hr (2*q)
  obtain ⟨h₁,h₂⟩ := void_contrasts hq hr
  have him (w : ℝ) := abs_le.mp ((Complex.abs_im_le_norm _).trans (boundary_norm w hr))
  have hre (w : ℝ) := abs_le.mp ((Complex.abs_re_le_norm _).trans (boundary_norm w hr))
  constructor
  · linarith only [a,c,mul_le_mul_of_nonneg_left h₁ (sq_nonneg q),
      quartic_loss_nn T q R,mul_le_mul_of_nonneg_left (him q).1 hq,
      mul_le_mul_of_nonneg_left (him (2*q)).2 hq]
  · linarith only [b,d,mul_le_mul_of_nonneg_left h₂ (sq_nonneg q),
      quintic_loss_nn ht hq hr,mul_le_mul_of_nonneg_left (hre q).2 hq,
      mul_le_mul_of_nonneg_left (hre (2*q)).1 hq]

theorem fixed_adjacent_upper {R : ℝ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q →
      4*(signedFredholmDifference T q (R T)).re -
        (signedFredholmDifference T (2*q) (R T)).re ≤ 12*q^4 + ε*q ∧
      8*(signedFredholmDifference T q (R T)).im -
        (signedFredholmDifference T (2*q) (R T)).im ≤ 24*q^5 + ε*q := by
  have hu : Tendsto (fun T => -R T) atTop atBot := by
    apply tendsto_atBot.mpr
    intro a
    filter_upwards [hR.eventually_ge_atTop (-a)] with T ht
    linarith only [ht]
  have hh := Real.tendsto_exp_atBot.comp hu
  have he' : 0 < ε/16 := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0,
    hR.eventually_ge_atTop 0,hh.eventually_lt_const he',
    meanGap_tendsto_one.eventually_lt_const (lt_add_of_pos_right _ he')]
    with T ht hn hr h1 h2 q hq
  change Real.exp (-R T) < ε/16 at h1
  obtain ⟨h3,h4⟩ := adjacent_upper ht hn hq hr
  constructor
  · linarith only [h3,mul_le_mul_of_nonneg_left h1.le hq,mul_nonneg he.le hq]
  · linarith only [h4,mul_le_mul_of_nonneg_left h1.le hq,mul_le_mul_of_nonneg_left h2.le hq]

/--
info: 'RiemannResearch.Analysis.HarmonicGap.adjacent_upper'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adjacent_upper

/--
info: 'RiemannResearch.Analysis.HarmonicGap.fixed_adjacent_upper'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_adjacent_upper

/--
info: 'RiemannResearch.Analysis.HarmonicGap.losses_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms losses_iff

/--
info: 'RiemannResearch.Analysis.HarmonicGap.short_iff_losses'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms short_iff_losses

/--
info: 'RiemannResearch.Analysis.HarmonicGap.signed_components'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_components

/--
info: 'RiemannResearch.Analysis.HarmonicGap.signed_upper'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_upper

/--
info: 'RiemannResearch.Analysis.HarmonicGap.fixed_signed_upper'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_signed_upper

/--
info: 'RiemannResearch.Analysis.HarmonicGap.shrinking_signed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shrinking_signed

end RiemannResearch.Analysis.HarmonicGap
