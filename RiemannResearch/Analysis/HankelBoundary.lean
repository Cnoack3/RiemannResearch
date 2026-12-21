import RiemannResearch.Analysis.HankelMultiplicity
import RiemannResearch.Analysis.ZetaVerticalCurvature
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# A boundary certificate for the Hankel inequality

Compare A ζ + B ζ' with 1. The constant case of Rouché follows directly
from maximum modulus. This avoids any assumption that zeros of an
approximant remain distinct in a limit. The certificate is local and
allows a different polynomial pair in each bounded region.
-/

noncomputable section
open Zeta23 LiCriterion
namespace RiemannResearch.Analysis.HankelWindow
open ActualZeroOrdinate

def residual (A B : Polynomial ℂ) (s : ℂ) : ℂ :=
  1 - (A.eval s * riemannZeta s + B.eval s * deriv riemannZeta s)

private theorem residual_diff (A B : Polynomial ℂ) {U : Set ℂ}
    (hp : (1 : ℂ) ∉ closure U) : DiffContOnCl ℂ (residual A B) U := by
  have hd : DifferentiableOn ℂ (residual A B) (closure U) := by
    intro z hz
    have h := analyticAt_riemannZeta (show z ≠ 1 by rintro rfl; exact hp hz)
    have ha : DifferentiableAt ℂ (fun w => A.eval w) z := A.differentiableAt
    have hb : DifferentiableAt ℂ (fun w => B.eval w) z := B.differentiableAt
    exact (differentiableAt_const (1 : ℂ) |>.sub
      ((ha.mul h.differentiableAt).add (hb.mul h.deriv.differentiableAt))).differentiableWithinAt
  exact ⟨hd.mono subset_closure, hd.continuousOn⟩

/-- Every interior multiple zero forces a witness on the boundary,
independently of the proposed Bézout polynomials. -/
theorem frontier_obstruction {U : Set ℂ} (hb : Bornology.IsBounded U)
    (hp : (1 : ℂ) ∉ closure U) {z : ℂ} (hz : z ∈ closure U)
    (hzero : riemannZeta z = 0) (hm : zeroMult z ≠ 1)
    (A B : Polynomial ℂ) : ∃ w ∈ frontier U, 1 ≤ ‖residual A B w‖ := by
  have hne : z ≠ 1 := by rintro rfl; exact hp hz
  have hd : deriv riemannZeta z = 0 := by
    by_contra hn
    exact hm ((ZeroCurvature.multiplicity_one hne hzero).mpr hn)
  have hu : U.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,closure_empty] at hz
    exact hz
  obtain ⟨w,hw,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hu (residual_diff A B hp)
  refine ⟨w,hw,?_⟩
  have h : ‖residual A B z‖ ≤ ‖residual A B w‖ := hmax hz
  simpa [residual,hzero,hd] using h

def certified (z : ℂ) : Prop :=
  ∃ (U : Set ℂ) (A B : Polynomial ℂ), Bornology.IsBounded U ∧ (1 : ℂ) ∉ closure U ∧
    z ∈ closure U ∧ ∀ w ∈ frontier U, ‖residual A B w‖ < 1

theorem certified_simple {z : ℂ} (h : certified z) (hz : riemannZeta z = 0) :
    zeroMult z = 1 := by
  obtain ⟨U,A,B,hb,hp,hu,hf⟩ := h
  by_contra hm
  obtain ⟨w,hw,h⟩ := frontier_obstruction hb hp hu hz hm A B
  exact (hf w hw).not_ge h

/-- A collection of certified regions covering the vertical segment suffices. -/
theorem boundary_test (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ z : ℂ, z.re = 1/2 → 0 < z.im → z.im ≤ T → certified z) :
    test moment T := by
  apply (test_iff rh hT).mpr
  apply (saturated_iff rh hT).mpr
  intro z hz
  obtain ⟨ha,hy,hu⟩ := mem_cutoff.mp hz
  exact certified_simple (h z (RH_implies_on_line rh ha) hy hu) ha.1

/-- A single contour enclosing the whole segment, with a certified
error for both an approximant and its derivative. -/
theorem boundary_approx (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T)
    {U : Set ℂ} (hb : Bornology.IsBounded U) (hp : (1 : ℂ) ∉ closure U)
    (hc : ∀ z : ℂ, z.re = 1/2 → 0 < z.im → z.im ≤ T → z ∈ closure U)
    (A B : Polynomial ℂ) (f g : ℂ → ℂ) (e d : ℂ → ℝ)
    (hf : ∀ s ∈ frontier U, ‖f s - riemannZeta s‖ ≤ e s)
    (hg : ∀ s ∈ frontier U, ‖g s - deriv riemannZeta s‖ ≤ d s)
    (hm : ∀ s ∈ frontier U, ‖1 - (A.eval s * f s + B.eval s * g s)‖ +
      ‖A.eval s‖ * e s + ‖B.eval s‖ * d s < 1) :
    test moment T := by
  apply boundary_test rh hT
  intro z hz hy hu
  refine ⟨U,A,B,hb,hp,hc z hz hy hu,?_⟩
  intro s hs
  have he : residual A B s =
      (1 - (A.eval s * f s + B.eval s * g s)) + A.eval s * (f s - riemannZeta s) +
      B.eval s * (g s - deriv riemannZeta s) := by unfold residual; ring
  rw [he]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) ?_
  rw [norm_mul,norm_mul]
  exact lt_of_le_of_lt (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf s hs) (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left (hg s hs) (norm_nonneg _))) (hm s hs)

/-- info: 'RiemannResearch.Analysis.HankelWindow.frontier_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontier_obstruction

/-- info: 'RiemannResearch.Analysis.HankelWindow.boundary_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_approx

end RiemannResearch.Analysis.HankelWindow
