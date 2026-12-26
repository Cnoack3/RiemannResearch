/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergMain
import RiemannResearch.Analysis.RectanglePoleSubtraction
import RiemannResearch.RH.RiemannHypothesisRightHalfStrip
import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.ResidueCalcOnRectangles
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The dyadic Selberg rectangle

This is the finite rectangle step in THEOREM_CATALOG_QUADRATIC_SELBERG_20261226.md.
The proof follows the subtraction argument in ActualZetaSquareMellinShift.
The pure second-order term has zero integral, while the first-order
coefficient gives the full main term including the Euler constant.
-/

noncomputable section
open Complex Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- Under RH the sole possible pole strictly to the right of the critical
line is at one. The apparent singularity of the weight there is removable. -/
theorem mellin_analytic (rh : RiemannHypothesis) (Y : ℝ) {s : ℂ}
    (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    AnalyticAt ℂ (fun z => deriv (deriv riemannZeta) z / riemannZeta z *
      (Complex.exp (z * Y) * dyadicWeight z)) s := by
  have hn : riemannZeta s ≠ 0 := by
    rcases lt_or_ge s.re 1 with h | h
    · exact RiemannResearch.RH.riemannHypothesis_iff_right_half_strip_zero_free.mp rh s hs h
    · exact riemannZeta_ne_zero_of_one_le_re h
  have hz := analyticOn_riemannZeta s h1
  have he : AnalyticAt ℂ (fun z : ℂ => Complex.exp (z * Y)) s :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall fun _ => by fun_prop)
  exact (hz.deriv.deriv.div hz hn).mul (he.mul (dyadicWeight_analytic s))

/-- A one-pole rectangle. The hypothesis on the analytic remainder is local
and imposes no auxiliary growth condition on the horizontal sides. -/
private theorem rectangle_second {F : ℂ → ℂ} {A B : ℂ}
    (han : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → AnalyticAt ℂ F s)
    (hpart : ∃ r : ℂ → ℂ, AnalyticAt ℂ r 1 ∧ ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      F s = A / (s - 1) ^ 2 + B / (s - 1) + r s)
    {a T : ℝ} (ha : 1 / 2 < a) (hb : a < 1) (ht : 0 < T) :
    RectangleIntegral' F ((a : ℂ) - T * I) ((2 : ℂ) + T * I) = B := by
  classical
  let z : ℂ := (a : ℂ) - T * I
  let w : ℂ := (2 : ℂ) + T * I
  let q : ℂ → ℂ := fun s => A / (s - 1) ^ 2
  let f : ℂ → ℂ := fun s => F s - q s
  have hre : z.re ≤ w.re := by simp [z, w]; linarith
  have him : z.im ≤ w.im := by simp [z, w]; linarith
  have hR {s : ℂ} (hs : s ∈ Rectangle z w) : 1 / 2 < s.re := by
    have h := ((mem_Rect hre him s).mp hs).1
    simp [z] at h
    linarith
  have h1in : Rectangle z w ∈ 𝓝 (1 : ℂ) := by
    rw [rectangle_mem_nhds_iff, uIoo_of_le hre, uIoo_of_le him]
    simp only [mem_reProdIm, mem_Ioo]
    constructor <;> constructor <;> simp [z, w] <;> linarith
  have hoff {s : ℂ} (hs : s ∈ Rectangle z w) (hne : s ≠ 1) : AnalyticAt ℂ f s :=
    (han s (hR hs) hne).sub
      (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
        (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
  obtain ⟨r, hr, hp⟩ := hpart
  have hlocal : f =ᶠ[𝓝[≠] (1 : ℂ)] fun s => B / (s - 1) + r s := by
    filter_upwards [hp] with s hs
    dsimp only [f, q]
    rw [hs]
    ring
  have hm : MeromorphicOn f (Rectangle z w) := by
    intro s hs
    by_cases h : s = 1
    · subst s
      have hfrac : MeromorphicAt (fun s : ℂ => B / (s - 1)) 1 :=
        (MeromorphicAt.const B 1).div (analyticAt_id.sub analyticAt_const).meromorphicAt
      exact (hfrac.add hr.meromorphicAt).congr hlocal.symm
    · exact (hoff hs h).meromorphicAt
  have hlim : Tendsto (fun s : ℂ => (s - 1) * f s) (𝓝[≠] 1) (𝓝 B) := by
    have hc : ContinuousAt (fun s : ℂ => B + (s - 1) * r s) 1 :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hr.continuousAt)
    have h : Tendsto (fun s : ℂ => B + (s - 1) * r s) (𝓝[≠] 1) (𝓝 B) := by
      simpa using hc.continuousWithinAt (s := ({1} : Set ℂ)ᶜ) |>.tendsto
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin, hlocal] with s hs hfs
    have hs1 : s ≠ 1 := hs
    rw [hfs, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs1)]
  have hrect : RectangleIntegral' f z w = B := by
    have h := Complex.rectangleIntegral'_eq_sum_of_residue_limits f hre him
      ({1} : Finset ℂ) (fun _ => B) hm
      (by simpa using h1in)
      (fun s hs hn => hoff hs (by simpa using hn))
      (by simpa using hlim)
    simpa using h
  have hn {s : ℂ} (hs : s ∈ RectangleBorder z w) : s ≠ 1 := by
    intro he
    exact not_mem_rectangleBorder_of_rectangle_mem_nhds h1in (he ▸ hs)
  have hc : ContinuousOn f (RectangleBorder z w) := fun _ hs =>
    (hoff (rectangleBorder_subset_rectangle z w hs) (hn hs)).continuousAt.continuousWithinAt
  have hq : ContinuousOn q (RectangleBorder z w) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun s hs => pow_ne_zero 2 (sub_ne_zero.mpr (hn hs)))
  have hadd := hc.rectangleBorder_integrable.add hq.rectangleBorder_integrable
  have heq : f + q = F := funext fun s => sub_add_cancel (F s) (q s)
  have hzero : RectangleIntegral q z w = 0 :=
    Complex.rectangleIntegral_div_sub_sq_eq_zero A 1
      (not_mem_rectangleBorder_of_rectangle_mem_nhds h1in)
  rw [heq, hzero, add_zero] at hadd
  change (1 / (2 * (Real.pi : ℂ) * I)) • RectangleIntegral F z w = _
  rw [hadd]
  exact hrect

/-- Exact normalized contour integral before passing to the infinite lines. -/
theorem rectangle (rh : RiemannHypothesis) (Y : ℝ) {a T : ℝ}
    (ha : 1 / 2 < a) (hb : a < 1) (ht : 0 < T) :
    RectangleIntegral' (fun s =>
      deriv (deriv riemannZeta) s / riemannZeta s * (Complex.exp (s * Y) * dyadicWeight s))
      ((a : ℂ) - T * Complex.I) ((2 : ℂ) + T * Complex.I) =
      2 * Complex.exp Y * (Real.log 2 : ℂ) *
        ((Y : ℂ) - Real.eulerMascheroniConstant + 3 * (Real.log 2 : ℂ) / 2 - 1) :=
  rectangle_second (fun _ => mellin_analytic rh Y) (dyadic_weighted_principal Y) ha hb ht

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.mellin_analytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mellin_analytic

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.rectangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rectangle

end RiemannResearch.Analysis.QuadraticSelbergWindow
