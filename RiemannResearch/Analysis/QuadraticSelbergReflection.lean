/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Lean.Util.CollectAxioms

/-!
# Rigidity for an even exterior transform

Suppose a holomorphic function on a right half-plane crossing the
imaginary axis agrees to the right with an even function holomorphic
outside a disk. On the common strip the continuation must be even.
Reflection gives an entire function. Boundedness at infinity makes
the original function constant.
-/

noncomputable section
open Filter Set Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

theorem even_extension_constant {F G : ℂ → ℂ} {a B : ℝ} (ha : 0 < a)
    (hF : ∀ z : ℂ, -a < z.re → AnalyticAt ℂ F z)
    (hG : ∀ z : ℂ, B < ‖z‖ → AnalyticAt ℂ G z)
    (he : ∀ z : ℂ, G (-z) = G z)
    (heq : ∀ z : ℂ, 0 < z.re → F z = G z)
    (hb : ∀ z : ℂ, B < ‖z‖ → ‖G z‖ ≤ B)
    (x y : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) : F x = F y := by
  let U := {z : ℂ | -a < z.re ∧ B < z.im}
  let V := {z : ℂ | -a < z.re ∧ z.im < -B}
  let S := {z : ℂ | -a < z.re ∧ z.re < a}
  have hr : Convex ℝ {z : ℂ | -a < z.re} := convex_halfSpace_gt Complex.reLm.isLinear _
  have hu : IsPreconnected U :=
    (hr.inter (convex_halfSpace_gt Complex.imLm.isLinear B)).isPreconnected
  have hv : IsPreconnected V :=
    (hr.inter (convex_halfSpace_lt Complex.imLm.isLinear (-B))).isPreconnected
  have hs : IsPreconnected S :=
    (hr.inter (convex_halfSpace_lt Complex.reLm.isLinear a)).isPreconnected
  have hg : F =ᶠ[𝓝 (⟨1, B + 1⟩ : ℂ)] G := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (0 : ℝ) < (⟨1, B + 1⟩ : ℂ).re from zero_lt_one))] with z hz
    exact heq z hz
  have gu : EqOn F G U := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => hF z hz.1) _ hu (show (⟨1, B + 1⟩ : ℂ) ∈ U from
        ⟨by change -a < 1; linarith, by change B < B + 1; linarith⟩) hg
    exact fun z hz => hG z (hz.2.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z)))
  have gv : EqOn F G V := by
    have hg' : F =ᶠ[𝓝 (⟨1, -B - 1⟩ : ℂ)] G := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (show (0 : ℝ) < (⟨1, -B - 1⟩ : ℂ).re from zero_lt_one))] with z hz
      exact heq z hz
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => hF z hz.1) _ hv (show (⟨1, -B - 1⟩ : ℂ) ∈ V from
        ⟨by change -a < 1; linarith, by change -B - 1 < -B; linarith⟩) hg'
    intro z hz
    exact hG z ((show B < -z.im by linarith [hz.2]).trans_le
      ((neg_le_abs _).trans (Complex.abs_im_le_norm z)))
  have symm : EqOn F (fun z => F (-z)) S := by
    have hneg : AnalyticOnNhd ℂ (fun z => F (-z)) S := by
      intro z hz
      exact (hF (-z) (by rw [Complex.neg_re]; exact neg_lt_neg hz.2)).comp
        (analyticAt_id.neg)
    let w : ℂ := ⟨0, B + 1⟩
    have hw : w ∈ S := ⟨neg_neg_of_pos ha, ha⟩
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => hF z hz.1) hneg hs hw
    have hopen : IsOpen {z : ℂ | z ∈ S ∧ B < z.im} :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
          (isOpen_lt continuous_const Complex.continuous_im)
    filter_upwards [hopen.mem_nhds (show w ∈ {z : ℂ | z ∈ S ∧ B < z.im} from
      ⟨hw, by change B < B + 1; linarith⟩)] with z hz
    exact (gu ⟨hz.1.1, hz.2⟩).trans ((he z).symm.trans (gv (show -z ∈ V from
      ⟨neg_lt_neg hz.1.2, neg_lt_neg hz.2⟩)).symm)
  let H (z : ℂ) := if 0 ≤ z.re then F z else F (-z)
  have eqP (z : ℂ) (hz : -a < z.re) : H z = F z := by
    unfold H
    split
    · rfl
    · exact (symm (show z ∈ S from ⟨hz, by linarith⟩)).symm
  have hd : Differentiable ℂ H := by
    intro z
    by_cases hz : -a < z.re
    · apply (hF z hz).differentiableAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      exact eqP w hw
    · have hz' : z.re < 0 := by linarith
      have hdiff : DifferentiableAt ℂ (fun w => F (-w)) z :=
        (hF (-z) (by rw [Complex.neg_re]; linarith)).differentiableAt.comp z
          differentiableAt_id.neg
      apply hdiff.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz'] with w hw
      exact if_neg (not_le_of_gt hw)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) (B+1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have bound (z : ℂ) : ‖H z‖ ≤ max C B := by
    by_cases hz : ‖z‖ ≤ B + 1
    · exact (hC z (by simpa using hz)).trans (le_max_left _ _)
    have hbz : B < ‖z‖ := by linarith
    refine le_trans ?_ (le_max_right _ _)
    unfold H
    split
    next hp =>
      by_cases ht : 0 < z.re
      · rw [heq z ht]; exact hb z hbz
      have hz' : B < |z.im| := by
        have h0 : z.re = 0 := le_antisymm (le_of_not_gt ht) hp
        have hv' : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h0]
        simpa using (show B < ‖(z.im : ℂ) * Complex.I‖ from hv' ▸ hbz)
      rcases lt_abs.mp hz' with h|h
      · rw [gu (show z ∈ U from ⟨by linarith,h⟩)]; exact hb z hbz
      · rw [gv (show z ∈ V from ⟨by linarith,by linarith⟩)]; exact hb z hbz
    next hn =>
      rw [heq (-z) (by rw [Complex.neg_re]; linarith), he]
      exact hb z hbz
  have hbounded : Bornology.IsBounded (range H) := by
    apply (isBounded_closedBall (x := (0 : ℂ)) (r := max C B)).subset
    rintro _ ⟨z, rfl⟩
    simpa using bound z
  have hc := hd.apply_eq_apply_of_bounded hbounded x y
  rwa [eqP x (by linarith), eqP y (by linarith)] at hc

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.even_extension_constant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms even_extension_constant

end RiemannResearch.Analysis.QuadraticSelbergWindow
