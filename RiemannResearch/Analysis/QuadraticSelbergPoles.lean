/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.Statement.Seam
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Local terms of the second von Mangoldt series

For the Mellin calculation in THEOREM_CATALOG_QUADRATIC_SELBERG_20261226.md
we differentiate the local logarithmic derivative and keep the analytic
numerator of the entire remaining simple pole. The factorization at zeros
follows the argument in ReciprocalLogDerivOrder.zeta_logDeriv_residue.
At one we use Mathlib's entire factor riemannZeta₁.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private theorem second_of_first {a c : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f a)
    (h : ∀ᶠ s in 𝓝[≠] a, s ≠ 1 ∧ riemannZeta s ≠ 0 ∧
      deriv riemannZeta s / riemannZeta s = c / (s - a) + f s) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = 2 * c * f a ∧
      ∀ᶠ s in 𝓝[≠] a, deriv (deriv riemannZeta) s / riemannZeta s =
        c * (c - 1) / (s - a) ^ 2 + g s / (s - a) := by
  let g (s : ℂ) := 2 * c * f s + (s - a) * (deriv f s + (f s) ^ 2)
  have hg : AnalyticAt ℂ g a :=
    (analyticAt_const.mul hf).add ((analyticAt_id.sub analyticAt_const).mul
      (hf.deriv.add (hf.pow 2)))
  refine ⟨g, hg, by simp [g], ?_⟩
  filter_upwards [self_mem_nhdsWithin, h,
    mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp h).eventually_nhds,
    mem_nhdsWithin_of_mem_nhds hf.eventually_analyticAt] with s hs hh hn hfs
  have hsa : s ≠ a := hs
  have hsub : s - a ≠ 0 := sub_ne_zero.mpr hsa
  have he : (fun u => deriv riemannZeta u / riemannZeta u) =ᶠ[𝓝 s]
      (fun u => c / (u - a) + f u) := by
    filter_upwards [hn, compl_singleton_mem_nhds hsa] with u hu hua
    exact (hu hua).2.2
  have hz := riemannZeta_analyticOnNhd_compl_one s hh.1
  have hl : HasDerivAt (fun u => deriv riemannZeta u / riemannZeta u)
      ((deriv (deriv riemannZeta) s * riemannZeta s -
        deriv riemannZeta s * deriv riemannZeta s) / riemannZeta s ^ 2) s :=
    hz.deriv.differentiableAt.hasDerivAt.div hz.differentiableAt.hasDerivAt hh.2.1
  have hr : HasDerivAt (fun u => c / (u - a) + f u)
      ((0 * (s - a) - c * 1) / (s - a) ^ 2 + deriv f s) s :=
    ((hasDerivAt_const s c).div ((hasDerivAt_id s).sub_const a) hsub).add
      hfs.differentiableAt.hasDerivAt
  calc
    _ = deriv (fun u => deriv riemannZeta u / riemannZeta u) s +
        (deriv riemannZeta s / riemannZeta s) ^ 2 := by
      rw [hl.deriv]
      field_simp [hh.2.1]
      ring
    _ = _ := by
      rw [he.deriv_eq, hr.deriv, hh.2.2]
      dsimp only [g]
      field_simp
      ring

/-- The second logarithmic quotient at any nontrivial zero, with no RH,
separation, or simplicity assumption. -/
theorem second_at_zero {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, deriv (deriv riemannZeta) s / riemannZeta s =
        (zeroMult ρ : ℂ) * ((zeroMult ρ : ℂ) - 1) / (s - ρ) ^ 2 + g s / (s - ρ) := by
  let m := zeroMult ρ
  have hone : ρ ≠ 1 := hz.not_trivial.2
  have ha := riemannZeta_analyticOnNhd_compl_one ρ hone
  obtain ⟨v, hv, hv₀, he⟩ :=
    ha.analyticOrderAt_ne_top.mp (analyticOrderAt_riemannZeta_ne_top hone)
  have hfactor : riemannZeta =ᶠ[𝓝 ρ] (fun s => (s - ρ) ^ m * v s) := he
  have hf : AnalyticAt ℂ (logDeriv v) ρ := hv.deriv.div hv hv₀
  have h : ∀ᶠ s in 𝓝[≠] ρ, s ≠ 1 ∧ riemannZeta s ≠ 0 ∧
      deriv riemannZeta s / riemannZeta s = (m : ℂ) / (s - ρ) + logDeriv v s := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hone),
      mem_nhdsWithin_of_mem_nhds hfactor.eventually_nhds,
      mem_nhdsWithin_of_mem_nhds (hv.continuousAt.eventually_ne hv₀),
      mem_nhdsWithin_of_mem_nhds hv.eventually_analyticAt] with s hs hs1 hfs hvs hvas
    have hsr : s - ρ ≠ 0 := sub_ne_zero.mpr hs
    have hh : riemannZeta =ᶠ[𝓝 s] (fun u => (u - ρ) ^ m * v u) := hfs
    refine ⟨hs1, ?_, ?_⟩
    · rw [hh.self_of_nhds]
      exact mul_ne_zero (pow_ne_zero _ hsr) hvs
    have hw : logDeriv (fun u : ℂ => (u - ρ) ^ m) s = (m : ℂ) / (s - ρ) := by
      rw [show (fun u : ℂ => (u - ρ) ^ m) = (fun u : ℂ => u ^ m) ∘
        (fun u => u - ρ) from rfl, logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
      simp
    rw [hh.deriv_eq, hh.self_of_nhds, ← logDeriv_apply, logDeriv_mul
      (f := fun u : ℂ => (u - ρ) ^ m) (g := v) s (pow_ne_zero _ hsr)
      hvs (by fun_prop) hvas.differentiableAt, hw]
  obtain ⟨g, hg, _, hrest⟩ := second_of_first hf h
  exact ⟨g, hg, hrest⟩

/-- At one the coefficients of orders −2 and −1 are 2 and −2γ respectively. -/
theorem second_at_one :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 = -2 * (Real.eulerMascheroniConstant : ℂ) ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ), deriv (deriv riemannZeta) s / riemannZeta s =
        2 / (s - 1) ^ 2 + g s / (s - 1) := by
  have hv : AnalyticAt ℂ riemannZeta₁ 1 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall differentiable_riemannZeta₁)
  have hf : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 := hv.deriv.div hv (by simp)
  have h : ∀ᶠ s in 𝓝[≠] (1 : ℂ), s ≠ 1 ∧ riemannZeta s ≠ 0 ∧
      deriv riemannZeta s / riemannZeta s = -1 / (s - 1) + logDeriv riemannZeta₁ s := by
    filter_upwards [self_mem_nhdsWithin, log_deriv_riemannZeta_eq_neg_inv_sub_add,
      mem_nhdsWithin_of_mem_nhds riemannZeta_eventually_ne_zero_nhds_one] with s hs he hn
    exact ⟨hs, hn, by simpa only [logDeriv_apply, neg_div, one_div] using he⟩
  obtain ⟨g, hg, hg1, hrest⟩ := second_of_first hf h
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hg1, logDeriv_apply, deriv_riemannZeta₁_one, riemannZeta₁_one]
    ring
  · norm_num at hrest
    exact hrest

private theorem analytic_dslope {a : ℂ} {w : ℂ → ℂ} (hw : AnalyticAt ℂ w a) :
    AnalyticAt ℂ (dslope w a) a := by
  obtain ⟨U, hu, hopen, ha⟩ := mem_nhds_iff.mp hw.eventually_analyticAt
  have hd : DifferentiableOn ℂ w U := fun z hz =>
    (show AnalyticAt ℂ w z from hu hz).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (hopen.mem_nhds ha)).mpr hd).analyticOnNhd hopen a ha

private theorem weighted_principal {a c : ℂ} {g w : ℂ → ℂ} (hw : AnalyticAt ℂ w a)
    (hg : AnalyticAt ℂ g a)
    (he : ∀ᶠ s in 𝓝[≠] a, deriv (deriv riemannZeta) s / riemannZeta s =
        c / (s - a) ^ 2 + g s / (s - a)) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧
      ∀ᶠ s in 𝓝[≠] a, deriv (deriv riemannZeta) s / riemannZeta s * w s =
        c * w a / (s - a) ^ 2 + (c * deriv w a + g a * w a) / (s - a) + r s := by
  let u (s : ℂ) := c * dslope w a s + g s * w s
  have hu : AnalyticAt ℂ u a :=
    (analyticAt_const.mul (analytic_dslope hw)).add (hg.mul hw)
  refine ⟨dslope u a, analytic_dslope hu, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he] with s hs h
  have hsa : s ≠ a := hs
  have hsub := sub_ne_zero.mpr hsa
  rw [h, dslope_of_ne _ hsa, slope_def_field]
  dsimp only [u]
  rw [dslope_of_ne _ hsa, slope_def_field, dslope_same]
  field_simp
  ring

/-- With any analytic weight, the double pole comes solely from non-simple zeros.
The unspecified residue may depend on the individual root. -/
theorem weighted_second_at_zero {ρ : ℂ} (hz : IsNontrivialZero ρ)
    {w : ℂ → ℂ} (hw : AnalyticAt ℂ w ρ) :
    ∃ (b : ℂ) (r : ℂ → ℂ), AnalyticAt ℂ r ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, deriv (deriv riemannZeta) s / riemannZeta s * w s =
        (zeroMult ρ : ℂ) * ((zeroMult ρ : ℂ) - 1) * w ρ / (s - ρ) ^ 2 +
          b / (s - ρ) + r s := by
  obtain ⟨g, hg, he⟩ := second_at_zero hz
  exact ⟨_, weighted_principal hw hg he⟩

/-- The exact weighted principal part at one, including the residue. -/
theorem weighted_second_at_one {w : ℂ → ℂ} (hw : AnalyticAt ℂ w 1) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 1 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ), deriv (deriv riemannZeta) s / riemannZeta s * w s =
        2 * w 1 / (s - 1) ^ 2 +
          (2 * deriv w 1 - 2 * (Real.eulerMascheroniConstant : ℂ) * w 1) / (s - 1) + r s := by
  obtain ⟨g, hg, hg1, he⟩ := second_at_one
  simpa only [hg1, neg_mul, sub_eq_add_neg] using weighted_principal hw hg he

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.second_at_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_at_zero

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.second_at_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_at_one

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.weighted_second_at_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_second_at_zero

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.weighted_second_at_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_second_at_one

end RiemannResearch.Analysis.QuadraticSelbergWindow
