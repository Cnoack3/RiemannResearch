import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic

/-!
# Rigidity of entire functions from logarithmic derivatives

This is the analytic part of the Hilbert--Polya resolvent-trace criterion.
The identities are elementary consequences of the quotient rule, constancy
of functions with zero derivative, and analytic continuation. They do not
assert that any arithmetic trace identity has been established.
For the spectral determinant convention see F. Bornemann, On the numerical
evaluation of Fredholm determinants, Section 3, arXiv:0804.2543.
-/

namespace RiemannResearch.Analysis.LogDerivativeRigidity

open Filter Set
open scoped Topology

theorem quotient_hasDerivAt_zero {f g : ℂ → ℂ} {z df dg : ℂ}
    (hf : HasDerivAt f df z) (hg : HasDerivAt g dg z)
    (hg0 : g z ≠ 0) (hcross : df * g z = f z * dg) :
    HasDerivAt (fun w => f w / g w) 0 z := by
  convert hf.div hg hg0 using 1 <;> first | rfl | simp [hcross]

/-- Equal cross logarithmic derivatives make the quotient constant on any
open connected region on which the denominator is nonzero. -/
theorem quotient_eq_on_open {f g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ z ∈ U, g z ≠ 0)
    (hcross : ∀ z ∈ U, deriv f z * g z = f z * deriv g z)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    f x / g x = f y / g y := by
  have hq : DifferentiableOn ℂ (fun z => f z / g z) U := hf.div hg hne
  have hqd : EqOn (deriv (fun z => f z / g z)) 0 U := by
    intro z hz
    exact (quotient_hasDerivAt_zero
      (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      (hg.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      (hne z hz) (hcross z hz)).deriv
  exact hU.is_const_of_deriv_eq_zero hconn hq hqd hx hy

/-- A local nonvanishing comparison patch determines proportional entire functions. -/
theorem entire_proportional_of_cross_on_open {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hU : IsOpen U) (hconn : IsPreconnected U) {z₀ : ℂ} (h₀ : z₀ ∈ U)
    (hne : ∀ z ∈ U, g z ≠ 0)
    (hcross : ∀ z ∈ U, deriv f z * g z = f z * deriv g z) :
    f = fun z => (f z₀ / g z₀) * g z := by
  have hfd : DifferentiableOn ℂ f U := fun z _ =>
    (hf z (mem_univ z)).differentiableAt.differentiableWithinAt
  have hgd : DifferentiableOn ℂ g U := fun z _ =>
    (hg z (mem_univ z)).differentiableAt.differentiableWithinAt
  have he : f =ᶠ[𝓝 z₀] (fun z => (f z₀ / g z₀) * g z) := by
    filter_upwards [hU.mem_nhds h₀] with z hz
    exact (div_eq_iff (hne z hz)).mp
      (quotient_eq_on_open hU hconn hfd hgd hne hcross hz h₀)
  exact hf.eq_of_eventuallyEq (analyticOnNhd_const.mul hg) he

/-- Agreement of the cross logarithmic derivatives at an accumulation point,
together with one nonzero normalization, identifies the entire functions.
The comparison points may lie on a real interval or a discrete sequence. -/
theorem entire_eq_of_cross_frequently {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hzero : f 0 = g 0) (hgzero : g 0 ≠ 0)
    (hcross : ∃ᶠ z in 𝓝[≠] z₀, deriv f z * g z = f z * deriv g z) :
    f = g := by
  have hw : (fun z => deriv f z * g z) = (fun z => f z * deriv g z) :=
    (hf.deriv.mul hg).eq_of_frequently_eq (hf.mul hg.deriv) hcross
  have hn : {z : ℂ | g z ≠ 0} ∈ 𝓝 0 :=
    (hg 0 (mem_univ 0)).continuousAt.eventually_ne hgzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hprop := entire_proportional_of_cross_on_open hf hg
    Metric.isOpen_ball (convex_ball (0 : ℂ) ε).isPreconnected
    (Metric.mem_ball_self hε) (fun z hz => hball hz)
    (fun z _ => congrFun hw z)
  simpa only [hzero, div_self hgzero, one_mul] using hprop

/-- The same rigidity criterion in logarithmic-derivative form, retaining
nonvanishing at each comparison point as an explicit premise. -/
theorem entire_eq_of_logDeriv_frequently {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hzero : f 0 = g 0) (hgzero : g 0 ≠ 0)
    (hlog : ∃ᶠ z in 𝓝[≠] z₀,
      f z ≠ 0 ∧ g z ≠ 0 ∧ deriv f z / f z = deriv g z / g z) :
    f = g := by
  apply entire_eq_of_cross_frequently hf hg hzero hgzero
  exact hlog.mono fun z hz => by
    simpa only [mul_comm] using (div_eq_div_iff hz.1 hz.2.1).mp hz.2.2

end RiemannResearch.Analysis.LogDerivativeRigidity
