import RiemannResearch.Analysis.OrdinateTailInterpolation
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Uniform Mellin approximation by arbitrarily high zeta ordinates

The annihilator of the sampled orbit annihilates its entire continuation.
The uniqueness input is OrdinateTailInterpolation.tail_unique.
-/

noncomputable section
open Zeta23
namespace RiemannResearch.Analysis.OrdinateRigidity

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def mellinPhase (f : C(X, ℝ)) (z : ℂ) : C(X, ℂ) :=
  NormedSpace.exp ((-Complex.I * z) • (⟨fun x => (f x : ℂ),
    Complex.continuous_ofReal.comp f.continuous⟩ : C(X, ℂ)))

lemma mellinPhase_apply (f : C(X, ℝ)) (z : ℂ) (x : X) :
    mellinPhase f z x = Complex.exp (-Complex.I * z * (f x : ℂ)) := by
  unfold mellinPhase
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x) (continuous_eval_const x) _

lemma mellinPhase_differentiable (f : C(X, ℝ)) :
    Differentiable ℂ (mellinPhase f) := by
  let g : C(X, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  exact (differentiable_exp_smul_const ℂ g).comp
    ((differentiable_const (-Complex.I)).mul differentiable_id)

lemma mellinPhase_bound (f : C(X, ℝ)) (z : ℂ) :
    ‖mellinPhase f z‖ ≤ Real.exp (‖f‖ * ‖z‖) := by
  refine ((mellinPhase f z).norm_le (Real.exp_pos _).le).mpr fun x => ?_
  rw [mellinPhase_apply]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)

/-- Even after an arbitrary cutoff, the closed complex span of the sampled
phases contains the phase at every complex frequency. -/
theorem mellinPhase_mem_tail (H : ℝ) (f : C(X, ℝ)) (z : ℂ) :
    mellinPhase f z ∈ (Submodule.span ℂ (Set.range fun ρ :
      {ρ : ℂ // IsNontrivialZero ρ ∧ 0 < ρ.im ∧ H < ρ.im} =>
      mellinPhase f (ρ.val.im : ℂ))).topologicalClosure := by
  let V := Submodule.span ℂ (Set.range fun ρ :
      {ρ : ℂ // IsNontrivialZero ρ ∧ 0 < ρ.im ∧ H < ρ.im} =>
      mellinPhase f (ρ.val.im : ℂ))
  let W := V.topologicalClosure
  change mellinPhase f z ∈ W
  by_contra hn
  have hc : Convex ℝ (W : Set C(X, ℂ)) := (W.restrictScalars ℝ).convex
  obtain ⟨L,c,hL,hc'⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    hc V.isClosed_topologicalClosure hn
  have hzero : ∀ y ∈ W, L y = 0 := by
    intro y hy
    by_contra hne
    have h := hL _ (W.smul_mem (L (mellinPhase f z) / L y) hy)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne] at h
    exact (lt_asymm hc' h)
  have hg (a : ℂ) : ‖L (mellinPhase f a)‖ ≤ max 1 ‖L‖ * Real.exp (‖f‖ * ‖a‖) :=
    (L.le_opNorm _).trans (mul_le_mul (le_max_right _ _) (mellinPhase_bound f a)
      (norm_nonneg _) (le_max_of_le_left zero_le_one))
  have hs (ρ : ℂ) (hρ : IsNontrivialZero ρ) (hp : 0 < ρ.im) (hH : H < ρ.im) :
      L (mellinPhase f ρ.im) = 0 :=
    hzero _ (V.le_topologicalClosure (Submodule.subset_span
      ⟨⟨ρ,hρ,hp,hH⟩,rfl⟩))
  have he := tail_unique H (fun a => L (mellinPhase f a))
    (L.differentiable.comp (mellinPhase_differentiable f)) (le_max_left _ _)
    (norm_nonneg _) hg hs z
  have h0 := hL 0 W.zero_mem
  rw [map_zero] at h0
  rw [he] at hc'
  exact lt_asymm hc' h0

end RiemannResearch.Analysis.OrdinateRigidity
