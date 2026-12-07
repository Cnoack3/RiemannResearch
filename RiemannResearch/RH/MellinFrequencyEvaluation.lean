import RiemannResearch.RH.MellinFrequencyRankGrowth
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Evaluation vectors of the finite legal Mellin kernel

The Hilbert space of physical vectors is real. The diagonal is the sum of
the squared norms of the two evaluation vectors on the same finite prefix.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.MellinFrequency
open CoefficientStabilization RiemannResearch.Analysis.FiniteHilbertGram

def evalVector (n : ℕ) (t : ℝ) (L : ℂ →L[ℝ] ℝ) : ThresholdHilbert :=
  ∑ i : Fin n, L (modeFeature i.val t) • residueMode i.val

private theorem mode_mem_prefix {n : ℕ} (i : Fin n) : residueMode i.val ∈ finiteSpace n := by
  rw [← residueMode_finiteSpace]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem evalVector_mem (n : ℕ) (t : ℝ) (L : ℂ →L[ℝ] ℝ) :
    evalVector n t L ∈ finiteSpace n :=
  (finiteSpace n).sum_mem fun i _ => (finiteSpace n).smul_mem _ (mode_mem_prefix i)

private theorem evalVector_mode (n : ℕ) (t : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Fin n) :
    inner ℝ (evalVector n t L) (residueMode i.val) = L (modeFeature i.val t) := by
  rw [real_inner_comm]
  have hv := residueMode_orthonormal.comp (fun j : Fin n => j.val) Fin.val_injective
  exact hv.inner_right_fintype (fun j => L (modeFeature j.val t)) i

theorem evalVector_apply (n : ℕ) (t : ℝ) (L : ℂ →L[ℝ] ℝ) (f : ThresholdHilbert)
    (hf : f ∈ finiteSpace n) :
    L (paretoMellin f (criticalPoint t)) = inner ℝ (evalVector n t L) f :=
  finite_eval_part L t (evalVector n t L) n (evalVector_mode n t L) f hf

theorem evalVector_norm_sq (n : ℕ) (t : ℝ) (L : ℂ →L[ℝ] ℝ) :
    ‖evalVector n t L‖ ^ 2 = ∑ i : Fin n, (L (modeFeature i.val t)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (evalVector n t L) (∑ i : Fin n, L (modeFeature i.val t) • residueMode i.val) = _
  simp only [inner_sum, real_inner_smul_right, evalVector_mode, pow_two]

theorem diagonal_eq_evalVector_norms (n : ℕ) (t : ℝ) :
    (kernel n t t).re =
      ‖evalVector n t Complex.reCLM‖ ^ 2 + ‖evalVector n t Complex.imCLM‖ ^ 2 := by
  rw [diagonal_eq_sum_norm_sq, evalVector_norm_sq, evalVector_norm_sq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖modeFeature i.val t‖ ^ 2 =
    (modeFeature i.val t).re ^ 2 + (modeFeature i.val t).im ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

end RiemannResearch.RH.Pareto.MellinFrequency
