import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact mass and Cauchy inequalities for all finite windows

Convolve a real sequence of length N with a length-H sequence of ones. All
N+H-1 output positions are retained, including the endpoint windows. The
mass and Cauchy identities hold for every N,H, including empty cases.

Only the quantitative cancellation of H assumes 0 < H and H <= N.
The covariance expansion is provided in FiniteWindowCovariance.
-/

open scoped BigOperators

namespace RiemannResearch.Analysis.FiniteWindowEnergy

def pairIndex {N H : ℕ} (p : Fin N × Fin H) : Fin (N + H - 1) :=
  ⟨p.1.val + p.2.val, by
    have hi := p.1.isLt
    have hj := p.2.isLt
    omega⟩

noncomputable def windowSum {N : ℕ} (a : Fin N → ℝ) (H : ℕ)
    (k : Fin (N + H - 1)) : ℝ :=
  ((Finset.univ : Finset (Fin N × Fin H)).filter
    (fun p => pairIndex p = k)).sum (fun p => a p.1)

noncomputable def windowEnergy {N : ℕ} (a : Fin N → ℝ) (H : ℕ) : ℝ :=
  ∑ k : Fin (N + H - 1), (windowSum a H k) ^ 2

theorem sum_windowSum {N : ℕ} (a : Fin N → ℝ) (H : ℕ) :
    (∑ k : Fin (N + H - 1), windowSum a H k) =
      (H : ℝ) * ∑ i : Fin N, a i := by
  classical
  calc
    (∑ k : Fin (N + H - 1), windowSum a H k) =
        ∑ p : Fin N × Fin H, a p.1 := by
      simpa only [windowSum] using
        (Finset.sum_fiberwise
          (Finset.univ : Finset (Fin N × Fin H))
          (pairIndex (N := N) (H := H))
          (fun p : Fin N × Fin H => a p.1))
    _ = ∑ i : Fin N, ∑ _j : Fin H, a i := by
      exact Fintype.sum_prod_type (fun p : Fin N × Fin H => a p.1)
    _ = (H : ℝ) * ∑ i : Fin N, a i := by
      simp [Finset.mul_sum, nsmul_eq_mul]

theorem windowEnergy_nonneg {N : ℕ} (a : Fin N → ℝ) (H : ℕ) :
    0 ≤ windowEnergy a H := by
  unfold windowEnergy
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_sq_le_windowEnergy {N : ℕ} (a : Fin N → ℝ) (H : ℕ) :
    (H : ℝ) ^ 2 * (∑ i : Fin N, a i) ^ 2 ≤
      ((N + H - 1 : ℕ) : ℝ) * windowEnergy a H := by
  have hc :
      (∑ k : Fin (N + H - 1), windowSum a H k) ^ 2 ≤
        ((N + H - 1 : ℕ) : ℝ) * windowEnergy a H := by
    simpa only [Finset.card_univ, Fintype.card_fin, windowEnergy] using
      (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin (N + H - 1))))
        (f := windowSum a H))
  simpa only [sum_windowSum, mul_pow] using hc

theorem mass_sq_le_of_windowEnergy_le {N H : ℕ}
    (a : Fin N → ℝ) (B : ℝ)
    (hH : 0 < H) (hHN : H ≤ N)
    (hV : windowEnergy a H ≤ (N : ℝ) * (H : ℝ) * B) :
    (H : ℝ) * (∑ i : Fin N, a i) ^ 2 ≤
      2 * (N : ℝ) ^ 2 * B := by
  have hHr : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hcardNat : N + H - 1 ≤ 2 * N := by omega
  have hcard : ((N + H - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast hcardNat
  have htwoN : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
  apply (mul_le_mul_iff_left₀ hHr).mp
  calc
    ((H : ℝ) * (∑ i : Fin N, a i) ^ 2) * (H : ℝ) =
        (H : ℝ) ^ 2 * (∑ i : Fin N, a i) ^ 2 := by ring
    _ ≤ ((N + H - 1 : ℕ) : ℝ) * windowEnergy a H :=
      mass_sq_le_windowEnergy a H
    _ ≤ (2 * (N : ℝ)) * windowEnergy a H :=
      mul_le_mul_of_nonneg_right hcard (windowEnergy_nonneg a H)
    _ ≤ (2 * (N : ℝ)) * ((N : ℝ) * (H : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hV htwoN
    _ = (2 * (N : ℝ) ^ 2 * B) * (H : ℝ) := by ring

end RiemannResearch.Analysis.FiniteWindowEnergy
