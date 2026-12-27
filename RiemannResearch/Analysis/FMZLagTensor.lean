import RiemannResearch.Analysis.FMZSievedLagRecovery
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A tensor trace for the actual FMZ lag

Each occurrence has its own coordinate. The tensor trace uses both spectral
times log n and log (n+2). The final matrix over any field is the shift by
two cut down to prime endpoints, with zero boundary.
-/

noncomputable section
open Filter Finset MeasureTheory Zeta23
open scoped Topology Kronecker
namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling ActualZeroOrdinate ZeroOrdinate
local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

def mode (T : ℝ) (n : ℕ) : Matrix (Copies T) (Copies T) ℝ :=
  Matrix.diagonal fun i =>
    mask n * (-(2 * Real.pi) * Real.exp (Real.log n / 2) *
      (phase (Real.log n) i.1.val.im).re / (T * Real.log n))

theorem mode_trace (T : ℝ) (n : ℕ) :
    (mode T n).trace = FMZBands.reading T n := by
  classical
  have h : ∑ i : Copies T, (phase (Real.log n) i.1.val.im).re =
      (ordinateSum T (Real.log n)).re := by
    simp [Copies, Fintype.sum_sigma, ordinateSum, ActualZeroOrdinate.sum,
      Complex.re_sum, ← Finset.sum_attach (cutoff T) (fun ρ =>
        (zeroMult ρ : ℝ) * (phase (Real.log n) ρ.im).re)]
  rw [mode, Matrix.trace_diagonal, FMZBands.reading, spectralScore, ← h]
  simp only [Finset.mul_sum, Finset.sum_div]

def lagTensor (T : ℝ) (I : Finset ℕ) :
    Matrix (Copies T × Copies T) (Copies T × Copies T) ℝ :=
  ∑ n ∈ I, mode T n ⊗ₖ mode T (n + 2)

theorem fmz_lag_eq_tensor_trace (T : ℝ) (I : Finset ℕ) :
    (lagTensor T I).trace = pairMoment (FMZBands.reading T) I := by
  simp only [lagTensor, Matrix.trace_sum, Matrix.trace_kronecker, mode_trace, pairMoment]

def prefixTensorTrace (X : ℕ) : ℝ :=
  (lagTensor ((X : ℝ) ^ 2) (fullPrefixStarts X)).trace

theorem tensor_square_recovery (rh : RiemannHypothesis) :
    Tendsto (fun X : ℕ => prefixTensorTrace X - (twinCount (fullPrefixStarts X) : ℝ))
      atTop (𝓝 0) := by
  simpa only [prefixTensorTrace, fmz_lag_eq_tensor_trace] using full_prefix_square_recovery rh

theorem balanced_lag_tensor_recovery (rh : RiemannHypothesis)
    (D : ℕ → ℝ) (K : ℕ → ℕ)
    (w : (X : ℕ) → AddCircle (1 : ℝ) → Fin (K X) → Fin (K X) → ℝ)
    (hwidth : Tendsto
      (fun X : ℕ => (X : ℝ) * Real.sqrt X * Real.log X / D X) atTop (𝓝 0))
    (hheight : ∀ᶠ X : ℕ in atTop,
      1 < D X ∧ 0 < K X ∧ (K X : ℝ) * D X = (X : ℝ) ^ 2)
    (hbalanced : ∀ X x, Balanced (fun _ : Fin (K X) => (K X : ℝ)⁻¹) (w X x))
    (hint : ∀ X, Integrable
      (fun x => fourier (-2) x * (bandField X (D X) (K X) (w X) x : ℂ)) μ) :
    Tendsto (fun X : ℕ => bandLagTwo X (D X) (K X) (w X) -
      (prefixTensorTrace X : ℂ)) atTop (𝓝 0) := by
  have hp := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (tensor_square_recovery rh)
  simpa only [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_zero,
    sub_sub_sub_cancel_right, sub_zero] using
      (balanced_lag_square_recovery rh D K w hwidth hheight hbalanced hint).sub hp

def starts (X : ℕ) := (fullPrefixStarts X).filter fun n => n.Prime ∧ (n+2).Prime

def src (X : ℕ) (i : ↥(starts X)) : Fin (X+1) :=
  ⟨i.val, by
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1
    omega⟩

def dst (X : ℕ) (i : ↥(starts X)) : Fin (X+1) :=
  ⟨i.val + 2, by
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1
    omega⟩

variable (𝕜 : Type) [Field 𝕜]

def insertAt {α β : Type} [DecidableEq β] (f : α → β) : Matrix β α 𝕜 :=
  Matrix.of fun b a => if f a = b then 1 else 0

def primeShift (X : ℕ) : Matrix (Fin (X+1)) (Fin (X+1)) 𝕜 :=
  insertAt 𝕜 (dst X) * Matrix.transpose (insertAt 𝕜 (src X))

set_option maxHeartbeats 600000 in
-- Expand the two incidence matrices on the dependent subtype of twin starts.
theorem primeShift_rank_all_fields (X : ℕ) :
    (primeShift 𝕜 X).rank = twinCount (fullPrefixStarts X) := by
  classical
  have hc : Fintype.card ↥(starts X) = twinCount (fullPrefixStarts X) :=
    Fintype.card_coe _
  have hs : Function.Injective (src X) := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  have hd : Function.Injective (dst X) := by
    intro i j h
    exact Subtype.ext (Nat.add_right_cancel (show i.val + 2 = j.val + 2 from congrArg Fin.val h))
  have hminor : (primeShift 𝕜 X).submatrix (dst X) (src X) = 1 := by
    ext i j
    simp only [primeShift, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      insertAt, Matrix.of_apply, hd.eq_iff, hs.eq_iff, Matrix.one_apply]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro k hk
      simp [hk]
  rw [← hc]
  refine le_antisymm ((Matrix.rank_mul_le_left (insertAt 𝕜 (dst X))
    (Matrix.transpose (insertAt 𝕜 (src X)))).trans (Matrix.rank_le_card_width _)) ?_
  have h := Matrix.rank_submatrix_le (primeShift 𝕜 X) (dst X) (src X)
  rwa [hminor, Matrix.rank_one] at h

theorem tensor_to_prime_rank (rh : RiemannHypothesis) :
    Tendsto (fun X : ℕ => prefixTensorTrace X - ((primeShift 𝕜 X).rank : ℝ))
      atTop (𝓝 0) := by
  simp only [primeShift_rank_all_fields]
  exact tensor_square_recovery rh

end RiemannResearch.Analysis.FMZBands
