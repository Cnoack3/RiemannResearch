import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint

/-!
# Radial weights and the exact signed FMZ dual mass

A positive weight dominating the critical lattice weight gives a summable
inverse and a uniform pairing inequality on its Sobolev domain.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

def powerWeight {d : ℕ} (s : ℝ) (k : Mode d) := weight k * (1 + ‖k‖) ^ (2 * s)
def logWeight {d : ℕ} (q : ℝ) (k : Mode d) := weight k * (1 + Real.log (1 + ‖k‖)) ^ (2 * q)
def weightedNorm {d : ℕ} (w : Mode d → ℝ) (a : Mode d → ℂ) :=
  Real.sqrt (∑' k, ‖a k‖ ^ 2 * w k)
def rowMass {d : ℕ} (T : ℝ) (v : Mode d → ℝ) (w : Mode d → ℝ) :=
  ∑' k, ‖signedMode T (v k)‖ ^ 2 / w k

theorem inverse_summable_of_weight_le {d : ℕ} {w : Mode d → ℝ} (hw : ∀ k, weight k ≤ w k) :
    Summable (fun k => (w k)⁻¹) := by
  apply (inverse_summable d).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ((weight_pos k).le.trans (hw k)))]
  exact inv_anti₀ (weight_pos k) (hw k)

theorem signedError_le_weightedNorm {d : ℕ} {T : ℝ} (hT : 0 < T) (v : Mode d → ℝ)
    (w : Mode d → ℝ) (hw : ∀ k, weight k ≤ w k) (a : Mode d → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2 * w k)) :
    ‖signedError T v a‖ ≤ weightedNorm w a * Real.sqrt (rowMass T v w) := by
  have hw0 (k) := (weight_pos k).trans_le (hw k)
  have hi := inverse_summable_of_weight_le hw
  have hmass := summable_norm_mul_of_weighted_energy a (fun _ => 1) w hw0 ha
    (by simpa [one_div] using hi)
  rw [signedError_eq_tsum hT _ _ (by simpa using hmass)]
  exact signed_row_bound _ _ _ hw0 ha (summable_signed_dual hT _ _ hw0 hi)

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
