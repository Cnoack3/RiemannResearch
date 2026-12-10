import RiemannResearch.Analysis.FMZRealFrequencyScale
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency

/-!
# The pointwise and small-frequency terms in the real FMZ endpoint

The clipped signed row goes to zero by summable domination. Frequencies
between zero and exp(-X) retain their actual coefficient mass.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

def clippedMass {d : ℕ} (a : Mode d → ℂ) (v : Mode d → ℝ) (b T : ℝ) :=
  ∑' k, ‖a k‖ * min ‖signedMode T (v k)‖ b

theorem clippedMass_tendsto_zero {d : ℕ} (a : Mode d → ℂ) (v : Mode d → ℝ)
    (ha : Summable fun k => ‖a k‖) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (clippedMass a v b) atTop (𝓝 0) := by
  have hf k : Tendsto (fun T : ℝ => ‖signedMode T (v k)‖) atTop (𝓝 0) := by
    simpa [signedMode] using ((ordinateMode_limit (v k)).sub_const (mainMode (v k))).norm
  have ht : Tendsto (fun T : ℝ => ∑' k, ‖a k‖ * min ‖signedMode T (v k)‖ b)
      atTop (𝓝 (∑' _k : Mode d, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (ha.mul_right b)
    · intro k
      simpa only [min_eq_left hb, mul_zero] using ((hf k).min (tendsto_const_nhds (x := b))).const_mul ‖a k‖
    · apply Eventually.of_forall; intro T k
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (le_min (norm_nonneg _) hb))]
      exact mul_le_mul_of_nonneg_left (min_le_right ..) (norm_nonneg _)
  unfold clippedMass
  simpa only [tsum_zero] using ht

open scoped Classical in
def centralEnvelope {d : ℕ} (v : Mode d → ℝ) (b H X T : ℝ) (k : Mode d) :=
  min ‖signedMode T (v k)‖ b + if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then H else 0

theorem centralEnvelope_nonneg {d : ℕ} (v : Mode d → ℝ) {b H : ℝ} (hb : 0 ≤ b)
    (hH : 0 ≤ H) (X T : ℝ) (k : Mode d) : 0 ≤ centralEnvelope v b H X T k := by
  unfold centralEnvelope
  split_ifs <;> linarith only [le_min (norm_nonneg (signedMode T (v k))) hb, hH]

theorem centralEnvelope_mass {d : ℕ} (v : Mode d → ℝ) (a : Mode d → ℂ)
    (ha : Summable fun k => ‖a k‖) {b H : ℝ} (hb : 0 ≤ b) (X T : ℝ) :
    Summable (fun k => ‖a k‖ * centralEnvelope v b H X T k) ∧
    (∑' k, ‖a k‖ * centralEnvelope v b H X T k) = clippedMass a v b T +
      H * nearZeroMass v (fun k => ‖a k‖) X := by
  classical
  let f := fun k => ‖a k‖ * min ‖signedMode T (v k)‖ b
  let g := fun k => if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then ‖a k‖ else 0
  have hf : Summable f := by
    apply (ha.mul_right b).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (le_min (norm_nonneg _) hb))]
    exact mul_le_mul_of_nonneg_left (min_le_right ..) (norm_nonneg _)
  have hg : Summable g := by
    apply ha.of_norm_bounded
    intro k; dsimp only [g]; split_ifs <;> simp
  have hrep k : ‖a k‖ * centralEnvelope v b H X T k = f k + H * g k := by
    dsimp only [centralEnvelope, f, g]; split_ifs <;> ring
  simp_rw [hrep]
  exact ⟨hf.add (hg.mul_left H), (hf.tsum_add (hg.mul_left H)).trans (by rw [tsum_mul_left]; rfl)⟩

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
