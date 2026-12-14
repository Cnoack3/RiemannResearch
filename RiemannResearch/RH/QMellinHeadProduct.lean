import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.QMellinTransfer
import RiemannResearch.RH.QParetoMetric
import RiemannResearch.RH.ZetaTwoHilbertSpace
import RiemannResearch.RH.ZetaTwoProbability
import RiemannResearch.RH.ZetaTwoParetoTransfer
import RiemannResearch.RH.ParetoMellinGramOptimization
import RiemannResearch.RH.ParetoMellinSchurProduct
import RiemannResearch.RH.ParetoMellinCenteredProduct
import RiemannResearch.RH.ParetoMellinSchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Exact cost of a Mellin sample error at an additional point

Source: user's determinant-sign problem. Apply the finite Mellin Schur
product to the error, whose observations at all old nodes vanish. This
retains the full Q correction and the nonnegative integral remainder.
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoHilbert ZetaTwoProbability ZetaTwoParetoTransfer
open QMellinTransfer QParetoMetric Pareto
open QFullResidueProjection (legalSpan)

def headPoints (m : ℕ) (i : Fin m) : ℂ := node i.val

theorem headPoints_injective (m : ℕ) : Function.Injective (headPoints m) := by
  intro i j h
  have he : node i.val = node j.val := Complex.ofReal_injective h
  apply Fin.ext
  apply abscissa_strictMono.injective
  rw [abscissa, abscissa, he]

theorem headPoints_ne {s : ℂ} (hs : s.re < 1) (m : ℕ) (i : Fin m) :
    headPoints m i ≠ s := by
  intro he
  have h : 1 < (headPoints m i).re := one_lt_node i.val
  rw [he] at h
  exact (not_lt_of_ge h.le) hs

def headProduct (m : ℕ) (s : ℂ) : ℝ := mellinCenteredProduct (headPoints m) s

theorem headProduct_pos {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s.re < 1) (m : ℕ) :
    0 < headProduct m s :=
  mellinCenteredProduct_pos _ _ (fun i => node_halfPlane i.val) hs (headPoints_ne hs1 m)

theorem error_sample_zero {m : ℕ} {f : QHilbert} (h : Matches m f) (i : Fin m) :
    qMellin (qOne - f) (headPoints m i) = 0 := by
  have he := (sample_eq_iff_mellin_eq i.val f qOne).mp
    ((matches_iff m f).mp h i.val i.isLt)
  change qMellinContinuous _ (node_halfPlane i.val) (qOne - f) = 0
  rw [map_sub, qMellinContinuous_apply, qMellinContinuous_apply, he, sub_self]

def headRemainder (m : ℕ) (s : ℂ) (g : QHilbert) : ℝ :=
  let p := mellinAppend (headPoints m) s
  ∫ x in Ioi (1 : ℝ), ‖mellinWeightedStep (toPareto g) x -
    starRingEnd ℂ (finiteMellinKernel p
      (mellinInverseCoefficients p (fun i => qMellin g (p i))) x)‖ ^ 2

theorem headRemainder_nonneg (m : ℕ) (s : ℂ) (g : QHilbert) :
    0 ≤ headRemainder m s g := integral_nonneg fun _ => sq_nonneg _

theorem error_energy_exact {m : ℕ} {f : QHilbert} (h : Matches m f)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hne : ∀ i, headPoints m i ≠ s) :
    zetaTwo * ‖qOne - f‖ ^ 2 =
      (2 * s.re - 1) * ‖qMellin (qOne - f) s‖ ^ 2 / headProduct m s +
      headRemainder m s (qOne - f) + metricCorrection (qOne - f) := by
  let g := qOne - f
  let p := mellinAppend (headPoints m) s
  have hn : ∀ i, (1 / 2 : ℝ) < (headPoints m i).re := fun i => node_halfPlane i.val
  have hp : ∀ i, (1 / 2 : ℝ) < (p i).re := by
    rintro (_|i)
    · exact hs
    · exact hn i
  have hdet := mellinCauchyGram_append_det_ne_zero _ _ hn hs
    (headPoints_injective m) hne
  have hv : (fun i => paretoMellin (toPareto g) (p i)) =
      mellinAppend (0 : Fin m → ℂ) (qMellin g s) := by
    funext i
    cases i with
    | none => rfl
    | some i => exact error_sample_zero h i
  have ha : mellinInverseCapacity p (fun i => paretoMellin (toPareto g) (p i)) =
      (2 * s.re - 1) * ‖qMellin g s‖ ^ 2 / headProduct m s := by
    rw [hv, mellinInverseCapacity_append_product _ _ _ _ hn hs
      (headPoints_injective m) hne]
    simp [mellinInverseCapacity, mellinSchurInnovation, mellinInverseCoefficients,
      headProduct]
  rw [QParetoMetric.norm_identity,
    finiteMellinKernel_inverse_completion (toPareto g) p hp hdet, ha]
  rfl

theorem error_energy_lower {m : ℕ} {f : QHilbert} (h : Matches m f)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hne : ∀ i, headPoints m i ≠ s) :
    (2 * s.re - 1) * ‖qMellin (qOne - f) s‖ ^ 2 ≤
      zetaTwo * ‖qOne - f‖ ^ 2 * headProduct m s := by
  apply (div_le_iff₀ (mellinCenteredProduct_pos (headPoints m) s
    (fun i => node_halfPlane i.val) hs hne)).mp
  rw [error_energy_exact h hs hne]
  exact le_trans (le_add_of_nonneg_right (headRemainder_nonneg _ _ _))
    (le_add_of_nonneg_right (metricCorrection_nonneg _))

theorem legal_zero_error {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s.re < 1)
    (hz : riemannZeta s = 0) {f : QHilbert} (hf : f ∈ legalSpan.topologicalClosure) :
    qMellin (qOne - f) s = 1 / s := by
  let L := qMellinContinuous s hs
  have he : s ≠ 1 := by intro e; norm_num [e] at hs1
  have hker : legalSpan ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact qMellin_residue_zero (i + 2) (by omega) s (by linarith) he hz
  have h0 : L f = 0 := legalSpan.topologicalClosure_minimal hker L.isClosed_ker hf
  change L (qOne - f) = _
  rw [map_sub, h0, sub_zero]
  exact qMellin_one _ hs

def zeroSignal (s : ℂ) : ℝ := (2 * s.re - 1) * ‖1 / s‖ ^ 2

theorem zeroSignal_pos {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) : 0 < zeroSignal s := by
  have hn : s ≠ 0 := by intro h; norm_num [h] at hs
  exact mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr (one_div_ne_zero hn)))

theorem legalCost_product_lower {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s.re < 1)
    (hz : riemannZeta s = 0) (m : ℕ) :
    zeroSignal s ≤ zetaTwo * (2 + 2 * legalCost m) * headProduct m s := by
  let v := optimum (legal_hasDyadics m).closure
  have he := error_energy_lower (optimum_matches (legal_hasDyadics m).closure) hs
    (headPoints_ne hs1 m)
  rw [legal_zero_error hs hs1 hz (optimum_mem (legal_hasDyadics m).closure)] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (headProduct_pos hs hs1 m).le
  apply mul_le_mul_of_nonneg_left _ zetaTwo_pos.le
  rw [legalCost, cost_eq_optimum (legal_hasDyadics m)]
  have ht := norm_sub_le qOne v
  rw [qOne_norm] at ht
  change ‖qOne - v‖ ^ 2 ≤ 2 + 2 * ‖v‖ ^ 2
  nlinarith [norm_nonneg (qOne - v), sq_nonneg (1 - ‖v‖)]

end RiemannResearch.RH.QRealMellinInterpolation
