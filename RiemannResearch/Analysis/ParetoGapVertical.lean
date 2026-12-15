import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.RH.ParetoReflectedGap
import RiemannResearch.RH.ParetoReflectedTransport
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.Positivity

/-!
# Projected rows

The critical-line specialization of the mean comparison in §2 of the
reflected Landau rows note. The proof needs no estimate on real parts.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.ParetoGap
open RiemannResearch.RH.Pareto.ReflectedTransport
open ActualZeroOrdinate ActualOrdinatePath MontgomeryPositiveGap ThreePrimeFirstGap

def vertical (z : ℂ) : ℂ := ⟨1 / 2, z.im⟩

theorem vertical_one (z : ℂ) (n : ℕ) : rootAmplitude (vertical z) n = 1 := by
  simp [vertical, rootAmplitude]

def projectedGap (E : Sites) (T : ℝ) (j : ℕ) (r : ℤ) :=
  decoded (unfoldingScale T) (E T j r) (vertical (point T j r)) (vertical (point T j (r + 1)))

theorem projected_rate {r : ℤ} (hf : CubicGapBound r) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ E : Sites, HasTwo E →
      mean T (fun j => |realGap T j r - projectedGap E T j r|) ≤ C / unfoldingScale T ^ 2 := by
  obtain ⟨B, hb⟩ := hf
  refine ⟨coeff * B, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with T hB ht E hE
  have hL := positive_scale ht
  have hs (z : ℂ) : Strip (vertical z) := by norm_num [Strip, vertical]
  have hc (z : ℂ) : Central (vertical z) := by norm_num [Central, vertical]
  rw [le_div_iff₀ (by positivity), mul_comm, ← mean_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hB (zero_le_one.trans coeff_one))
  rw [← mean_mul]
  apply mean_mono
  intro j _
  let z := point T j r
  let w := point T j (r + 1)
  have he : (vertical w).im - (vertical z).im = edgeGap T j r := edge_eq T j r
  obtain ⟨_,hle,herr⟩ := decoded_bounds (hE T j r) (hs z) (hs w)
    (by rw [he]; exact edgeGap_nonneg _ _ _) hL
  rw [he] at hle herr
  change projectedGap E T j r ≤ realGap T j r at hle
  rw [abs_of_nonneg (sub_nonneg.mpr hle), mul_comm]
  rw [le_div_iff₀ (by positivity)] at herr
  apply herr.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg hL.le (edgeGap_nonneg _ _ _)) _)
  have hp := moment_floor (hE T j r) (hs z) (hs w)
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  exact div_le_div₀ (abs_nonneg _) ((central_fourth _ (hc z) (hc w)).trans (le_abs_self _))
    (by positivity) (by gcongr)

end RiemannResearch.Analysis.ParetoGap
