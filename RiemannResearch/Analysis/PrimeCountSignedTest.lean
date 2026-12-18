import RiemannResearch.Analysis.PrimeCountRounding
import RiemannResearch.Analysis.CountingTail
import RiemannResearch.Analysis.MontgomeryIntervalIdentity
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# A single signed test for the normalized counting residual

Source: the prime Parseval question, using the Fourier convention of
Montgomery's form factor. The transform uses the entire ray starting at one.
We remove the indexed diagonal and keep distinct labels with identical ordinates.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.CountRounding
open CountingTail MontgomeryFormFactor ActualZeroOrdinate MontgomeryPoisson

def kernel (v : ℝ) := ∫ x in Ioi (1:ℝ), Real.cos (x*v) / x^2

theorem kernel_zero : kernel 0 = 1 := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (show (0:ℝ) < 1 by norm_num)
  rw [show (-2 : ℝ)+1 = -1 by norm_num] at h
  simpa [kernel, one_div] using h

private theorem cos_integrable (v : ℝ) :
    IntegrableOn (fun x => Real.cos (x*v) / x^2) (Ioi (1:ℝ)) := by
  have hi : IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioi 1) := by
    simpa using integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  refine hi.mono' ((Real.measurable_cos.comp (measurable_id.mul measurable_const)).div
    (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards with x
  change ‖Real.cos (x*v) / x^2‖ ≤ (x^2)⁻¹
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg x), ← one_div]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)

variable {ι : Type} [Fintype ι]

/-- The sum is over different labels, including ties. -/
def other (t : ι → ℝ) (L : ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j ∈ Finset.univ.erase i,
    cauchyWeight (t i-t j) * kernel (L*(t i-t j))

private theorem integral_pairs (t : ι → ℝ) (L : ℝ) :
    (∫ x in Ioi (1:ℝ), (pairSum t (x*L)).re / x^2) =
      (Fintype.card ι : ℝ) + other t L := by
  classical
  let g (i j : ι) (x : ℝ) :=
    cauchyWeight (t i-t j) * (Real.cos (x*(L*(t i-t j))) / x^2)
  have hg (i j : ι) : IntegrableOn (g i j) (Ioi 1) :=
    (cos_integrable (L*(t i-t j))).const_mul _
  have he (x : ℝ) : (pairSum t (x*L)).re / x^2 = ∑ i, ∑ j, g i j x := by
    rw [pairSum_re_cos]
    simp only [Finset.sum_div, g, mul_assoc, mul_div_assoc]
  have hj (i : ι) : (∫ x in Ioi (1:ℝ), ∑ j, g i j x) =
      1 + ∑ j ∈ Finset.univ.erase i, cauchyWeight (t i-t j) * kernel (L*(t i-t j)) := by
    rw [integral_finsetSum _ (fun j _ => hg i j)]
    have hgj (j : ι) : (∫ x in Ioi (1:ℝ), g i j x) =
        cauchyWeight (t i-t j) * kernel (L*(t i-t j)) := by
      unfold g kernel
      rw [integral_const_mul]
    simp_rw [hgj]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [cauchyWeight, kernel_zero, add_comm]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))]
  simp_rw [hj]
  simp [Finset.sum_add_distrib, other]

def signed (T : ℝ) :=
  other (copyOrdinate T) (Real.log T) / (T*Real.log T/(2*Real.pi))

theorem spectral_exact (T : ℝ) :
    spectral T = (Ncount 0 T : ℝ) / (T*Real.log T/(2*Real.pi)) + signed T := by
  have he (x : ℝ) : cost T x = ((pairSum (copyOrdinate T) (x*Real.log T)).re /
      x^2) / (T*Real.log T/(2*Real.pi)) := by
    unfold cost formFactor
    ring
  unfold spectral signed
  simp_rw [he]
  rw [integral_div, integral_pairs, card_copies, add_div]

/-- A single cosine kernel suffices. No assumption on any interval of pair
frequencies outside support one is used. -/
theorem D_limit_iff_signed (hg : GoldstonResidual) :
    Tendsto D atTop (𝓝 1) ↔ Tendsto signed atTop (𝓝 0) := by
  rw [D_limit_iff hg]
  constructor
  · intro h
    have hs := h.sub tendsto_count_div_mainTerm
    simpa only [spectral_exact, add_sub_cancel_left, sub_self] using hs
  · intro h
    have hh := tendsto_count_div_mainTerm.add h
    rw [add_zero] at hh
    exact hh.congr' (Eventually.of_forall (fun T => (spectral_exact T).symm))

#print axioms spectral_exact
#print axioms D_limit_iff_signed

end RiemannResearch.Analysis.CountRounding
