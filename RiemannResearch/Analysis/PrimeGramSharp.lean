import RiemannResearch.RH.PrimeReciprocalLogLower
import RiemannResearch.Analysis.PrimeGramOneSided
import RiemannResearch.Analysis.PrimeGramSignedComparison

/-! # Explicit prime Gram curvature at every cutoff and nonzero displacement -/
noncomputable section
open Set Finset RiemannResearch.RH
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPrimeTrace

theorem prime_cdf_one_sided {T : ℝ} (ht : 1 < T) :
    ∀ v ∈ Set.Icc (0:ℝ) 1, 0 ≤ v-cdf T v ∧ v-cdf T v ≤ 2/Real.log T := by
  intro v hv
  have hT := Real.log_pos ht
  have hc : cdf T v =
      (∑ n ∈ (range (⌊T⌋₊+1)).filter (fun n : ℕ ↦ Real.log n/Real.log T ≤ v),
        primeSquareWeight n)/Real.log T := by
    unfold cdf rows freq weight
    rw [Finset.sum_filter,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : Real.log n / Real.log T ≤ v <;> simp [hn]
  have hx : 1 ≤ T^v := Real.one_le_rpow ht.le hv.1
  have h₁ := primeReciprocalLogSum_le_log hx
  have h₂ := log_sub_two_le_primeReciprocalLogSum hx
  rw [Real.log_rpow (zero_lt_one.trans ht)] at h₁ h₂
  rw [hc,primeOnly_cdf_event ht hv]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hT).mpr (h₁.trans_eq (by ring)))
  · apply (le_div_iff₀ hT).mpr
    rw [sub_mul,div_mul_cancel₀ _ hT.ne']
    linarith

theorem relative_pair_curvature_all_cutoffs {T g : ℝ} (ht : 1 < T) (hg : g ≠ 0) :
    |rawDet T g/g^2-Real.pi^2/3| ≤ 14*Real.pi^2/(3*Real.log T) + Real.pi^4/3*g^2 := by
  have h := (pair_bound_of_one_sided_cdf ht (prime_cdf_one_sided ht) g).1
  have hs := sq_pos_of_ne_zero hg
  rw [div_sub' hs.ne',abs_div,abs_of_pos hs]
  apply (div_le_iff₀ hs).mpr
  calc
    _ = |rawDet T g-Real.pi^2/3*g^2| := by congr 1 <;> ring
    _ ≤ _ := h.trans_eq (by ring)

/-- Explicit cubic model curvature at every positive or zero window width. -/
theorem integrated_curvature_all_cutoffs {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) :
    |rawIntegral T q - Real.pi^2/9*q^3| ≤
      14*Real.pi^2/(9*Real.log T)*q^3 + Real.pi^4/15*q^5 := by
  have h := fun u ↦ (pair_bound_of_one_sided_cdf ht (prime_cdf_one_sided ht) u).1
  exact (integrated_curvature hq h).trans_eq (by ring)

end RiemannResearch.Analysis.PrimeGramCurvature
