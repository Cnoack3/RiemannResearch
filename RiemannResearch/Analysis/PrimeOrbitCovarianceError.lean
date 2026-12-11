import RiemannResearch.Analysis.PrimeOrbitCovarianceBlocks

/-! # Quantitative first-order Hilbert–Schmidt covariance error -/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open Z07EmpiricalFMZ

def scaledEntryError (h : HilbertSpace) (T : ℝ) (i j : Index) : ℂ :=
  ((Ncount 0 T : ℂ) / (T:ℂ)) *
    ((covariance h (empiricalProbability T) - covariance h primeHaar) (lp.single 2 j 1) i) -
    (h i * star (h j)) * fmzCoefficient (entryWord i j)

theorem scaledEntryError_eq (h : HilbertSpace) {T : ℝ} (hN : 0 < Ncount 0 T)
    (i j : Index) : scaledEntryError h T i j =
      (h i * star (h j)) * wordRemainder T (entryWord i j) := by
  let w := entryWord i j
  have hr := ActualPrimeTorusFMZ.centered_character_eq_rational (wordPrimes w)
    (wordMode w) (wordPrimes_prime w) T
  change _ - (Ncount 0 T:ℂ)*haarMoment w =
    centeredRationalOrdinate T (wordNumerator w) (wordDenominator w) at hr
  have hn : (Ncount 0 T:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  change ((Ncount 0 T:ℂ)/(T:ℂ)) *
    (covariance h (empiricalProbability T) (lp.single 2 j 1) i -
     covariance h primeHaar (lp.single 2 j 1) i) - _ = _
  rw [covariance_entry,covariance_entry,primeHaar_word,
    integral_character_eq_sampleFunctional _ _ hN]
  change ((Ncount 0 T:ℂ)/(T:ℂ)) * ((h i * star (h j))*(_/(Ncount 0 T:ℂ)) -
    (h i * star (h j))*haarMoment w) - (h i * star (h j))*fmzCoefficient w =
    (h i * star (h j)) * (centeredRationalOrdinate T (wordNumerator w) (wordDenominator w) /
      (T:ℂ) - fmzCoefficient w)
  rw [← hr]
  field_simp [hn] <;> ring

def weightedEntryMass (h : HilbertSpace) (ij : Index × Index) : ℝ :=
  (‖h ij.1 * star (h ij.2)‖ * wordWeight (entryWord ij.1 ij.2)^2)^2

/-- One height threshold and constant serve every profile with the stated finite
weighted mass. The sum is over the full matrix, including all frequency collisions. -/
theorem eventually_HilbertSchmidt_covariance_error :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ h : HilbertSpace,
      Summable (weightedEntryMass h) →
      (∑' ij : Index × Index, ‖scaledEntryError h T ij.1 ij.2‖^2) ≤
        (K * horizontalLogRate T)^2 * ∑' ij, weightedEntryMass h ij := by
  obtain ⟨K,hK,hm⟩ := eventually_centeredRationalOrdinate_remainder_loglog
  refine ⟨K,hK,?_⟩
  filter_upwards [hm,eventually_count_pos] with T hT hN h hs
  let B := K * horizontalLogRate T
  have bound (ij : Index × Index) : ‖scaledEntryError h T ij.1 ij.2‖^2 ≤
      B^2 * weightedEntryMass h ij := by
    let w := entryWord ij.1 ij.2
    have hb : ‖wordRemainder T w‖ ≤ B * wordWeight w ^ 2 :=
      hT _ _ (wordNumerator_one_le w) (wordDenominator_one_le w)
    rw [scaledEntryError_eq h hN,norm_mul]
    have he := mul_le_mul_of_nonneg_left hb (norm_nonneg (h ij.1 * star (h ij.2)))
    exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) he 2).trans_eq (by
      dsimp only [weightedEntryMass,w]; ring)
  have hsum := hs.mul_left (B^2)
  have hab := hsum.of_nonneg_of_le (fun _ => sq_nonneg _) bound
  have he := hab.tsum_le_tsum bound hsum
  simpa only [tsum_mul_left] using he

theorem HilbertSchmidt_covariance_error_tendsto (h : HilbertSpace)
    (hs : Summable (weightedEntryMass h)) :
    Tendsto (fun T : ℝ => ∑' ij : Index × Index, ‖scaledEntryError h T ij.1 ij.2‖^2)
      atTop (𝓝 0) := by
  obtain ⟨K,_,hb⟩ := eventually_HilbertSchmidt_covariance_error
  have he := ((horizontalLogRate_tendsto_zero.const_mul K).pow 2).mul_const
    (∑' ij, weightedEntryMass h ij)
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
  exact squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg (fun _ => sq_nonneg _))
    (hb.mono fun T hT => hT h hs) he

end RiemannResearch.Analysis.PrimeOrbitCovariance
