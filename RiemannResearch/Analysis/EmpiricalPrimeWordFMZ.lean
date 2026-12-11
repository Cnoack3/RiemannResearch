import RiemannResearch.Analysis.ActualInfinitePrimeTorus
import RiemannResearch.Analysis.ActualPrimeTorusFMZPoisson
import RiemannResearch.Analysis.ActualZeroCountNormalization

/-! # Empirical joint moments at the FMZ and probability scales

The finite-prime FMZ theorem is applied to the empirical probabilities of the
actual zero occurrences. The zero-count asymptotic converts its signed main
term into the first logarithmic correction to each fixed joint moment.
-/

noncomputable section
open MeasureTheory Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.Z07EmpiricalFMZ
open ActualZeroOrdinate ActualInfinitePrimeTorus CompactCharacter CompactGaugeOrbitLaw

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩
local instance : MeasurableSpace HilbertSpace := borel HilbertSpace
local instance : BorelSpace HilbertSpace := ⟨rfl⟩

abbrev Word := List (Nat.Primes × ℤ)

def empiricalMoment (s : Word) (T : ℝ) : ℂ :=
  ∫ z, character s z ∂empiricalProbability T

def fmzCoefficient (s : Word) : ℂ :=
  rationalFMZMain (PrimePhaseTorus.primeNumerator (wordPrimes s) (wordMode s))
    (PrimePhaseTorus.primeDenominator (wordPrimes s) (wordMode s))

private def heightDiscrepancy (s : Word) (T : ℝ) : ℂ :=
  (ActualPrimeTorusFMZ.sampleFunctional (wordPrimes s) T
      (PrimeTorusHaar.character (fun p : wordPrimes s => wordMode s p)) -
    (Ncount 0 T : ℂ) * haarMoment s) / (T : ℂ)

private theorem heightDiscrepancy_tendsto (s : Word) :
    Tendsto (heightDiscrepancy s) atTop (𝓝 (fmzCoefficient s)) :=
  ActualPrimeTorusFMZ.tendsto_centered_character_div
    (wordPrimes s) (wordMode s) (wordPrimes_prime s)

theorem fmzCoefficient_eq_axis (s : Word) :
    fmzCoefficient s = PrimeTorusHaar.axisMultiplier
      (ActualPrimeTorusFMZ.primeConstants (wordPrimes s))
      (ActualPrimeTorusFMZ.primeRadii (wordPrimes s))
      (fun p : wordPrimes s => wordMode s p) :=
  ActualPrimeTorusFMZ.prime_rationalFMZMain_eq_axisMultiplier
    (wordPrimes s) (wordMode s) (wordPrimes_prime s)

/-- The signed FMZ coefficient recovered from the empirical probability. -/
theorem count_scaled_empiricalMoment (s : Word) :
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℂ) / (T : ℂ)) *
      (empiricalMoment s T - haarMoment s)) atTop (𝓝 (fmzCoefficient s)) := by
  apply (heightDiscrepancy_tendsto s).congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (0 : ℝ)] with T hN hT
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [empiricalMoment, integral_character_eq_sampleFunctional s T hN]
  unfold heightDiscrepancy
  field_simp [hn, ht]

/-- Count normalization suppresses the signed coefficient for every fixed word. -/
theorem empiricalMoment_tendsto_from_FMZ (s : Word) :
    Tendsto (empiricalMoment s) atTop (𝓝 (haarMoment s)) := by
  have hm : Tendsto (fun _ : ℝ => haarMoment s) atTop (𝓝 (haarMoment s)) :=
    tendsto_const_nhds
  have h := hm.add (tendsto_complex_height_div_count.mul (heightDiscrepancy_tendsto s))
  simp only [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (0 : ℝ)] with T hN hT
  exact (integral_character_centered_identity s T hN hT.ne').symm

private theorem height_log_div_count :
    Tendsto (fun T : ℝ => T * Real.log T / (Ncount 0 T : ℝ)) atTop (𝓝 (2 * Real.pi)) := by
  have h := (tendsto_count_div_mainTerm.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul (2 * Real.pi)
  simp only [inv_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_count_pos] with T hN
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [inv_div]
  field_simp [hn, Real.pi_ne_zero] <;> ring

/-- The first-order coefficient of the count-normalized character difference. -/
theorem log_scaled_empiricalMoment (s : Word) :
    Tendsto (fun T : ℝ => (Real.log T : ℂ) * (empiricalMoment s T - haarMoment s))
      atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ) * fmzCoefficient s)) := by
  have hscale : Tendsto (fun T : ℝ => ((T : ℂ) * (Real.log T : ℂ)) / (Ncount 0 T : ℂ))
      atTop (𝓝 ((2 * Real.pi : ℝ) : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.tendsto (2 * Real.pi)).comp height_log_div_count
  apply (hscale.mul (heightDiscrepancy_tendsto s)).congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (0 : ℝ)] with T hN hT
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [empiricalMoment, integral_character_eq_sampleFunctional s T hN]
  unfold heightDiscrepancy
  field_simp [hn, ht]

/-- A single probability realizes the empirical FMZ limits and all fixed orbit laws. -/
theorem existsUnique_actual_limit_with_FMZ_response :
    ∃! ν : ProbabilityMeasure PrimeTorus,
      (∀ s : Word, ∫ z, character s z ∂ν = haarMoment s) ∧
      Tendsto empiricalProbability atTop (𝓝 ν) ∧
      (∀ h : HilbertSpace, Tendsto (fun T => orbitLaw h (empiricalProbability T)) atTop
        (𝓝 (orbitLaw h ν))) ∧
      ∀ s : Word, Tendsto (fun T : ℝ => (Real.log T : ℂ) *
        (empiricalMoment s T - ∫ z, character s z ∂ν))
        atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ) * fmzCoefficient s)) := by
  obtain ⟨ν, hm, hν⟩ := exists_limit_of_character_integrals
    empiricalProbability haarMoment empiricalMoment_tendsto_from_FMZ
  refine ⟨ν, ⟨hm, hν, ?_, ?_⟩, ?_⟩
  · intro h
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous empiricalProbability ν hν
      (CompactGaugeOrbit.primeOrbit_continuous h)
  · intro s
    rw [hm s]
    exact log_scaled_empiricalMoment s
  · intro η hη
    exact tendsto_nhds_unique hη.2.1 hν

/-- info: 'RiemannResearch.Analysis.Z07EmpiricalFMZ.fmzCoefficient_eq_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fmzCoefficient_eq_axis

/-- info: 'RiemannResearch.Analysis.Z07EmpiricalFMZ.count_scaled_empiricalMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count_scaled_empiricalMoment

/-- info: 'RiemannResearch.Analysis.Z07EmpiricalFMZ.empiricalMoment_tendsto_from_FMZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empiricalMoment_tendsto_from_FMZ

/-- info: 'RiemannResearch.Analysis.Z07EmpiricalFMZ.log_scaled_empiricalMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_scaled_empiricalMoment

/-- info: 'RiemannResearch.Analysis.Z07EmpiricalFMZ.existsUnique_actual_limit_with_FMZ_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_actual_limit_with_FMZ_response

end RiemannResearch.Analysis.Z07EmpiricalFMZ
