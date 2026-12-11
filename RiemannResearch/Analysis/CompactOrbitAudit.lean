import RiemannResearch.Analysis.ActualInfinitePrimeTorus
import RiemannResearch.Analysis.ActualZeroLoglogRate

/-! # Actual-zero Compact Orbit declarations from the historical verification source -/
noncomputable section
open MeasureTheory Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.CompactOrbitAudit
open ActualZeroOrdinate ActualInfinitePrimeTorus CompactCharacter CompactGaugeOrbitLaw

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩
local instance : MeasurableSpace HilbertSpace := borel HilbertSpace
local instance : BorelSpace HilbertSpace := ⟨rfl⟩

theorem fixed_rational_FMZ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Tendsto (fun T : ℝ => centeredRationalOrdinate T n m / (T : ℂ))
      atTop (𝓝 (rationalFMZMain n m)) := by
  obtain ⟨K, _, hb⟩ := eventually_centeredRationalOrdinate_remainder_loglog
  have hbound : Tendsto (fun T : ℝ =>
      (K * horizontalLogRate T) * rationalModeWeight n m ^ 2) atTop (𝓝 0) := by
    have h : Tendsto (fun T : ℝ =>
        (K * horizontalLogRate T) * rationalModeWeight n m ^ 2) atTop
        (𝓝 ((K * 0) * rationalModeWeight n m ^ 2)) :=
      (tendsto_const_nhds.mul horizontalLogRate_tendsto_zero).mul tendsto_const_nhds
    simpa only [mul_zero, zero_mul] using h
  have herr : Tendsto (fun T : ℝ =>
      centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m)
      atTop (𝓝 0) :=
    squeeze_zero_norm' (hb.mono (fun T hT => hT n m hn hm)) hbound
  have hmain : Tendsto (fun _ : ℝ => rationalFMZMain n m) atTop
      (𝓝 (rationalFMZMain n m)) := tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using herr.add hmain

theorem fixed_prime_character_FMZ (P : Finset ℕ) (k : ℕ → ℤ)
    (hP : ∀ p ∈ P, p.Prime) :
    Tendsto (fun T : ℝ =>
      (ActualPrimeTorusFMZ.sampleFunctional P T
        (PrimeTorusHaar.character (fun p : P => k p)) -
          (Ncount 0 T : ℂ) * PrimeTorusHaar.haarIntegral
            (PrimeTorusHaar.character (fun p : P => k p))) / (T : ℂ))
      atTop (𝓝 (rationalFMZMain (PrimePhaseTorus.primeNumerator P k)
        (PrimePhaseTorus.primeDenominator P k))) := by
  simp_rw [ActualPrimeTorusFMZ.centered_character_eq_rational P k hP]
  exact fixed_rational_FMZ _ _
    (PrimePhaseTorus.primeProduct_pos P (fun p => (k p).toNat) hP)
    (PrimePhaseTorus.primeProduct_pos P (fun p => (-k p).toNat) hP)

theorem normalized_character_limit (s : List (Nat.Primes × ℤ)) :
    Tendsto (fun T : ℝ => ∫ z, character s z ∂empiricalProbability T)
      atTop (𝓝 (haarMoment s)) := by
  have hcenter := fixed_prime_character_FMZ (wordPrimes s) (wordMode s) (wordPrimes_prime s)
  have hn : ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℂ) ≠ 0 := by
    filter_upwards [eventually_count_pos] with T hT
    exact_mod_cast hT.ne'
  have ht : ∀ᶠ T : ℝ in atTop, (T : ℂ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact_mod_cast hT.ne'
  have h := normalized_limit_of_centered_limit _ _ _ _ _
    hn ht tendsto_complex_height_div_count hcenter
  apply h.congr'
  filter_upwards [eventually_count_pos] with T hN
  exact (integral_character_eq_sampleFunctional s T hN).symm

theorem normalized_actual_orbit_limit (h : HilbertSpace) :
    ∃! ν : ProbabilityMeasure PrimeTorus,
      (∀ s, ∫ z, character s z ∂ν = haarMoment s) ∧
      Tendsto empiricalProbability atTop (𝓝 ν) ∧
      Tendsto (fun T => orbitLaw h (empiricalProbability T)) atTop
        (𝓝 (orbitLaw h ν)) :=
  existsUnique_orbit_limit h empiricalProbability haarMoment normalized_character_limit

/--
info: 'RiemannResearch.Analysis.CompactOrbitAudit.normalized_actual_orbit_limit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalized_actual_orbit_limit
end RiemannResearch.Analysis.CompactOrbitAudit
