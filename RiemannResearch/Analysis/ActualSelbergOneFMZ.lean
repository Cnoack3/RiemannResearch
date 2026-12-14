/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualConreyBaluyotDensity
import RiemannResearch.Analysis.ActualSelbergDetectorFMZ
import RiemannResearch.Analysis.ActualZeroHorizontalHarmonicRate
import RiemannResearch.Analysis.ActualPrimeTorusFMZRate
import RiemannResearch.Analysis.FMZPrimeCubeRate

/-!
# Consequences of the square root mollifier for the FMZ comparison

Source: Ford–Meng–Zaharescu, *Simultaneous distribution of the
fractional parts of Riemann zeta zeros*, arXiv:1511.06814, Lemma 2
for the comparison problem. The reflected Taylor identity and the
two distinct prime estimates are the project results cited below.
The estimates here use the proved exponent one at all heights ≥ 2.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- One constant works simultaneously for the entire open log band and
for the higher even remainders on each strict sub-band. -/
theorem selberg_one_horizontal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      (∀ u : ℝ, |u| < Real.log T →
        ‖(ordinateSum T u - landauSum T u) / (T : ℂ)‖ ≤
          2 * C * Real.log T * u ^ 2 / ((Real.log T) ^ 2 - u ^ 2)) ∧
      ∀ c : ℝ, 0 < c → c < 1 → ∀ (J : ℕ) (u : ℝ), |u| ≤ c * Real.log T →
        ‖horizontalTaylorError T u J / (T : ℂ)‖ ≤
          (2 * C * c ^ 2 / (1 - c ^ 2)) * Real.log T *
            (|u| / (c * Real.log T)) ^ (2 * (J + 1)) := by
  obtain ⟨C,hC,h⟩ := uniformSelbergDensity_one.all_heights_ge_two zero_le_one (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T ht
  have ht1 : 1 < T := by linarith
  have hd : SelbergDensityBound T C 1 := fun σ hσ => h T ht σ hσ.1
  constructor
  · intro u hu
    simpa only [one_mul] using normalized_ordinate_landau_error_of_selbergDensity T u C 1
      ht1 hC (by simpa only [one_mul] using hu) hd
  · intro c hc hc1 J u hu
    simpa only [one_pow] using normalized_horizontalTaylorError_of_selberg_width T u C 1 c J
      ht1 hC hc hc1 hu hd

/-- A height-dependent choice of exponent also covers the boundary
|u| = log T, at a single log-log cost. -/
theorem selberg_ingham_horizontal_closed_band :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ Real.log T →
      ‖(ordinateSum T u - landauSum T u) / (T : ℂ)‖ ≤
        D * Real.log (Real.log T) * u ^ 2 / Real.log T := by
  obtain ⟨C,hC,h⟩ := selberg_ingham_uniform_slopes
  refine ⟨6 * (C * Real.exp 1), by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with T ht hT hl
  intro u hu
  let L := Real.log T
  let l := Real.log L
  have hL : 0 < L := Real.log_pos hT
  change 1 ≤ l at hl
  have hl0 : 0 < l := by linarith
  let a := 1 + 1 / (6 * l)
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  have ha1 : a ≤ 4 / 3 := by
    have he : 1 / (6 * l) ≤ 1 / 3 := (div_le_div_of_nonneg_left zero_le_one
      (by norm_num) (by linarith only [hl]))
    unfold a
    linarith only [he]
  have heq : 6 * (a - 1) * Real.log (Real.log T) = 1 := by
    change 6 * (a - 1) * l = 1
    unfold a
    field_simp
    ring
  have hd := ht a ⟨ha.le, ha1⟩
  rw [heq] at hd
  have hu' : |u| < a * L := hu.trans_lt (lt_mul_of_one_lt_left hL ha)
  apply (normalized_ordinate_landau_error_of_selbergDensity T u _ a hT
    (by positivity : 0 ≤ C * Real.exp 1) hu' hd).trans
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hsq
  change u ^ 2 ≤ L ^ 2 at hsq
  have hgap : L ^ 2 ≤ 3 * l * ((a * L) ^ 2 - u ^ 2) := by
    have he : 6 * (a - 1) * l = 1 := heq
    have ha2 : 0 ≤ 3 * l * ((a - 1) * L) ^ 2 := by positivity
    linarith only [ha2, congrArg (fun z : ℝ => z * L ^ 2) he,
      mul_le_mul_of_nonneg_left hsq hl0.le]
  have hp : 0 < (a * L) ^ 2 - u ^ 2 := by
    have hh := pow_lt_pow_left₀ hu' (abs_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
    rw [sq_abs] at hh
    exact sub_pos.mpr hh
  rw [div_le_div_iff₀ hp hL]
  change 2 * (C * Real.exp 1) * L * u ^ 2 * L ≤
    6 * (C * Real.exp 1) * l * u ^ 2 * ((a * L) ^ 2 - u ^ 2)
  linarith only [mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * (C * Real.exp 1) * u ^ 2)]

/-- Uniform arithmetic main term in the rational contour band, including
the full height dependence of the quadratic error. -/
theorem selberg_one_rational_joint_band :
    ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ (∀ T, H ≤ T → SelbergDensityBound T C 1) ∧
      ∀ θ : ℝ, θ < 1 → ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / ((1 : ℝ) ^ 2 - (2 / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q := by
  exact uniformSelbergDensity_one.rational_joint_band (by norm_num)

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.ActualPrimeTorusFMZ
open ActualZeroOrdinate PrimePhaseTorus PrimeTorusHaar

/-- The prime set, modes and coefficients may all vary with T. -/
theorem eventually_fourierSeries_remainder_one {ι : Type*} :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (P : Finset ℕ) (a : ι → ℂ) (k : ι → ℕ → ℤ),
      (∀ p ∈ P, p.Prime) →
      Summable (fun i => ‖a i‖ * primeModeWeight P (k i) ^ 2) →
      ‖(sampleFunctional P T (fourierSeries a (fun i => fun p : P => k i p)) -
          (Ncount 0 T : ℂ) * haarIntegral
            (fourierSeries a (fun i => fun p : P => k i p))) / (T : ℂ) -
        haarIntegral (fourierSeries a (fun i => fun p : P => k i p) * primeDensity P)‖ ≤
        (K / Real.log T) *
          Fourier.weightedFourierMass a (fun i => primeModeWeight P (k i) ^ 2) := by
  exact eventually_fourierSeries_remainder_bound zero_lt_one uniformSelbergDensity_one

end RiemannResearch.Analysis.ActualPrimeTorusFMZ

namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open RiemannResearch.Fourier GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

/-- Signed critical norm at distinct primes, with no log-log loss. -/
theorem eventually_distinct_prime_signed_rate_one {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ, Summable (energy a) →
      ‖signedError T (primeHom p) a‖ ≤ C * energyNorm a / (Real.log T) ^ cubeExponent d := by
  exact eventually_distinct_prime_signed_rate p hp hinj zero_lt_one uniformSelbergDensity_one

end RiemannResearch.Analysis.FMZQuantitativeEndpoint

open RiemannResearch.Analysis.FMZQuantitativeEndpoint

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selberg_one_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ActualZeroOrdinate.selberg_one_horizontal
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selberg_ingham_horizontal_closed_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ActualZeroOrdinate.selberg_ingham_horizontal_closed_band
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selberg_one_rational_joint_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ActualZeroOrdinate.selberg_one_rational_joint_band
/--
info: 'RiemannResearch.Analysis.ActualPrimeTorusFMZ.eventually_fourierSeries_remainder_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ActualPrimeTorusFMZ.eventually_fourierSeries_remainder_one
/--
info: 'RiemannResearch.Analysis.FMZQuantitativeEndpoint.eventually_distinct_prime_signed_rate_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_distinct_prime_signed_rate_one
