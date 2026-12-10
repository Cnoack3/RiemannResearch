import RiemannResearch.Analysis.FMZAdaptiveMark
import RiemannResearch.Analysis.FMZPrimeCubeRate
import RiemannResearch.Analysis.FMZCriticalSignedRate

/-!
# Optimized unconditional signed rates on the bare critical ball

The effective logarithmic height balances the unconditional quadratic mode
error against the total uncentered count, including dependent integer bases.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

theorem eventually_effectiveHeight_scale : ∀ᶠ T : ℝ in atTop,
    1 ≤ horizontalLoss T ∧ horizontalLoss T * effectiveHeight T = Real.log T := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hL
  have hg : 1 ≤ horizontalLoss T := by
    dsimp [horizontalLoss]; linarith [Real.log_nonneg hL]
  exact ⟨hg, by dsimp only [effectiveHeight]; field_simp [ne_of_gt (zero_lt_one.trans_le hg)]⟩

theorem eventually_prime_mode_adaptive {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ k,
      ‖signedMode T (primeHom p k)‖ ≤ (horizontalLoss T * (K / effectiveHeight T)) * (1 + ‖k‖) ^ 2 := by
  obtain ⟨K, hK, he⟩ := eventually_prime_mode_loglog p hp
  refine ⟨K, hK, ?_⟩
  filter_upwards [he, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hb hL k
  have hL0 := zero_lt_one.trans_le hL
  have hl := Real.log_nonneg hL
  have hg : 0 < horizontalLoss T := by dsimp [horizontalLoss]; linarith
  have hpow : (Real.log (Real.log T)) ^ 2 ≤ horizontalLoss T ^ 2 := by
      dsimp [horizontalLoss]; nlinarith
  have hh : K * horizontalLogRate T ≤ horizontalLoss T * (K / effectiveHeight T) := by
      calc
        _ ≤ K * (horizontalLoss T ^ 2 / Real.log T) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hpow hL0.le) hK.le
        _ = _ := by dsimp only [effectiveHeight]; field_simp <;> ring
  exact (hb k).trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

def adaptiveRate (e T : ℝ) := horizontalLoss T / (effectiveHeight T) ^ e

theorem eventually_adaptiveRate_eq (e : ℝ) : ∀ᶠ T : ℝ in atTop,
    adaptiveRate e T = (horizontalLoss T) ^ (1 + e) / (Real.log T) ^ e := by
  filter_upwards [eventually_effectiveHeight_scale, eventually_gt_atTop (1 : ℝ)] with T hs hT
  have hg := zero_lt_one.trans_le hs.1
  dsimp only [adaptiveRate, effectiveHeight]
  rw [Real.div_rpow (Real.log_pos hT).le hg.le, Real.rpow_add hg, Real.rpow_one]
  field_simp [Real.rpow_pos_of_pos hg e, Real.rpow_pos_of_pos (Real.log_pos hT) e]

private theorem adaptive_signed_of_scale {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (e S F : ℝ) (hS : 0 < S) (hF : 0 ≤ F)
    (hscale : ∀ {T L A Q : ℝ}, 0 < T → 1 ≤ L → 0 ≤ A → 0 ≤ Q →
      ‖rawMode T 0‖ ≤ A * L →
      (∀ k, ‖signedMode T (primeHom p k)‖ ≤ (Q / L) * (1 + ‖k‖) ^ 2) →
      ∀ a : Mode d → ℂ, Summable (energy a) →
      ‖signedError T (primeHom p) a‖ ≤ S * ((A + 1 / (Real.pi * Real.exp 1) + F * Q) / L ^ e) * energyNorm a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ, Summable (energy a) →
      ‖signedError T (primeHom p) a‖ ≤ C * energyNorm a * adaptiveRate e T := by
  obtain ⟨A, hA, hcount⟩ := exists_normalized_ordinate_bound
  obtain ⟨K, hK, he⟩ := eventually_prime_mode_adaptive p hp
  let b := 1 / (Real.pi * Real.exp 1)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨S * (A + b + F * K), mul_pos hS (by positivity), ?_⟩
  filter_upwards [he, eventually_ge_atTop (9 : ℝ), eventually_effectiveHeight_scale,
    effectiveHeight_tendsto_atTop.eventually_ge_atTop 1] with T herr hT hc hU a ha
  let U := effectiveHeight T
  let g := horizontalLoss T
  have hg : 1 ≤ g := hc.1
  have hg0 := zero_lt_one.trans_le hg
  have hU0 := zero_lt_one.trans_le hU
  have hraw : ‖rawMode T 0‖ ≤ (g * A) * U := (hcount T 0 hT).trans_eq
    (by rw [← hc.2]; dsimp only [g, U]; ring)
  have hmode (k) : ‖signedMode T (primeHom p k)‖ ≤ ((g * K) / U) * (1 + ‖k‖) ^ 2 :=
    (herr k).trans_eq (by dsimp only [g, U]; ring)
  have hh := hscale (by linarith : 0<T) hU (mul_nonneg hg0.le hA.le)
    (mul_nonneg hg0.le hK.le) hraw hmode a ha
  have hnum : g * A + b + F * (g * K) ≤ (A + b + F * K) * g := by
    nlinarith only [le_mul_of_one_le_right hb.le hg]
  refine hh.trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hU0.le e)) hS.le)
    (Real.sqrt_nonneg _)).trans_eq ?_
  dsimp only [adaptiveRate, U, g, energyNorm]; ring

/-- Optimizing the unconditional cutoff improves the exponent of
1+log log T to 1+d/(d+4) for distinct prime bases. -/
theorem eventually_distinct_prime_adaptive_signed_rate {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ, Summable (energy a) →
      ‖signedError T (primeHom p) a‖ ≤ C * energyNorm a * adaptiveRate (cubeExponent d) T :=
  adaptive_signed_of_scale p (fun i => (hp i).pos) _ _ 2 (cubeConstant_pos d) (by norm_num)
    (fun hT hL hA hQ hc he a ha => signedError_le_cube_height_parameter p hp hinj hT hL hA hQ hc he a ha)

/-- The same optimization gives exponent six fifths in the slow factor
for every fixed vector of positive integers. -/
theorem eventually_integer_base_adaptive_signed_rate {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ, Summable (energy a) →
      ‖signedError T (primeHom p) a‖ ≤ C * energyNorm a * adaptiveRate (1 / 5) T := by
  classical
  by_cases h : ∃ i, 1 < p i
  · obtain ⟨i, hi⟩ := h
    exact adaptive_signed_of_scale p hp _ _ 50 (axisConstant_pos d) (by norm_num)
      (fun hT hL hA hQ hc he a ha => signedError_le_fifth_parameter p i hi hT hL hA hQ hc he a ha)
  · have hone (i) : p i = 1 := by have := hp i; have := not_lt.mp (not_exists.mp h i); omega
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_effectiveHeight_scale, effectiveHeight_tendsto_atTop.eventually_ge_atTop 1]
      with T hg hU a ha
    rw [signedError_all_one p hone, norm_zero]
    have hN : 0 ≤ energyNorm a := Real.sqrt_nonneg _
    have hrate : 0 ≤ adaptiveRate (1 / 5) T := div_nonneg (zero_le_one.trans hg.1)
      (Real.rpow_nonneg (zero_le_one.trans hU) _)
    positivity

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
