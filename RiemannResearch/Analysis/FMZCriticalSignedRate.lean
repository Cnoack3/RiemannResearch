import RiemannResearch.Analysis.FMZSignedCriticalBlock
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform signed convergence on the bare critical Sobolev ball

A single nonconstant coordinate supplies a translated line of Fourier modes.
Taking a block of radius comparable to the four-fifths power of log T yields
a uniform power saving. The unconditional horizontal estimate costs a squared
log-log factor. Exact constant characters are removed for every integer base.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

/-- The bounded-bias and uncentered-count terms balance on a radius of order
x⁴ when log T = x⁵. This estimate is independent of the speed of the
horizontal comparison. -/
theorem fifth_scale {x A b B E H r : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hH : 0 ≤ H) (hcount : H ≤ A * x ^ 5)
    (hE5 : E * x ^ 5 ≤ B) (hl : x ^ 4 ≤ r) (hu : r ≤ 2 * x ^ 4) :
    let V := (A + b + 50 * B) / x
    H ^ 2 ≤ V ^ 2 * r ^ 3 ∧ b + E * (1 + 4 * r) ^ 2 ≤ V * r := by
  let V := (A + b + 50 * B) / x
  have hx0 := zero_lt_one.trans_le hx
  have hr1 : 1 ≤ r := (one_le_pow₀ hx).trans hl
  have hx4 : x ≤ x ^ 4 := by
    calc
      x = x ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  have hxr := hx4.trans hl
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hVA : A ≤ V * x := by
    dsimp [V]
    rw [div_mul_cancel₀ _ hx0.ne']
    linarith
  constructor
  · calc
      H ^ 2 ≤ ((V * x) * x ^ 5) ^ 2 := pow_le_pow_left₀ hH
        (hcount.trans (mul_le_mul_of_nonneg_right hVA (pow_nonneg hx0.le _))) 2
      _ = V ^ 2 * (x ^ 4) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 3) (sq_nonneg V)
  · have hEs : 25 * E * r * x ≤ 50 * B := by
      calc
        _ ≤ 25 * E * (2 * x ^ 4) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) hx0.le
        _ = 50 * (E * x ^ 5) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE5 (by norm_num)
    have hq : E * (1 + 4 * r) ^ 2 ≤ E * (5 * r) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hE
    change _ ≤ ((A + b + 50 * B) / x) * r
    rw [div_mul_eq_mul_div, le_div_iff₀ hx0]
    nlinarith only [mul_le_mul_of_nonneg_right hq hx0.le, mul_le_mul_of_nonneg_right hEs hr0,
      mul_le_mul_of_nonneg_left hxr hb, mul_nonneg hA hr0]

/-- A numerical finite-height version of the signed estimate. Q bounds the
quadratic remainder after multiplication by log T. -/
theorem signedError_le_fifth_parameter {d : ℕ} (p : Fin d → ℕ) (i : Fin d) (hi : 1 < p i)
    {T L A Q : ℝ} (hT : 0 < T) (hL : 1 ≤ L) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hcount : ‖rawMode T 0‖ ≤ A * L)
    (herr : ∀ k, ‖signedMode T (primeHom p k)‖ ≤ (Q / L) * (1 + ‖k‖) ^ 2)
    (a : Mode d → ℂ) (ha : Summable (energy a)) :
    ‖signedError T (primeHom p) a‖ ≤ axisConstant d *
      ((A + 1 / (Real.pi * Real.exp 1) + 50 * Q) / L ^ (1 / 5 : ℝ)) * energyNorm a := by
  let x := L ^ (1 / 5 : ℝ)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hx : 1 ≤ x := Real.one_le_rpow hL (by norm_num)
  have hpow : x ^ 5 = L := by
    change (L ^ (1 / 5 : ℝ)) ^ 5 = L
    rw [← Real.rpow_natCast (L ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul hL0.le]
    norm_num
  let h := ⌊x ^ 4⌋₊ + 1
  have hh : 1 ≤ h := Nat.le_add_left 1 _
  have hl : x ^ 4 ≤ (h : ℝ) := by
    dsimp only [h]
    push_cast
    exact (Nat.lt_floor_add_one (x ^ (4 : ℕ))).le
  have hu : (h : ℝ) ≤ 2 * x ^ 4 := by
    change ((⌊x ^ 4⌋₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ x ^ 4), one_le_pow₀ hx (n := 4)]
  have hb : 0 ≤ 1 / (Real.pi * Real.exp 1) := by positivity
  have hE := div_nonneg hQ hL0.le
  have H := fifth_scale hx hA hb hQ hE (norm_nonneg (rawMode T 0))
    (by simpa only [hpow] using hcount) (by rw [hpow, div_mul_cancel₀ _ hL0.ne']) hl hu
  apply signedError_le_axis_scale hh p i hi hT hE (by positivity) herr H.1 H.2 a ha

theorem signedError_le_fifth {d : ℕ} (p : Fin d → ℕ) (i : Fin d) (hi : 1 < p i)
    {T A Q : ℝ} (hT : 0 < T) (hL : 1 ≤ Real.log T) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hcount : ‖rawMode T 0‖ ≤ A * Real.log T)
    (herr : ∀ k, ‖signedMode T (primeHom p k)‖ ≤ (Q / Real.log T) * (1 + ‖k‖) ^ 2)
    (a : Mode d → ℂ) (ha : Summable (energy a)) :
    ‖signedError T (primeHom p) a‖ ≤ axisConstant d *
      ((A + 1 / (Real.pi * Real.exp 1) + 50 * Q) / (Real.log T) ^ (1 / 5 : ℝ)) * energyNorm a :=
  signedError_le_fifth_parameter p i hi hT hL hA hQ hcount herr a ha

def criticalSignedRate (T : ℝ) : ℝ :=
  (1 + (Real.log (Real.log T)) ^ 2) / (Real.log T) ^ (1 / 5 : ℝ)

theorem criticalSignedRate_tendsto_zero : Tendsto criticalSignedRate atTop (𝓝 0) := by
  have hs := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 5)
  have h1 := hs.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hc := isLittleO_log_rpow_rpow_atTop (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 5)
  have h0 := hc.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  unfold criticalSignedRate
  simpa only [Function.comp_def, add_div, Real.rpow_two, Real.rpow_zero, add_zero] using
    h0.add h1

theorem signedError_all_one {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, p i = 1)
    (T : ℝ) (a : Mode d → ℂ) : signedError T (primeHom p) a = 0 := by
  have hv (k : Mode d) : primeHom p k = 0 := by
    simp [primeHom, angularHom, angularFrequency, hp]
  simp [signedError, centeredOrbitTest, hv, mainMode, orient, ActualZeroOrdinate.sum]

/-- The bare critical unit ball has a uniform signed power saving for each
fixed vector of positive integers, including vectors with exact relations.
The squared log-log factor comes from the unconditional horizontal moment. -/
theorem eventually_prime_critical_signed_rate {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ, Summable (energy a) →
      ‖signedError T (primeHom p) a‖ ≤ C * energyNorm a * criticalSignedRate T := by
  classical
  by_cases hactive : ∃ i, 1 < p i
  · obtain ⟨i, hi⟩ := hactive
    obtain ⟨A, hA, hcount⟩ := exists_normalized_ordinate_bound
    obtain ⟨K, hK, hbound⟩ := eventually_prime_mode_loglog p hp
    let b := 1 / (Real.pi * Real.exp 1)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    refine ⟨axisConstant d * (A + b + 50 * K), mul_pos (axisConstant_pos d) (by positivity), ?_⟩
    filter_upwards [hbound, eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with T hmode hT hL a ha
    let l := Real.log (Real.log T)
    have hs (k : Mode d) : ‖signedMode T (primeHom p k)‖ ≤
        (K * l ^ 2 / Real.log T) * (1 + ‖k‖) ^ 2 := by
      let u := angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) k
      change ‖ordinateMode T u - mainMode u‖ ≤ _
      simpa only [horizontalLogRate, l, u, mul_div_assoc] using hmode k
    have h := signedError_le_fifth p i hi (by linarith : 0 < T) hL hA.le
      (mul_nonneg hK.le (sq_nonneg l)) (hcount T 0 hT) hs a ha
    refine h.trans ?_
    have hcoef : A + b + 50 * (K * l ^ 2) ≤ (A + b + 50 * K) * (1 + l ^ 2) := by
      nlinarith only [hK.le, mul_nonneg (add_nonneg hA.le hb) (sq_nonneg l)]
    have he : 0 ≤ energyNorm a := Real.sqrt_nonneg _
    have hden : 0 ≤ (Real.log T) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hL) _
    calc
      _ ≤ axisConstant d * (((A + b + 50 * K) * (1 + l ^ 2)) /
          (Real.log T) ^ (1 / 5 : ℝ)) * energyNorm a := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hcoef hden) (axisConstant_pos d).le) he
      _ = _ := by unfold criticalSignedRate; dsimp only [l, b]; ring
  · have hone (i) : p i = 1 := by have := hp i; have := not_lt.mp (not_exists.mp hactive i); omega
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hL a ha
    rw [signedError_all_one p hone, norm_zero]
    have he : 0 ≤ energyNorm a := Real.sqrt_nonneg _
    unfold criticalSignedRate
    positivity

/-- The finite integer-base FMZ endpoint at bare critical energy, with every
zero-frequency character removed and each actual zero counted with multiplicity. -/
theorem primeVector_critical_limit_unconditional {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (a : Mode d → ℂ) (ha : Summable (energy a)) :
    let v := GeneralFrequencyFMZ.angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi))
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a v ρ.im) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (v k))) := by
  obtain ⟨C, _, h⟩ := eventually_prime_critical_signed_rate p hp
  apply tendsto_sub_nhds_zero_iff.1
  apply squeeze_zero_norm' (h.mono (fun _ hT => hT a ha))
  simpa only [mul_zero] using criticalSignedRate_tendsto_zero.const_mul (C * energyNorm a)

/-- info: 'RiemannResearch.Analysis.FMZQuantitativeEndpoint.primeVector_critical_limit_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeVector_critical_limit_unconditional

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
