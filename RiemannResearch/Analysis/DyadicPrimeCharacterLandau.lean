/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicPointFrequency
import RiemannResearch.Analysis.RationalLandauMovingBand

/-! # Sharp dyadic characters at rational prime words

Landau's main term at an integer is supported on powers of one prime. We
retain that term and all horizontal marks before taking norms. The existing
signed rectangular contour provides the exponent 5/2 unconditionally.
The exponent 1/2 is an explicit published input in this file. It follows
from Gonek, A Formula of Landau and Mean Values of ζ(s), Theorem 1 (1985),
https://www.sas.rochester.edu/mth/people/faculty/gonek-steve/assets/pdf/8-landau-form.pdf.
For x = A/B ≥ 2 the distance to a different integer is at least 1/B.
The cited theorem controls the marked amplitude without RH.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology ArithmeticFunction
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open ActualZeroOrdinate DyadicZeroWasserstein MontgomeryPrimeTrace PrimeCountingWindow

/-- The numerator and denominator encode every signed Fourier character. -/
def wordNumerator (p q : ℕ) (m n : ℤ) : ℕ := p ^ m.toNat * q ^ n.toNat

def wordDenominator (p q : ℕ) (m n : ℤ) : ℕ := wordNumerator p q (-m) (-n)

theorem characterLog_eq_log_ratio {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (m n : ℤ) :
    characterLog p q m n =
      Real.log ((wordNumerator p q m n : ℝ) / (wordDenominator p q m n : ℝ)) := by
  have hi (k : ℤ) : (k.toNat : ℝ) - ((-k).toNat : ℝ) = (k : ℝ) := by
    exact_mod_cast (show (k.toNat : ℤ) - ((-k).toNat : ℤ) = k by omega)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold characterLog wordDenominator wordNumerator
  push_cast
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  rw [← hi m, ← hi n]
  ring

theorem exp_characterLog_eq_word {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (m n : ℤ) :
    Real.exp (characterLog p q m n) =
      (wordNumerator p q m n : ℝ) / (wordDenominator p q m n : ℝ) := by
  rw [characterLog_eq_log_ratio hp hq, Real.exp_log]
  unfold wordDenominator wordNumerator
  positivity

theorem prime_word_mem_band_iff {T : ℝ} (hT : 1 < T) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (m n : ℤ) :
    characterFrequency T p q m n ∈ Icc (-1 : ℝ) 1 ↔
      T⁻¹ ≤ (wordNumerator p q m n : ℝ) / (wordDenominator p q m n : ℝ) ∧
      (wordNumerator p q m n : ℝ) / (wordDenominator p q m n : ℝ) ≤ T := by
  rw [character_mem_band_iff hT, exp_characterLog_eq_word hp.pos hq.pos]

/-- The reflected Landau amplitude and the horizontal correction, both with the dyadic endpoints. -/
def markedAmplitude (T v : ℝ) : ℂ := landauSum (2 * T) v - landauSum T v

def horizontalCorrection (T v : ℝ) : ℂ :=
  ∑ ρ ∈ (zerosIn_finite T (2 * T)).toFinset, (zeroMult ρ : ℂ) * ZeroOrdinate.phase v ρ.im *
    ((Real.cosh (v * (ρ.re - 1 / 2)) : ℂ) - 1)

theorem markedAmplitude_eq_contour_add_correction {T : ℝ} (hT : 1 ≤ T) (v : ℝ) :
    markedAmplitude T v = contourAmplitude T v + horizontalCorrection T v := by
  classical
  have ht : 0 ≤ T := by linarith
  have htt : T ≤ 2 * T := by linarith
  rw [markedAmplitude, landauSum_sub_eq_reflected_window_sum T (2 * T) v ht htt,
    contourAmplitude, ordinateAbelAmplitude_primePrefix (by linarith : 1 ≤ 2 * T),
    ordinateAbelAmplitude_primePrefix hT, ordinateSum, ordinateSum,
    sum_sub_eq_window_sum T (2 * T) ht htt, horizontalCorrection, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  ring

def BlockOnLine (T : ℝ) : Prop := ∀ ρ ∈ zerosIn T (2 * T), ρ.re = 1 / 2

theorem blockOnLine_of_RH (h : RiemannHypothesis) (T : ℝ) : BlockOnLine T :=
  fun _ hz => RH_implies_on_line h hz.1

theorem horizontalCorrection_of_blockOnLine {T : ℝ} (h : BlockOnLine T) (v : ℝ) :
    horizontalCorrection T v = 0 := by
  classical
  unfold horizontalCorrection
  apply Finset.sum_eq_zero
  intro ρ hρ
  simp [h ρ ((zerosIn_finite T (2 * T)).mem_toFinset.mp hρ)]

/-- A mixed numerator has two distinct prime divisors. -/
theorem not_prime_pow_two_prime_powers {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hr : 0 < r) (hs : 0 < s) : ¬ IsPrimePow (p ^ r * q ^ s) := by
  intro h
  obtain ⟨k, e, hk, _, he⟩ := (isPrimePow_nat_iff _).mp h
  have h1 : p ∣ k ^ e := by
    rw [he]
    exact (dvd_pow_self p hr.ne').trans (dvd_mul_right _ _)
  have h2 : q ∣ k ^ e := by
    rw [he]
    exact (dvd_pow_self q hs.ne').trans (dvd_mul_left _ _)
  have hpk := hp.dvd_of_dvd_pow h1
  have hqk := hq.dvd_of_dvd_pow h2
  have hp' : p = k := (hk.eq_one_or_self_of_dvd p hpk).resolve_left hp.ne_one
  have hq' : q = k := (hk.eq_one_or_self_of_dvd q hqk).resolve_left hq.ne_one
  exact hpq (hp'.trans hq'.symm)

theorem mixed_integer_main_zero {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hr : 0 < r) (hs : 0 < s) :
    rationalLandauMain (p ^ r * q ^ s) 1 = 0 := by
  have hv : 1 < p ^ r * q ^ s :=
    (one_lt_pow₀ hp.one_lt hr.ne').trans_le (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (by norm_num) hv]
  simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    (not_prime_pow_two_prime_powers hp hq hpq hr hs)]

theorem mixed_quotient_main_zero {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hs : 0 < s) (hlt : q ^ s < p ^ r) :
    rationalLandauMain (p ^ r) (q ^ s) = 0 := by
  have hn : ¬ q ^ s ∣ p ^ r := by
    intro h
    have hqp := hq.dvd_of_dvd_pow ((dvd_pow_self q hs.ne').trans h)
    exact hpq ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one).symm
  rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (pow_pos hq.pos _) hlt, if_neg hn]

theorem prime_axis_main {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    rationalLandauMain (p ^ r) 1 =
      Real.log p / ((2 * Real.pi) * Real.sqrt ((p ^ r : ℕ) : ℝ)) := by
  rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (by norm_num)
    (one_lt_pow₀ hp.one_lt hr.ne')]
  simp [ArithmeticFunction.vonMangoldt_apply_pow hr.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- A uniform bound on the centered prefix remainder, with its arithmetic exponent. -/
def RationalLandauBound (e : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ A B : ℕ, 1 ≤ B → 2 * B ≤ A →
    (A : ℝ) / B ≤ T →
    ‖landauSum T (Real.log ((A : ℝ) / B)) + ((T * rationalLandauMain A B : ℝ) : ℂ)‖ ≤
      K * ((A : ℝ) * B) ^ e * (Real.log T) ^ 2

/-- This weaker exponent is supplied by the project's actual signed contour theorem. -/
theorem rationalLandauBound_five_halves : RationalLandauBound (5 / 2) := by
  obtain ⟨K, hK, hh⟩ := eventually_rational_landau_height_ratio_bound
  refine ⟨K, hK, ?_⟩
  filter_upwards [hh, eventually_gt_atTop (1 : ℝ)] with T hT ht A B hB hAB _
  have ht0 := zero_lt_one.trans ht
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have haa : 0 < (A : ℝ) := by linarith
  have hba : 0 < (B : ℝ) := by linarith
  have hx := hT A B hB (by omega)
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hx
  have hx' := (div_le_div_iff_of_pos_right ht0).mp hx
  have hlog : Real.log ((A : ℝ) / B) ≤ Real.log ((A : ℝ) * B) := by
    apply Real.log_le_log (div_pos haa hba)
    exact (div_le_self haa.le hb).trans (le_mul_of_one_le_right haa.le hb)
  have hpow : (A : ℝ) * Real.exp (3 * Real.log ((A : ℝ) / B) / 2) ≤
      ((A : ℝ) * B) ^ (5 / 2 : ℝ) := by
    calc
      _ ≤ ((A : ℝ) * B) * Real.exp (3 * Real.log ((A : ℝ) * B) / 2) := by
        apply mul_le_mul (le_mul_of_one_le_right haa.le hb) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (mul_nonneg haa.le hba.le)
      _ = _ := by
        rw [Real.rpow_def_of_pos (mul_pos haa hba)]
        conv_lhs => lhs; rw [← Real.exp_log (mul_pos haa hba)]
        rw [← Real.exp_add]
        congr 1
        ring
  exact hx'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK.le) (sq_nonneg _))

/-- The signed main term of a dyadic block has length T. -/
def blockResidual (T : ℝ) (A B : ℕ) : ℂ :=
  markedAmplitude T (Real.log ((A : ℝ) / B)) + ((T * rationalLandauMain A B : ℝ) : ℂ)

theorem dyadic_landau_bound {e : ℝ} (h : RationalLandauBound e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ A B : ℕ, 1 ≤ B → 2 * B ≤ A → (A : ℝ) / B ≤ T →
      ‖blockResidual T A B‖ ≤ K * ((A : ℝ) * B) ^ e * (Real.log T) ^ 2 := by
  obtain ⟨K, hK, hh⟩ := h
  obtain ⟨H, hH⟩ := eventually_atTop.1 hh
  refine ⟨5 * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (2 : ℝ)] with T hTH ht A B hB hAB hX
  let v := Real.log ((A : ℝ) / B)
  let l := rationalLandauMain A B
  let M := K * ((A : ℝ) * B) ^ e
  have hm : 0 ≤ M := mul_nonneg hK.le (Real.rpow_nonneg (by positivity) _)
  have h1 := hH T hTH A B hB hAB hX
  have h2 := hH (2 * T) (by linarith) A B hB hAB (by linarith)
  have hl : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hl' : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0)]
    linarith [Real.log_le_log (by norm_num : 0 < (2 : ℝ)) ht]
  have he : blockResidual T A B = (landauSum (2 * T) v + ↑((2 * T) * l)) -
      (landauSum T v + ↑(T * l)) := by
    unfold blockResidual markedAmplitude
    dsimp only [v, l]
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖landauSum (2 * T) v + ↑((2 * T) * l)‖ + ‖landauSum T v + ↑(T * l)‖ :=
      norm_sub_le _ _
    _ ≤ M * (Real.log (2 * T)) ^ 2 + M * (Real.log T) ^ 2 := add_le_add h2 h1
    _ ≤ M * (2 * Real.log T) ^ 2 + M * (Real.log T) ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hl' 2) hm) le_rfl
    _ = _ := by dsimp only [M]; ring

/-- Root-count scale at which pointwise squared powers have a finite nonzero limit. -/
def scaledNorm (T : ℝ) (z : ℂ) : ℝ := ‖z‖ / Real.sqrt (mass T)

theorem scaledNorm_nonneg (T : ℝ) (z : ℂ) : 0 ≤ scaledNorm T z :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem scaledNorm_tendsto_of_power_bound {z : ℝ → ℂ} {θ K : ℝ}
    (hθ : θ < 1 / 2) (hK : 0 ≤ K)
    (hz : ∀ᶠ T : ℝ in atTop, ‖z T‖ ≤ K * T ^ θ * (Real.log T) ^ 2) :
    Tendsto (fun T => scaledNorm T (z T)) atTop (𝓝 0) := by
  obtain ⟨d, D, hd, _, hD⟩ := dyadic_mass_bounds
  have hf : Tendsto (fun T : ℝ => (Real.log T) ^ 2 / T ^ (1 / 2 - θ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (sub_pos.mpr hθ)).tendsto_div_nhds_zero
  have hh := hf.const_mul (K / Real.sqrt d)
  rw [mul_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun T => scaledNorm_nonneg T _) _ hh
  filter_upwards [hz, hD, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with T hb hM hl ht
  have ht0 := zero_lt_one.trans ht
  have hdT := mul_pos hd ht0
  have hdM : d * T ≤ mass T := (le_mul_of_one_le_right hdT.le hl).trans hM.1
  have hp : T ^ θ * T ^ (1 / 2 - θ) = T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht0, show θ + (1 / 2 - θ) = 1 / 2 by ring]
  have hd0 := Real.sqrt_pos.mpr hd
  have htθ := Real.rpow_pos_of_pos ht0 θ
  have htθ' := Real.rpow_pos_of_pos ht0 (1 / 2 - θ)
  calc
    _ ≤ (K * T ^ θ * (Real.log T)^2) / Real.sqrt (d * T) :=
      div_le_div₀ (by positivity) hb (Real.sqrt_pos.mpr hdT) (Real.sqrt_le_sqrt hdM)
    _ = _ := by
      rw [Real.sqrt_mul hd.le, Real.sqrt_eq_rpow T, ← hp]
      field_simp [hd0.ne', htθ.ne', htθ'.ne']

/-- A rational mode is compared on its numerator times denominator budget.
No RH or assertion that the underlying zeros lie on the line is used. -/
theorem blockResidual_scaled_tendsto {e s : ℝ} (h : RationalLandauBound e)
    (hbudget : e * s < 1 / 2) (A B : ℝ → ℕ)
    (hsize : ∀ᶠ T : ℝ in atTop, 1 ≤ B T ∧ 2 * B T ≤ A T ∧ (A T : ℝ) / B T ≤ T)
    (hg : Tendsto (fun T : ℝ => Real.log ((A T : ℝ) * B T) / Real.log T) atTop (𝓝 s)) :
    Tendsto (fun T => scaledNorm T (blockResidual T (A T) (B T))) atTop (𝓝 0) := by
  obtain ⟨K, hK, hh⟩ := dyadic_landau_bound h
  let θ := (e * s + 1 / 2) / 2
  have h1 : e * s < θ := by dsimp [θ]; linarith
  have h2 : θ < 1 / 2 := by dsimp [θ]; linarith
  apply scaledNorm_tendsto_of_power_bound h2 hK.le
  filter_upwards [hh, hsize, (hg.const_mul e).eventually_le_const h1,
    eventually_gt_atTop (1 : ℝ)] with T he hs ht hT
  have hb : 0 < (B T : ℝ) := by exact_mod_cast (show 0 < B T by omega)
  have ha : 0 < (A T : ℝ) := by exact_mod_cast (show 0 < A T by omega)
  have hmul : ((A T : ℝ) * B T) ^ e ≤ T ^ θ := by
    rw [Real.rpow_def_of_pos (mul_pos ha hb), Real.rpow_def_of_pos (zero_lt_one.trans hT)]
    apply Real.exp_le_exp.mpr
    have hle : e * Real.log ((A T : ℝ) * B T) / Real.log T ≤ θ := by
      simpa only [mul_div_assoc] using ht
    linarith [(div_le_iff₀ (Real.log_pos hT)).mp hle]
  exact (he (A T) (B T) hs.1 hs.2.1 hs.2.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hK.le) (sq_nonneg _))

#print axioms markedAmplitude_eq_contour_add_correction
#print axioms mixed_integer_main_zero
#print axioms mixed_quotient_main_zero
#print axioms rationalLandauBound_five_halves
#print axioms blockResidual_scaled_tendsto
end RiemannResearch.Analysis.DyadicSignedPairRemainder
