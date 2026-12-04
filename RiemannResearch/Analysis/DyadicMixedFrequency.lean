import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Prime.Basic
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.MontgomeryAllPairWordRounding
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Dyadic denominators give reduced nonintegral rational frequencies on both sides
of zero. The frequency error is independent of the target and the numerator is
polynomially bounded on a fixed scaled Fourier band. -/

namespace RiemannResearch.Analysis.DyadicMixedFrequency

noncomputable section

/-- The denominator is at least two. -/
def denominator (k : ℕ) : ℕ := 2 ^ (k + 1)

/-- Nearest odd integer to the scaled exponential, with upward choice at a tie. -/
def oddNumerator (k : ℕ) (x : ℝ) : ℕ :=
  2 * ⌊((2 ^ k : ℕ) : ℝ) * Real.exp (abs x)⌋₊ + 1

/-- The reciprocal handles negative frequencies. -/
def roundedRatio (k : ℕ) (x : ℝ) : ℕ × ℕ :=
  if 0 ≤ x then (oddNumerator k x, denominator k) else (denominator k, oddNumerator k x)

theorem denominator_gt_one (k : ℕ) : 1 < denominator k := by
  have h : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
  rw [denominator, pow_succ]
  omega

theorem oddNumerator_spec (k : ℕ) (x : ℝ) :
    denominator k < oddNumerator k x ∧
    (oddNumerator k x).Coprime (denominator k) ∧
    |(oddNumerator k x : ℝ) - (denominator k : ℝ) * Real.exp (abs x)| ≤ 1 := by
  let q : ℕ := 2 ^ k
  let y : ℝ := (q : ℝ) * Real.exp (abs x)
  have he : 1 ≤ Real.exp (abs x) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (abs_nonneg _)
  have hqy : (q : ℝ) ≤ y := by
    dsimp [y]
    simpa using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q : 0 ≤ (q : ℝ))
  have hf : q ≤ ⌊y⌋₊ := Nat.le_floor hqy
  have hy : 0 ≤ y := (Nat.cast_nonneg q).trans hqy
  have ha := Nat.floor_le hy
  have hb := Nat.lt_floor_add_one y
  have hn : oddNumerator k x = 2 * ⌊y⌋₊ + 1 := rfl
  have hd : denominator k = 2 * q := by simp [q, denominator, pow_succ, mul_comm]
  refine ⟨by rw [hn, hd]; omega, ?_, ?_⟩
  · have ho : Odd (oddNumerator k x) := ⟨⌊y⌋₊, hn⟩
    exact (Nat.coprime_two_right.mpr ho).pow_right (k + 1)
  · rw [hn, hd, abs_le]
    push_cast
    dsimp [y] at ha hb
    constructor <;> linarith

private theorem log_sub_le_of_close {a b d : ℝ} (hd : 0 < d)
    (hb : d ≤ b) (ha : 0 < a) (hab : a - b ≤ 1) :
    Real.log a - Real.log b ≤ 1 / d := by
  have hb' := hd.trans_le hb
  calc
    Real.log a - Real.log b = Real.log (a / b) := (Real.log_div ha.ne' hb'.ne').symm
    _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb')
    _ = (a-b)/b := by field_simp [hb'.ne']
    _ ≤ 1 / b := div_le_div_of_nonneg_right hab hb'.le
    _ ≤ 1 / d := one_div_le_one_div_of_le hd hb

theorem roundedRatio_spec (k : ℕ) (x : ℝ) :
    1 < (roundedRatio k x).1 ∧ 1 < (roundedRatio k x).2 ∧
    (roundedRatio k x).1.Coprime (roundedRatio k x).2 ∧
    |Real.log ((roundedRatio k x).1 : ℝ) - Real.log ((roundedRatio k x).2 : ℝ) - x| ≤
      1 / (denominator k : ℝ) := by
  obtain ⟨hlt, hcop, hclose⟩ := oddNumerator_spec k x
  have hd := denominator_gt_one k
  have hD : 0 < (denominator k : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans hd)
  have hN : (denominator k : ℝ) ≤ (oddNumerator k x : ℝ) := by exact_mod_cast hlt.le
  have he : 1 ≤ Real.exp (abs x) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (abs_nonneg _)
  have hX : (denominator k : ℝ) ≤ (denominator k : ℝ) * Real.exp (abs x) := by
    simpa using mul_le_mul_of_nonneg_left he hD.le
  have hu := log_sub_le_of_close hD hX (hD.trans_le hN) (abs_le.mp hclose).2
  have hl := log_sub_le_of_close hD hN (hD.trans_le hX) (by linarith [(abs_le.mp hclose).1] :
    (denominator k : ℝ) * Real.exp (abs x) - (oddNumerator k x : ℝ) ≤ 1)
  rw [Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp] at hu hl
  by_cases hx : 0 ≤ x
  · simp only [roundedRatio, if_pos hx, Prod.fst, Prod.snd]
    rw [abs_of_nonneg hx] at hu hl
    refine ⟨hd.trans hlt, hd, hcop, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith
  · simp only [roundedRatio, if_neg hx, Prod.fst, Prod.snd]
    rw [abs_of_neg (lt_of_not_ge hx)] at hu hl
    refine ⟨hd, hd.trans hlt, hcop.symm, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- For |v| ≤ B the numerator is at most Q T^B + 1, for every real T ≥ 1. -/
theorem numerator_le_on_scaled_band (k : ℕ) {T v B : ℝ} (hT : 1 ≤ T) (hv : |v| ≤ B) :
    (oddNumerator k (v * Real.log T) : ℝ) ≤ (denominator k : ℝ) * T ^ B + 1 := by
  have hl := Real.log_nonneg hT
  have hp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hh := (abs_le.mp (oddNumerator_spec k (v * Real.log T)).2.2).2
  have harg : |v * Real.log T| ≤ Real.log T * B := by
    rw [abs_mul, abs_of_nonneg hl, mul_comm (Real.log T) B]
    exact mul_le_mul_of_nonneg_right hv hl
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
    (Nat.cast_nonneg (denominator k) : 0 ≤ (denominator k : ℝ))
  rw [Real.rpow_def_of_pos hp]
  linarith

open MeasureTheory ActualZeroOrdinate OrdinateCollisionCertificate MontgomeryAllPairWordRounding

/-- Every dyadic approximant, including the value at target zero, is a
nonresonant reduced word for the rational Landau main term. -/
theorem roundedRatio_fmzMain_zero (k : ℕ) (x : ℝ) :
    rationalFMZMain (roundedRatio k x).1 (roundedRatio k x).2 = 0 := by
  let n := (roundedRatio k x).1
  let m := (roundedRatio k x).2
  obtain ⟨hn, hm, hc, _⟩ := roundedRatio_spec k x
  change 1 < n at hn
  change 1 < m at hm
  change n.Coprime m at hc
  have hmn : ¬ m ∣ n := by
    intro h
    have hd := Nat.dvd_gcd h (dvd_refl m)
    rw [hc.gcd_eq_one] at hd
    exact hm.ne' (Nat.dvd_one.mp hd)
  have hnm : ¬ n ∣ m := by
    intro h
    have hd := Nat.dvd_gcd (dvd_refl n) h
    rw [hc.gcd_eq_one] at hd
    exact hn.ne' (Nat.dvd_one.mp hd)
  change rationalFMZMain n m = 0
  unfold rationalFMZMain
  split_ifs with h₁ h₂
  · simp [rationalLandauMain_eq_vonMangoldt_div_sqrt hm.le h₁, hmn]
  · simp [rationalLandauMain_eq_vonMangoldt_div_sqrt hn.le h₂, hnm]
  · rfl

def frequency (k : ℕ) (x : ℝ) : ℝ :=
  Real.log ((roundedRatio k x).1 : ℝ) - Real.log ((roundedRatio k x).2 : ℝ)

theorem measurable_frequency (k : ℕ) : Measurable (frequency k) := by
  have hf : Measurable (fun x : ℝ => ⌊((2 ^ k : ℕ) : ℝ) * Real.exp (abs x)⌋₊) :=
    Nat.measurable_floor.comp
      (continuous_const.mul (Real.continuous_exp.comp continuous_abs)).measurable
  have hn : Measurable (fun x : ℝ => Real.log (oddNumerator k x : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => Real.log ((2 * n + 1 : ℕ) : ℝ))).comp hf
  have he : frequency k = fun x : ℝ => if 0 ≤ x then
      Real.log (oddNumerator k x : ℝ) - Real.log (denominator k : ℝ) else
      Real.log (denominator k : ℝ) - Real.log (oddNumerator k x : ℝ) := by
    funext x
    by_cases h : 0 ≤ x <;> simp [frequency, roundedRatio, h]
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (hn.sub measurable_const) (measurable_const.sub hn)

/-- Collision-subtracted Fourier energy, with occurrences retained, is
stable under the dyadic mixed-rational rounding for every integrable weight. -/
theorem integrated_dyadic_frequency_error {ι : Type*} [Fintype ι]
    (k : ℕ) (y : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) (hy : ∀ i j, |y i - y j| ≤ T)
    {w φ : ℝ → ℝ} (hw : Integrable w) (hφ : Measurable φ) :
    |(∫ v, w v * (Complex.normSq (occurrenceAmplitude y (φ v)) - (occurrenceCollision y : ℝ))) -
      (∫ v, w v * (Complex.normSq (occurrenceAmplitude y (frequency k (φ v))) -
        (occurrenceCollision y : ℝ)))| ≤
    (∫ v, |w v|) * ((Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ) *
      (T * (1 / (denominator k : ℝ)))) := by
  apply integrated_frequency_error y hy hT hw hφ ((measurable_frequency k).comp hφ)
  intro v
  rw [abs_sub_comm]
  exact (roundedRatio_spec k (φ v)).2.2.2

/-- At every target, even zero, the normalized actual ordinate sum at the
rounded frequency equals the centered FMZ remainder of its mixed word. -/
theorem dyadic_ordinate_eq_remainder (k : ℕ) (T x : ℝ) :
    ordinateSum T (frequency k x) / (T : ℂ) =
      centeredRationalOrdinate T (roundedRatio k x).1 (roundedRatio k x).2 / (T : ℂ) -
        rationalFMZMain (roundedRatio k x).1 (roundedRatio k x).2 := by
  have hs := (oddNumerator_spec k x).1
  have hd : (roundedRatio k x).1 ≠ (roundedRatio k x).2 := by
    by_cases hx : 0 ≤ x <;> simp [roundedRatio, hx, hs.ne, hs.ne']
  obtain ⟨hn, hm, _, _⟩ := roundedRatio_spec k x
  have hn' : ((roundedRatio k x).1 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans hn).ne'
  have hm' : ((roundedRatio k x).2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans hm).ne'
  simp [frequency, centeredRationalOrdinate, roundedRatio_fmzMain_zero, Real.log_div hn' hm', hd]

/-- One dyadic denominator works for the entire real frequency axis.
In particular, taking H = T^3 keeps Q between T^3 and 2 T^3. -/
theorem exists_denominator_between {H : ℝ} (hH : 1 ≤ H) :
    ∃ k : ℕ, H < (denominator k : ℝ) ∧ (denominator k : ℝ) ≤ 2 * H := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hH (show (1 : ℝ) < 2 by norm_num)
  refine ⟨k, by simpa [denominator] using hk', ?_⟩
  simpa [denominator, pow_succ, mul_comm] using mul_le_mul_of_nonneg_left hk (by norm_num : 0 ≤ (2 : ℝ))

end

end RiemannResearch.Analysis.DyadicMixedFrequency
