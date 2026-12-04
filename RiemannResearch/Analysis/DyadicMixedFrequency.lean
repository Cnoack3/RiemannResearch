import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Prime.Basic
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.CoprimeRatioPrimeWord
import RiemannResearch.Analysis.MontgomeryAllPairWordRounding
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Dyadic denominators give reduced nonintegral rational frequencies on both sides
of zero. Consecutive odd numerators bracket each target in logarithmic frequency,
including zero. Their logarithmic width is at most 2/(Q−1). -/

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

/-- Index of the odd integer immediately below the scaled exponential.
An exact odd hit uses that odd integer as the lower endpoint. -/
def bracketIndex (k : ℕ) (x : ℝ) : ℕ :=
  ⌊((denominator k : ℝ) * Real.exp |x| - 1) / 2⌋₊

def lowerOdd (k : ℕ) (x : ℝ) : ℕ := 2 * bracketIndex k x + 1

theorem lowerOdd_spec (k : ℕ) (x : ℝ) :
    denominator k ≤ lowerOdd k x + 1 ∧
    (lowerOdd k x : ℝ) ≤ (denominator k : ℝ) * Real.exp |x| ∧
    (denominator k : ℝ) * Real.exp |x| < (lowerOdd k x : ℝ) + 2 := by
  have he : 1 ≤ Real.exp |x| := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (abs_nonneg x)
  have hD : (1 : ℝ) < denominator k := by exact_mod_cast denominator_gt_one k
  have hy : (denominator k : ℝ) ≤ (denominator k : ℝ) * Real.exp |x| := by
    simpa using mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg (denominator k) : 0 ≤ (denominator k : ℝ))
  have hnon : 0 ≤ ((denominator k : ℝ) * Real.exp |x| - 1) / 2 := by linarith
  have h₁ : (bracketIndex k x : ℝ) ≤ _ := Nat.floor_le hnon
  have h₂ := Nat.lt_floor_add_one (((denominator k : ℝ) * Real.exp |x| - 1) / 2)
  change _ < (bracketIndex k x : ℝ) + 1 at h₂
  have hn : (lowerOdd k x : ℝ) = 2 * (bracketIndex k x : ℝ) + 1 := by simp [lowerOdd]
  have hl : (lowerOdd k x : ℝ) ≤ (denominator k : ℝ) * Real.exp |x| := by linarith
  have hu : (denominator k : ℝ) * Real.exp |x| < (lowerOdd k x : ℝ) + 2 := by linarith
  have hd : denominator k < lowerOdd k x + 2 := by exact_mod_cast hy.trans_lt hu
  exact ⟨by omega, hl, hu⟩

/-- Lower and upper logarithmic nodes, with their order reversed on taking reciprocals. -/
def bracketRatio (k : ℕ) (upper : Bool) (x : ℝ) : ℕ × ℕ :=
  if 0 ≤ x then
    (if upper then lowerOdd k x + 2 else lowerOdd k x, denominator k)
  else
    (denominator k, if upper then lowerOdd k x else lowerOdd k x + 2)

def bracketFrequency (k : ℕ) (upper : Bool) (x : ℝ) : ℝ :=
  Real.log ((bracketRatio k upper x).1 : ℝ) - Real.log ((bracketRatio k upper x).2 : ℝ)

theorem bracketRatio_spec (k : ℕ) (hQ : 4 ≤ denominator k) (upper : Bool) (x : ℝ) :
    1 < (bracketRatio k upper x).1 ∧ 1 < (bracketRatio k upper x).2 ∧
      (bracketRatio k upper x).1.Coprime (bracketRatio k upper x).2 := by
  have hd := denominator_gt_one k
  have hn : 1 < lowerOdd k x := by have := (lowerOdd_spec k x).1; omega
  have hn' : 1 < lowerOdd k x + 2 := by omega
  have ho : Odd (lowerOdd k x) := ⟨bracketIndex k x, rfl⟩
  have ho' : Odd (lowerOdd k x + 2) := ⟨bracketIndex k x + 1, by unfold lowerOdd; omega⟩
  have hc : (lowerOdd k x).Coprime (denominator k) :=
    (Nat.coprime_two_right.mpr ho).pow_right (k + 1)
  have hc' : (lowerOdd k x + 2).Coprime (denominator k) :=
    (Nat.coprime_two_right.mpr ho').pow_right (k + 1)
  by_cases hx : 0 ≤ x
  · cases upper
    · simpa only [bracketRatio, if_pos hx, Bool.false_eq_true, if_false] using
        And.intro hn (And.intro hd hc)
    · simpa only [bracketRatio, if_pos hx, if_true] using And.intro hn' (And.intro hd hc')
  · cases upper
    · simpa only [bracketRatio, if_neg hx, Bool.false_eq_true, if_false] using
        And.intro hd (And.intro hn' hc'.symm)
    · simpa only [bracketRatio, if_neg hx, if_true] using And.intro hd (And.intro hn hc.symm)

/-- Both coordinates of either reduced pair are nonresonant, including the zero cell. -/
theorem bracketRatio_fmzMain_zero (k : ℕ) (hQ : 4 ≤ denominator k) (upper : Bool) (x : ℝ) :
    rationalFMZMain (bracketRatio k upper x).1 (bracketRatio k upper x).2 = 0 :=
  ActualInfinitePrimeTorus.mixedRatio_fmzMain
    ⟨bracketRatio k upper x, bracketRatio_spec k hQ upper x⟩

theorem bracketRatio_zero (k : ℕ) :
    bracketRatio k false 0 = (denominator k - 1, denominator k) ∧
      bracketRatio k true 0 = (denominator k + 1, denominator k) := by
  obtain ⟨h, hl, _⟩ := lowerOdd_spec k 0
  simp only [abs_zero, Real.exp_zero, mul_one] at hl
  have hu : lowerOdd k 0 ≤ denominator k := by exact_mod_cast hl
  have hd : denominator k = 2 * 2 ^ k := by simp [denominator, pow_succ, mul_comm]
  have hn : lowerOdd k 0 = 2 * bracketIndex k 0 + 1 := rfl
  have ha : lowerOdd k 0 = denominator k - 1 := by omega
  simp [bracketRatio, ha, show denominator k - 1 + 2 = denominator k + 1 by omega]

/-- At target zero each nonzero logarithmic node is within one reciprocal
denominator unit. -/
theorem bracketFrequency_zero_abs_le (k : ℕ) (hQ : 4 ≤ denominator k) (upper : Bool) :
    |bracketFrequency k upper 0| ≤ 1 / ((denominator k : ℝ) - 1) := by
  let D : ℝ := denominator k
  have hD : (4 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hQ
  have hd : 0 < D - 1 := by linarith
  have hclose {a : ℝ} (ha : D - 1 ≤ a) (hahi : a ≤ D + 1) :
      |Real.log a - Real.log D| ≤ 1 / (D - 1) := by
    have hu := log_sub_le_of_close hd (show D - 1 ≤ D by linarith) (hd.trans_le ha)
      (show a - D ≤ 1 by linarith)
    have hl := log_sub_le_of_close hd ha (show 0 < D by linarith) (show D - a ≤ 1 by linarith)
    exact abs_le.mpr ⟨by linarith, hu⟩
  have hminus : ((denominator k - 1 : ℕ) : ℝ) = D - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ denominator k), Nat.cast_one]
  cases upper
  · simp only [bracketFrequency, (bracketRatio_zero k).1, hminus]
    exact hclose le_rfl (by linarith)
  · simp only [bracketFrequency, (bracketRatio_zero k).2, Nat.cast_add, Nat.cast_one]
    exact hclose (by linarith) le_rfl

theorem bracketFrequency_spec (k : ℕ) (hQ : 4 ≤ denominator k) (x : ℝ) :
    bracketFrequency k false x ≤ x ∧ x ≤ bracketFrequency k true x ∧
    bracketFrequency k false x < bracketFrequency k true x ∧
    bracketFrequency k true x - bracketFrequency k false x ≤ 2 / ((denominator k : ℝ) - 1) := by
  obtain ⟨hmin, hlow, hhigh⟩ := lowerOdd_spec k x
  let n : ℝ := lowerOdd k x
  let D : ℝ := denominator k
  have hD : (4 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hQ
  have hD' : 0 < D := by linarith
  have hmin' : D ≤ n + 1 := by dsimp [D, n]; exact_mod_cast hmin
  have hn : 0 < n := by linarith
  have hn' : 0 < n + 2 := by linarith
  have hl := Real.strictMonoOn_log.monotoneOn hn (mul_pos hD' (Real.exp_pos _)) hlow
  have hu := Real.strictMonoOn_log (mul_pos hD' (Real.exp_pos _)) hn' hhigh
  change Real.log n ≤ Real.log (D * Real.exp |x|) at hl
  change Real.log (D * Real.exp |x|) < Real.log (n + 2) at hu
  rw [Real.log_mul hD'.ne' (Real.exp_pos _).ne', Real.log_exp] at hl hu
  have hstrict : Real.log n < Real.log (n + 2) :=
    Real.strictMonoOn_log hn hn' (by linarith)
  have hgap : Real.log (n + 2) - Real.log n ≤ 2 / (D - 1) := by
    rw [← Real.log_div hn'.ne' hn.ne']
    calc
      _ ≤ (n + 2) / n - 1 := Real.log_le_sub_one_of_pos (div_pos hn' hn)
      _ = 2 / n := by field_simp [hn.ne']; ring
      _ ≤ 2 / (D - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at hl hu
    simp only [bracketFrequency, bracketRatio, if_pos hx, Bool.false_eq_true, if_false, if_true,
      Nat.cast_add, Nat.cast_ofNat]
    change Real.log n - Real.log D ≤ x ∧ x ≤ Real.log (n + 2) - Real.log D ∧
      Real.log n - Real.log D < Real.log (n + 2) - Real.log D ∧
      (Real.log (n + 2) - Real.log D) - (Real.log n - Real.log D) ≤ 2 / (D - 1)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [abs_of_neg (lt_of_not_ge hx)] at hl hu
    simp only [bracketFrequency, bracketRatio, if_neg hx, Bool.false_eq_true, if_false, if_true,
      Nat.cast_add, Nat.cast_ofNat]
    change Real.log D - Real.log (n + 2) ≤ x ∧ x ≤ Real.log D - Real.log n ∧
      Real.log D - Real.log (n + 2) < Real.log D - Real.log n ∧
      (Real.log D - Real.log n) - (Real.log D - Real.log (n + 2)) ≤ 2 / (D - 1)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Logarithmic barycentric weight assigned to the upper frequency. -/
def bracketFraction (k : ℕ) (x : ℝ) : ℝ :=
  (x - bracketFrequency k false x) / (bracketFrequency k true x - bracketFrequency k false x)

theorem bracketFraction_spec (k : ℕ) (hQ : 4 ≤ denominator k) (x : ℝ) :
    0 ≤ bracketFraction k x ∧ bracketFraction k x ≤ 1 ∧
      x = bracketFrequency k false x + bracketFraction k x *
        (bracketFrequency k true x - bracketFrequency k false x) := by
  obtain ⟨hl, hu, hs, _⟩ := bracketFrequency_spec k hQ x
  have hd := sub_pos.mpr hs
  unfold bracketFraction
  refine ⟨div_nonneg (sub_nonneg.mpr hl) hd.le, (div_le_one hd).mpr (by linarith), ?_⟩
  rw [div_mul_cancel₀ _ hd.ne']
  ring

theorem measurable_bracketFrequency (k : ℕ) (upper : Bool) :
    Measurable (bracketFrequency k upper) := by
  have hi : Measurable (bracketIndex k) :=
    Nat.measurable_floor.comp
      (((continuous_const.mul (Real.continuous_exp.comp continuous_abs)).sub
        continuous_const).div_const (2 : ℝ)).measurable
  have hn : Measurable (fun x => Real.log (lowerOdd k x : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => Real.log ((2 * n + 1 : ℕ) : ℝ))).comp hi
  have hn' : Measurable (fun x => Real.log ((lowerOdd k x + 2 : ℕ) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => Real.log (((2 * n + 1) + 2 : ℕ) : ℝ))).comp hi
  have hm : MeasurableSet {x : ℝ | 0 ≤ x} := measurableSet_le measurable_const measurable_id
  cases upper
  · have he : bracketFrequency k false = fun x => if 0 ≤ x then
        Real.log (lowerOdd k x : ℝ) - Real.log (denominator k : ℝ)
      else Real.log (denominator k : ℝ) - Real.log ((lowerOdd k x + 2 : ℕ) : ℝ) := by
      funext x
      by_cases hx : 0 ≤ x <;> simp [bracketFrequency, bracketRatio, hx]
    rw [he]
    exact Measurable.ite hm (hn.sub measurable_const) (measurable_const.sub hn')
  · have he : bracketFrequency k true = fun x => if 0 ≤ x then
        Real.log ((lowerOdd k x + 2 : ℕ) : ℝ) - Real.log (denominator k : ℝ)
      else Real.log (denominator k : ℝ) - Real.log (lowerOdd k x : ℝ) := by
      funext x
      by_cases hx : 0 ≤ x <;> simp [bracketFrequency, bracketRatio, hx]
    rw [he]
    exact Measurable.ite hm (hn'.sub measurable_const) (measurable_const.sub hn)

theorem measurable_bracketFraction (k : ℕ) : Measurable (bracketFraction k) :=
  (measurable_id.sub (measurable_bracketFrequency k false)).div
    ((measurable_bracketFrequency k true).sub (measurable_bracketFrequency k false))

theorem bracket_ordinate_eq_remainder (k : ℕ) (hQ : 4 ≤ denominator k) (upper : Bool)
    (T x : ℝ) :
    ordinateSum T (bracketFrequency k upper x) / (T : ℂ) =
      centeredRationalOrdinate T (bracketRatio k upper x).1 (bracketRatio k upper x).2 / (T : ℂ) -
        rationalFMZMain (bracketRatio k upper x).1 (bracketRatio k upper x).2 := by
  obtain ⟨hn, hm, hc⟩ := bracketRatio_spec k hQ upper x
  have hne : (bracketRatio k upper x).1 ≠ (bracketRatio k upper x).2 := by
    intro he
    exact hn.ne' (hc.eq_one_of_dvd (he ▸ dvd_refl _))
  have hn' : ((bracketRatio k upper x).1 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans hn).ne'
  have hm' : ((bracketRatio k upper x).2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans hm).ne'
  simp [bracketFrequency, centeredRationalOrdinate, bracketRatio_fmzMain_zero k hQ, hne,
    Real.log_div hn' hm']

/-- The larger integer in either endpoint is bounded uniformly in the sign and endpoint choice. -/
theorem bracketRatio_height_le (k : ℕ) (upper : Bool) (x : ℝ) :
    ((max (bracketRatio k upper x).1 (bracketRatio k upper x).2 : ℕ) : ℝ) ≤
      (denominator k : ℝ) * Real.exp |x| + 2 := by
  have hl := (lowerOdd_spec k x).2.1
  have he : 1 ≤ Real.exp |x| := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (abs_nonneg x)
  have hd : (denominator k : ℝ) ≤ (denominator k : ℝ) * Real.exp |x| := by
    simpa using mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg (denominator k) : 0 ≤ (denominator k : ℝ))
  rw [Nat.cast_max, max_le_iff]
  by_cases hx : 0 ≤ x <;> cases upper <;> simp [bracketRatio, hx] <;> constructor <;> linarith

/-- A dyadic mesh with the left-closed/right-open height convention. -/
theorem exists_denominator_ge_lt_double {H : ℝ} (hH : 2 ≤ H) :
    ∃ k : ℕ, H ≤ (denominator k : ℝ) ∧ (denominator k : ℝ) < 2 * H := by
  obtain ⟨k, hlo, hhi⟩ := exists_denominator_between (H := H / 2) (by linarith)
  by_cases h : H ≤ (denominator k : ℝ)
  · exact ⟨k, h, by linarith⟩
  · have hd : (denominator (k + 1) : ℝ) = (denominator k : ℝ) * 2 := by
      simp [denominator, pow_succ]
    exact ⟨k + 1, by rw [hd]; linarith, by rw [hd]; linarith⟩

/-- Dyadic selection on the half-open quadratic interval, including exact
powers of two at its left endpoint. -/
theorem exists_quadratic_denominator {T : ℝ} (hT : 2 ≤ T) :
    ∃ k : ℕ, T ^ 2 ≤ (denominator k : ℝ) ∧ (denominator k : ℝ) < 2 * T ^ 2 :=
  exists_denominator_ge_lt_double (by nlinarith [sq_nonneg (T - 2)])

/-- Both integer entries of either endpoint, including reciprocals, are
bounded on the entire scaled Fourier band by the quadratic height envelope. -/
theorem bracketRatio_height_quadratic_band (k : ℕ) (upper : Bool) {T v B : ℝ}
    (hT : 1 ≤ T) (hQ : (denominator k : ℝ) < 2 * T ^ 2) (hv : |v| ≤ B) :
    ((max (bracketRatio k upper (Real.log T * v)).1
      (bracketRatio k upper (Real.log T * v)).2 : ℕ) : ℝ) < 2 * T ^ (B + 2) + 2 := by
  have ht := zero_lt_one.trans_le hT
  have hl := Real.log_nonneg hT
  have hx : |Real.log T * v| ≤ Real.log T * B := by
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hv hl
  have he : Real.exp |Real.log T * v| ≤ T ^ B := by
    rw [Real.rpow_def_of_pos ht]
    exact Real.exp_le_exp.mpr hx
  calc
    _ ≤ (denominator k : ℝ) * Real.exp |Real.log T * v| + 2 :=
      bracketRatio_height_le k upper _
    _ ≤ (denominator k : ℝ) * T ^ B + 2 :=
      add_le_add (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) le_rfl
    _ < _ := by
      rw [Real.rpow_add ht, Real.rpow_two]
      linarith only [mul_lt_mul_of_pos_right hQ (Real.rpow_pos_of_pos ht B)]

/-- One coordinate equals the dyadic denominator, so the product height
only incurs one factor of the exponential frequency scale. -/
theorem bracketRatio_product_le (k : ℕ) (upper : Bool) (x : ℝ) :
    ((bracketRatio k upper x).1 : ℝ) * ((bracketRatio k upper x).2 : ℝ) ≤
      (denominator k : ℝ) * ((denominator k : ℝ) * Real.exp |x| + 2) := by
  have hh := bracketRatio_height_le k upper x
  rw [Nat.cast_max, max_le_iff] at hh
  by_cases hx : 0 ≤ x
  · have he : (bracketRatio k upper x).2 = denominator k := by simp [bracketRatio, hx]
    rw [he]
    calc
      _ = (denominator k : ℝ) * ((bracketRatio k upper x).1 : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg _)
  · have he : (bracketRatio k upper x).1 = denominator k := by simp [bracketRatio, hx]
    rw [he]
    exact mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg _)

end

end RiemannResearch.Analysis.DyadicMixedFrequency
