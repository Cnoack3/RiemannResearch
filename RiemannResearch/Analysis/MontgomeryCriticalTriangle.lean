import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import RiemannResearch.Analysis.MontgomeryPrimeLogMoments
import RiemannResearch.Analysis.MontgomeryFourthTaylor
import RiemannResearch.Analysis.MontgomeryAveragePrimeMiddle
import RiemannResearch.Analysis.MontgomeryPrimePairDeterminant
import RiemannResearch.Analysis.MontgomeryPrimeFourthResponse
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.ActualConsecutiveGapCriterion
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The critical adjacent triangle and the finite prime-power prediction

Source: the first-site and adjacent-gap discussion of December 2026.
Use the actual von Mangoldt measure and retain all chronological copies.
The cofinal comparison between the two is an open input.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle
open MontgomeryPositiveGap ActualZeroOrdinate

/-- The signed contribution from centering the angles at π. -/
def offset (T : ℝ) :=
  ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, logAtom T n * (logAngle T n - Real.pi)

private theorem angle_bound {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) (2 * Real.pi))
    (hb : b ∈ Icc (0 : ℝ) (2 * Real.pi)) (u : ℝ) :
    1 - Real.cos (u * (a-b)) ≤
      (Real.pi^2 - (a-Real.pi)*(b-Real.pi))*u^2 := by
  have h₁ := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
  have h₂ := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
  linarith only [Real.one_sub_sq_div_two_le_cos (x := u * (a-b)),
    mul_nonneg (add_nonneg h₁ h₂) (sq_nonneg u)]

/-- The subtraction of the squared centered first moment is valid at every
real frequency, even with a nonsymmetric distribution of prime powers. -/
theorem determinant_centered {T : ℝ} (ht : 1 < T) (u : ℝ) :
    primePairDeterminant T u ≤
      (probeDiagonalMass T ^ 2 * Real.pi^2 - offset T ^ 2) * u^2 := by
  let s := Finset.Ioc 0 ⌊T⌋₊
  let a := logAtom T
  let f := logAngle T
  have he : (probeDiagonalMass T ^ 2 * Real.pi^2 - offset T ^ 2) * u^2 =
      ∑ n ∈ s, ∑ m ∈ s, a n * a m *
        ((Real.pi^2 - (f n-Real.pi)*(f m-Real.pi))*u^2) := by
    rw [← logAtom_sum, offset, pow_two (∑ n ∈ _, logAtom T n),
      pow_two (∑ n ∈ _, logAtom T n * (logAngle T n - Real.pi))]
    simp only [mul_sub, sub_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    dsimp [a, f]
    ring
  rw [he, primePairDeterminant_eq_sum]
  refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => ?_
  exact mul_le_mul_of_nonneg_left (angle_bound (logAngle_mem ht hn) (logAngle_mem ht hm) u)
    (mul_nonneg (logAtom_nonneg ht n) (logAtom_nonneg ht m))

def density (T x : ℝ) :=
  copyIntensity T ^ 2 * (primePairDeterminant T x / probeDiagonalMass T ^ 2)

def cumulative (T u : ℝ) := ∫ x in (0 : ℝ)..u, density T x

/-- Integrating the cumulative mass weights each point x in [0,r] by r-x. -/
def H (T r : ℝ) := ∫ u in (0 : ℝ)..r, cumulative T u

theorem density_continuous (T : ℝ) : Continuous (density T) := by
  unfold density primePairDeterminant primeFourierProbe
  fun_prop

theorem density_nonneg {T : ℝ} (ht : 1 < T) (x : ℝ) : 0 ≤ density T x :=
  mul_nonneg (sq_nonneg _) (div_nonneg (primePairDeterminant_nonneg ht x) (sq_nonneg _))

theorem density_upper {T : ℝ} (ht : 1 < T) (x : ℝ) :
    density T x ≤ copyIntensity T ^ 2 * (Real.pi^2 * x^2) := by
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  by_cases h : probeDiagonalMass T = 0
  · rw [h, zero_pow (by decide : (2:ℕ) ≠ 0), div_zero]
    positivity
  refine (div_le_iff₀ (sq_pos_of_ne_zero h)).mpr ((determinant_centered ht x).trans ?_)
  linarith only [mul_nonneg (sq_nonneg (offset T)) (sq_nonneg x)]

theorem cumulative_mono {T : ℝ} (ht : 1 < T) : Monotone (cumulative T) := by
  intro x y hxy
  have hc := density_continuous T
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 x (μ := volume)) (hc.intervalIntegrable x y)
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hxy (density_nonneg ht)
  unfold cumulative
  linarith only [he, hn]

theorem middle_eq (T u : ℝ) :
    middlePrime T u = cumulative T (2*u) - cumulative T u := by
  have hc := density_continuous T
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 u (μ := volume)) (hc.intervalIntegrable u (2*u))
  rw [eq_sub_iff_add_eq, add_comm]
  unfold cumulative
  rw [← he]
  congr 1
  unfold density middlePrime
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]

theorem annulus {T : ℝ} (ht : 1 < T) (r : ℝ) :
    averagePrimeMiddle T r = H T (2*r) / 2 - H T r := by
  unfold averagePrimeMiddle
  simp_rw [middle_eq T]
  exact integral_middle_difference (cumulative_mono ht) r

theorem H_nonneg {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) : 0 ≤ H T r := by
  apply intervalIntegral.integral_nonneg hr
  intro u hu
  exact intervalIntegral.integral_nonneg_of_forall hu.1 (density_nonneg ht)

theorem cumulative_upper {T u : ℝ} (ht : 1 < T) (hu : 0 ≤ u) :
    cumulative T u ≤ (copyIntensity T ^ 2 * Real.pi^2 / 3) * u^3 := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hu
    ((density_continuous T).intervalIntegrable 0 u)
    (g := fun x => copyIntensity T ^ 2 * (Real.pi^2 * x^2))
    ((by fun_prop : Continuous (fun x : ℝ => copyIntensity T ^ 2 * (Real.pi^2 * x^2))).intervalIntegrable _ _)
    (fun x _ => density_upper ht x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow] at hi
  exact hi.trans_eq (by norm_num; ring)

theorem H_upper {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    H T r ≤ copyIntensity T ^ 2 * Real.pi^2 * r^4 / 12 := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hr
    (cumulative_mono ht).intervalIntegrable
    (g := fun u => (copyIntensity T ^ 2 * Real.pi^2 / 3) * u^3)
    ((by fun_prop : Continuous (fun u : ℝ => (copyIntensity T ^ 2 * Real.pi^2 / 3) * u^3)).intervalIntegrable _ _)
    (fun u hu => cumulative_upper ht hu.1)
  rw [intervalIntegral.integral_const_mul, integral_pow] at hi
  exact hi.trans_eq (by norm_num; ring)

/-- Positive real cube root of the reciprocal of D ν². -/
def width (T : ℝ) := ((unfoldedLength T * copyIntensity T ^ 2)⁻¹) ^ ((1 : ℝ)/3)

theorem calibration {T : ℝ} (ht : 1 < T) (hn : 0 < Ncount 0 T) :
    0 < width T ∧ unfoldedLength T * copyIntensity T^2 * width T ^ 3 = 1 := by
  have hd := unfoldedLength_pos ht
  have hv : 0 < copyIntensity T := div_pos (by exact_mod_cast hn) hd
  have hp : 0 < unfoldedLength T * copyIntensity T ^ 2 := by positivity
  unfold width
  refine ⟨by positivity, ?_⟩
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (unfoldedLength T * copyIntensity T ^ 2)⁻¹)]
  rw [show (1 : ℝ)/3 * ((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one, mul_inv_cancel₀ hp.ne']

def threshold (T r : ℝ) := unfoldedLength T * H T r / r + 1/6

theorem threshold_lt_one {T r : ℝ} (ht : 1 < T) (hr : 0 < r)
    (hc : unfoldedLength T * copyIntensity T ^ 2 * r ^ 3 = 1) :
    threshold T r < 1 := by
  have h₁ := mul_le_mul_of_nonneg_left (H_upper ht hr.le) (unfoldedLength_pos ht).le
  have h₂ : unfoldedLength T * H T r / r ≤ Real.pi^2/12 := by
    apply (div_le_iff₀ hr).mpr
    apply h₁.trans
    apply le_of_eq
    linear_combination Real.pi^2 * r / 12 * hc
  have hπ := Real.pi_lt_d2
  unfold threshold
  nlinarith [Real.pi_pos]

/-- The spacing in units of the requested width. -/
def scaledGap (T r : ℝ) (j : ℕ) :=
  (Real.log T / (2 * Real.pi)) * cutoffGap T j / r

def Z (T r : ℝ) := ∑ j ∈ Finset.range (Ncount 0 T - 1), max (1 - scaledGap T r j) 0

def positivePart (T r : ℝ) :=
  ∑ j ∈ Finset.range (Ncount 0 T - 1),
    if cutoffGap T j = 0 then 0 else max (1 - scaledGap T r j) 0

theorem exact_split (T r : ℝ) :
    Z T r = (zeroInteriorGapCount T : ℝ) + positivePart T r := by
  classical
  unfold Z zeroInteriorGapCount positivePart
  rw [← Finset.sum_boole, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : cutoffGap T j = 0
  · simp [scaledGap, h]
  · simp [h]

theorem one_gap_le {T r : ℝ} {j : ℕ} (hj : j + 1 < Ncount 0 T) :
    1 - scaledGap T r j ≤ Z T r := by
  refine le_trans (le_max_left _ (0 : ℝ)) ?_
  exact Finset.single_le_sum (f := fun i => max (1 - scaledGap T r i) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_range.mpr (by omega : j < Ncount 0 T - 1))

theorem excludes_ties {T r : ℝ} (hz : Z T r < 1) :
    ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  apply (zeroInteriorGapCount_eq_zero_iff T).mp
  have hp : 0 ≤ positivePart T r := by
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact le_rfl
    · exact le_max_right _ _
  rw [exact_split] at hz
  have hh : (zeroInteriorGapCount T : ℝ) < 1 := by linarith
  have : zeroInteriorGapCount T < 1 := by exact_mod_cast hh
  omega

/-- The cofinal comparison uses the prescribed width, with no choice of
a smaller radius depending on the least nonzero gap. -/
def Comparison : Prop := ∃ᶠ T : ℝ in atTop,
  1 < T ∧ 0 < Ncount 0 T ∧ Z T (width T) ≤ threshold T (width T)

theorem through_cutoff {T : ℝ} (ht : 1 < T) (hn : 0 < Ncount 0 T)
    (hz : Z T (width T) ≤ threshold T (width T)) :
    ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  obtain ⟨hr,hc⟩ := calibration ht hn
  exact excludes_ties (hz.trans_lt (threshold_lt_one ht hr hc))

theorem global_of_comparison (h : Comparison) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp
  intro X ρ hρ
  obtain ⟨T, ⟨ht,hn,hz⟩, hX⟩ := (h.and_eventually (eventually_ge_atTop X)).exists
  obtain ⟨hzρ, hp, he⟩ := mem_cutoff.mp hρ
  exact through_cutoff ht hn hz ρ (mem_cutoff.mpr ⟨hzρ, hp, he.trans hX⟩)

/-- Rational lower polynomial for the cosine transform of the parabolic window. -/
def lowerPoly (x : ℝ) : ℝ :=
  1 - 109/100*x^2 + 42/100*x^4 - 9/100*x^6

private theorem third_0 (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 - ((t+0)/3) ≤ lowerPoly ((t+0)/3) ^ 2 := by
  have hh : 0 ≤ 1-t := sub_nonneg.mpr hu
  apply sub_nonneg.mp
  have h : lowerPoly ((t+0)/3) ^ 2 - (1 - ((t+0)/3)) =
      ((t+0)/3) / 21870000 * (
        21870000 * t^0 * (1-t)^11 +
        224677800 * t^1 * (1-t)^10 +
        1043928000 * t^2 * (1-t)^9 +
        2895043761 * t^3 * (1-t)^8 +
        5323178088 * t^4 * (1-t)^7 +
        6812476704 * t^5 * (1-t)^6 +
        6190508592 * t^6 * (1-t)^5 +
        3993255936 * t^7 * (1-t)^4 +
        1791523440 * t^8 * (1-t)^3 +
        532241520 * t^9 * (1-t)^2 +
        94213200 * t^10 * (1-t)^1 +
        7525600 * t^11 * (1-t)^0) := by
    unfold lowerPoly
    ring
  rw [h]
  positivity

private theorem third_1 (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 - ((t+1)/3) ≤ lowerPoly ((t+1)/3) ^ 2 := by
  have hh : 0 ≤ 1-t := sub_nonneg.mpr hu
  apply sub_nonneg.mp
  have h : lowerPoly ((t+1)/3) ^ 2 - (1 - ((t+1)/3)) =
      ((t+1)/3) / 21870000 * (
        7525600 * t^0 * (1-t)^11 +
        71350000 * t^1 * (1-t)^10 +
        303609520 * t^2 * (1-t)^9 +
        764239920 * t^3 * (1-t)^8 +
        1262155776 * t^4 * (1-t)^7 +
        1432869072 * t^5 * (1-t)^6 +
        1137971424 * t^6 * (1-t)^5 +
        630227352 * t^7 * (1-t)^4 +
        237635697 * t^8 * (1-t)^3 +
        57875366 * t^9 * (1-t)^2 +
        8172020 * t^10 * (1-t)^1 +
        508328 * t^11 * (1-t)^0) := by
    unfold lowerPoly
    ring
  rw [h]
  positivity

private theorem third_2 (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 - ((t+2)/3) ≤ lowerPoly ((t+2)/3) ^ 2 := by
  have hh : 0 ≤ 1-t := sub_nonneg.mpr hu
  apply sub_nonneg.mp
  have h : lowerPoly ((t+2)/3) ^ 2 - (1 - ((t+2)/3)) =
      ((t+2)/3) / 21870000 * (
        508328 * t^0 * (1-t)^11 +
        3011196 * t^1 * (1-t)^10 +
        6267126 * t^2 * (1-t)^9 +
        4150251 * t^3 * (1-t)^8 +
        941544 * t^4 * (1-t)^7 +
        19393344 * t^5 * (1-t)^6 +
        63328176 * t^6 * (1-t)^5 +
        93229056 * t^7 * (1-t)^4 +
        77991984 * t^8 * (1-t)^3 +
        38619504 * t^9 * (1-t)^2 +
        10625904 * t^10 * (1-t)^1 +
        1259712 * t^11 * (1-t)^0) := by
    unfold lowerPoly
    ring
  rw [h]
  positivity

theorem lowerPoly_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ lowerPoly x ∧ 1 - x ≤ lowerPoly x ^ 2 := by
  constructor
  · unfold lowerPoly
    have h : 0 ≤ 1 - x^2 := by nlinarith
    linarith only [sq_nonneg (66*x^2-109), mul_nonneg (sq_nonneg (x^2)) h]
  by_cases ha : 3*x ≤ 1
  · have h := third_0 (3*x) (by linarith) ha
    rwa [show (3*x+0)/3 = x by ring] at h
  by_cases hb : 3*x ≤ 2
  · have h := third_1 (3*x-1) (by linarith) (by linarith)
    rwa [show (3*x-1+1)/3 = x by ring] at h
  have h := third_2 (3*x-2) (by linarith) (by linarith)
  rwa [show (3*x-2+2)/3 = x by ring] at h

theorem tent_le_square {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, lowerPoly x ≤ f x)
    {x : ℝ} (hx : 0 ≤ x) : max (1-x) 0 ≤ f x ^ 2 := by
  refine max_le ?_ (sq_nonneg _)
  by_cases hu : x ≤ 1
  · obtain ⟨hp,hs⟩ := lowerPoly_bound hx hu
    exact hs.trans (pow_le_pow_left₀ hp (hf x ⟨hx,hu⟩) 2)
  · exact le_trans (by linarith : 1-x ≤ 0) (sq_nonneg _)

theorem Z_le_packet {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, lowerPoly x ≤ f x)
    {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    Z T r ≤ ∑ j ∈ Finset.range (Ncount 0 T - 1), f (scaledGap T r j) ^ 2 := by
  apply Finset.sum_le_sum
  intro j _
  apply tent_le_square hf
  exact div_nonneg (mul_nonneg (div_nonneg (Real.log_pos ht).le (by positivity))
    (cutoffGap_nonneg T j)) hr.le

/-! ## A uniform two-sided bound at moving widths -/

def second (T : ℝ) :=
  ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, ∑ m ∈ Finset.Ioc 0 ⌊T⌋₊,
    logAtom T n * logAtom T m * (logAngle T n - logAngle T m)^2

theorem second_eq (T : ℝ) : second T = (2 * Real.pi)^2 *
    (2 * scaledMoment T 2 * scaledMoment T 0 - 2 * scaledMoment T 1 * scaledMoment T 1) := by
  let s := Finset.Ioc 0 ⌊T⌋₊
  let a := fun (k : ℕ) (n : ℕ) => logAtom T n * (Real.log n / Real.log T)^k
  calc
    _ = (2 * Real.pi)^2 * ∑ n ∈ s, ∑ m ∈ s,
        (a 2 n * a 0 m - 2*(a 1 n * a 1 m) + a 0 n * a 2 m) := by
      simp only [second,Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      unfold a logAngle
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
      simp only [scaledMoment,a,s]
      ring

theorem second_limit : Tendsto second atTop (𝓝 (2 * Real.pi^2/3)) := by
  have h := (((scaledMoment_limit 2).const_mul 2).mul (scaledMoment_limit 0)).sub
    (((scaledMoment_limit 1).const_mul 2).mul (scaledMoment_limit 1))
  rw [show second = _ from funext second_eq]
  convert h.const_mul ((2 * Real.pi)^2) using 2
  norm_num
  ring

theorem pair_bracket {T : ℝ} (ht : 1 < T) (x : ℝ) :
    0 ≤ second T * x^2 / 2 - primePairDeterminant T x ∧
    second T * x^2 / 2 - primePairDeterminant T x ≤ fourthLogMoment T * x^4 / 24 := by
  let d := fun n m => x * (logAngle T n - logAngle T m)
  let s := Finset.Ioc 0 ⌊T⌋₊
  have he : second T * x^2 / 2 - primePairDeterminant T x =
      ∑ n ∈ s, ∑ m ∈ s, logAtom T n * logAtom T m *
        (d n m ^ 2 / 2 - (1 - Real.cos (d n m))) := by
    simp only [second, primePairDeterminant_eq_sum, Finset.sum_mul, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    unfold d logAngle logAtom
    ring
  rw [he]
  constructor
  · refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
    apply mul_nonneg (mul_nonneg (logAtom_nonneg ht _) (logAtom_nonneg ht _))
    linarith only [Real.one_sub_sq_div_two_le_cos (x := d n m)]
  · simp only [fourthLogMoment, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
    apply (mul_le_mul_of_nonneg_left (cosine_defect_fourth (d n m))
      (mul_nonneg (logAtom_nonneg ht n) (logAtom_nonneg ht m))).trans_eq
    unfold d
    ring

def V (T : ℝ) := second T / 2 / probeDiagonalMass T ^ 2
def R (T : ℝ) := fourthLogMoment T / 24 / probeDiagonalMass T ^ 2

theorem density_bracket {T x r : ℝ} (ht : 1 < T) (hx : 0 ≤ x) (hr : x ≤ r) :
    copyIntensity T ^ 2 * (V T - R T * r^2) * x^2 ≤ density T x ∧
    density T x ≤ copyIntensity T ^ 2 * V T * x^2 := by
  obtain ⟨hu, hl⟩ := pair_bracket ht x
  have h4 : 0 ≤ fourthLogMoment T := by
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
    exact mul_nonneg (mul_nonneg (logAtom_nonneg ht n) (logAtom_nonneg ht m)) (by positivity)
  have hle : (second T / 2 - fourthLogMoment T / 24 * r^2) * x^2 ≤
      primePairDeterminant T x := by
    linarith only [hl, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hr 2)
      (mul_nonneg h4 (sq_nonneg x))]
  have hge : primePairDeterminant T x ≤ second T / 2 * x^2 := by linarith
  unfold density V R
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hle (sq_nonneg (probeDiagonalMass T))) (sq_nonneg _))
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hge (sq_nonneg (probeDiagonalMass T))) (sq_nonneg _)) (le_of_eq ?_)
    ring

theorem H_bracket {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    copyIntensity T ^ 2 * (V T - R T * r^2) * r^4 / 12 ≤ H T r ∧
    H T r ≤ copyIntensity T ^ 2 * V T * r^4 / 12 := by
  let a := copyIntensity T ^ 2 * (V T - R T * r^2)
  let b := copyIntensity T ^ 2 * V T
  have hc := (density_continuous T)
  have hp (c u : ℝ) : (∫ x in (0 : ℝ)..u, c * x^2) = c/3*u^3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hs (u : ℝ) (hu : u ∈ Icc (0 : ℝ) r) :
      a/3*u^3 ≤ cumulative T u ∧ cumulative T u ≤ b/3*u^3 := by
    rw [← hp a u, ← hp b u]
    constructor
    · exact intervalIntegral.integral_mono_on hu.1
        ((by fun_prop : Continuous fun x : ℝ => a * x^2).intervalIntegrable _ _)
        (hc.intervalIntegrable 0 u) fun x hx => (density_bracket ht hx.1 (hx.2.trans hu.2)).1
    · exact intervalIntegral.integral_mono_on hu.1 (hc.intervalIntegrable 0 u)
        ((by fun_prop : Continuous fun x : ℝ => b * x^2).intervalIntegrable _ _)
        fun x hx => (density_bracket ht hx.1 (hx.2.trans hu.2)).2
  have hq (c : ℝ) : (∫ u in (0 : ℝ)..r, c/3 * u^3) = c*r^4/12 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  change a*r^4/12 ≤ H T r ∧ H T r ≤ b*r^4/12
  rw [← hq a, ← hq b]
  constructor
  · exact intervalIntegral.integral_mono_on hr
      ((by fun_prop : Continuous fun u : ℝ => a/3 * u^3).intervalIntegrable _ _)
      (cumulative_mono ht).intervalIntegrable fun u hu => (hs u hu).1
  · exact intervalIntegral.integral_mono_on hr (cumulative_mono ht).intervalIntegrable
      ((by fun_prop : Continuous fun u : ℝ => b/3 * u^3).intervalIntegrable _ _)
      fun u hu => (hs u hu).2

theorem threshold_bracket {T r : ℝ} (ht : 1 < T) (hr : 0 < r)
    (hc : unfoldedLength T * copyIntensity T ^ 2 * r ^ 3 = 1) :
    (V T - R T * r^2)/12 + 1/6 ≤ threshold T r ∧
      threshold T r ≤ V T/12 + 1/6 := by
  have h (x : ℝ) :
      unfoldedLength T * (copyIntensity T ^ 2 * x * r^4 / 12) / r = x/12 := by
    apply (div_eq_iff hr.ne').mpr
    linear_combination x * r / 12 * hc
  obtain ⟨ha,hb⟩ := H_bracket ht hr.le
  have hi := (unfoldedLength_pos ht).le
  unfold threshold
  constructor
  · refine add_le_add ?_ le_rfl
    exact (h _).symm.le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha hi) hr.le)
  · exact add_le_add (le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb hi) hr.le) (h _).le) le_rfl

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have hv : Tendsto (fun T => copyIntensity T ^ 2) atTop (𝓝 1) := by
    simpa only [copyIntensity, unfoldedLength, one_pow] using tendsto_count_div_mainTerm.pow 2
  have hd : Tendsto (fun T => unfoldedLength T * copyIntensity T ^ 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (4 * Real.pi),
      hv.eventually_const_le (by norm_num : (1 : ℝ)/2 < 1)] with T hb ht hl hν
    have hu : 2*T ≤ unfoldedLength T := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ T by linarith)]
    exact hb.trans ((show T ≤ 2*T*(1/2) by linarith).trans
      (mul_le_mul hu hν (by norm_num) (by linarith)))
  have hi := tendsto_inv_atTop_zero.comp hd
  have hw : Tendsto (fun T => ((unfoldedLength T * copyIntensity T ^ 2)⁻¹) ^ ((1 : ℝ)/3)) atTop
      (𝓝 ((0 : ℝ) ^ ((1 : ℝ)/3))) := hi.rpow_const (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (1 : ℝ)/3 ≠ 0)] at hw
  exact hw

theorem threshold_limit :
    Tendsto (fun T => threshold T (width T)) atTop (𝓝 (Real.pi^2 / 36 + 1/6)) := by
  have hv : Tendsto V atTop (𝓝 (Real.pi^2/3)) := by
    have h := (second_limit.div_const 2).div (probeDiagonalMass_tendsto_one.pow 2) (by norm_num)
    rw [show 2 * Real.pi^2/3/2/1^2 = Real.pi^2/3 by ring] at h
    exact h
  have hk : Tendsto R atTop (𝓝 (((2 * Real.pi)^4/15) / 24 / 1^2)) :=
    (fourthLogMoment_limit.div_const 24).div (probeDiagonalMass_tendsto_one.pow 2) (by norm_num)
  have hlo := ((hv.sub (hk.mul (width_zero.pow 2))).div_const 12).add_const (1/6)
  have hhi := (hv.div_const 12).add_const (1/6)
  have he : ∀ᶠ T in atTop, (V T - R T * width T ^ 2)/12 + 1/6 ≤ threshold T (width T) ∧
      threshold T (width T) ≤ V T/12 + 1/6 := by
    have hv' : Tendsto copyIntensity atTop (𝓝 1) := tendsto_count_div_mainTerm
    filter_upwards [eventually_gt_atTop (1 : ℝ), hv'.eventually_const_lt zero_lt_one] with T ht hn
    have hn' : 0 < Ncount 0 T := by
      by_contra! h
      rw [copyIntensity, Nat.eq_zero_of_le_zero h] at hn
      simp at hn
    obtain ⟨hr,hc⟩ := calibration ht hn'
    exact threshold_bracket ht hr hc
  rw [show (Real.pi^2/3 - ((2 * Real.pi)^4/15 / 24 / 1^2) * 0^2)/12 + 1/6 =
      Real.pi^2/36 + 1/6 by ring] at hlo
  rw [show (Real.pi^2/3)/12 + 1/6 = Real.pi^2/36 + 1/6 by ring] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2)

/-- Any successful height controls even strictly positive consecutive gaps. -/
theorem gap_floor {T r : ℝ} (h : Z T r ≤ threshold T r) {j : ℕ}
    (hj : j + 1 < Ncount 0 T) : 1 - threshold T r ≤ scaledGap T r j := by
  linarith only [one_gap_le (r := r) hj, h]

theorem asymptotic_floor {c : ℝ} (hc : c < 5 / 6 - Real.pi ^ 2 / 36) :
    ∀ᶠ T in atTop, Z T (width T) ≤ threshold T (width T) →
      ∀ j : ℕ, j + 1 < Ncount 0 T → c ≤ scaledGap T (width T) j := by
  filter_upwards [threshold_limit.eventually_lt_const
    (show Real.pi^2/36 + 1/6 < 1-c by linarith)] with T hT
  intro h j hj
  exact le_trans (by linarith : c ≤ 1 - threshold T (width T)) (gap_floor h hj)

theorem eventually_above : ∀ᶠ T in atTop, (7:ℝ)/16 < threshold T (width T) := by
  apply threshold_limit.eventually_const_lt
  have h := Real.pi_gt_d4
  nlinarith

/-- The packet bound is required for the *actual* adjacent occurrences.
The analytic formula and bound for a prime realization are separate inputs. -/
theorem comparison_of_packet {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, lowerPoly x ≤ f x)
    (h : ∃ᶠ T : ℝ in atTop,
      (∑ j ∈ Finset.range (Ncount 0 T - 1), f (scaledGap T (width T) j) ^ 2) ≤ 7 / 16) :
    Comparison := by
  have hv : Tendsto copyIntensity atTop (𝓝 1) := tendsto_count_div_mainTerm
  apply (h.and_eventually ((eventually_gt_atTop (1 : ℝ)).and
    ((hv.eventually_const_lt zero_lt_one).and eventually_above))).mono
  rintro T ⟨hT,ht,hν,he⟩
  have hn : 0 < Ncount 0 T := by
    by_contra! hn
    rw [copyIntensity, Nat.eq_zero_of_le_zero hn] at hν
    simp at hν
  exact ⟨ht, hn, (Z_le_packet hf ht (calibration ht hn).1).trans (hT.trans he.le)⟩

/-! ## Explicit parabolic Fourier packet -/

private theorem sin_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x^3/6 + x^5/120 := by
  have h1 : Continuous (fun t : ℝ => 1 - t^2/2) := by fun_prop
  have h2 : Continuous (fun t : ℝ => t^4/24) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    (Real.continuous_cos.intervalIntegrable 0 x) ((h1.add h2).intervalIntegrable 0 x)
    (fun t _ => show Real.cos t ≤ 1 - t^2/2 + t^4/24 by linarith only [cosine_defect_fourth t])
  simp only [Pi.add_apply] at h
  rw [integral_cos, intervalIntegral.integral_add (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _), intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous (fun t : ℝ => t^2/2)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow,
    intervalIntegral.integral_div, integral_pow, smul_eq_mul] at h
  norm_num at h
  linarith only [h]

private theorem cos_lower {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x := by
  have h1 : Continuous (fun t : ℝ => t - t^3/6) := by fun_prop
  have h2 : Continuous (fun t : ℝ => t^5/120) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    (Real.continuous_sin.intervalIntegrable 0 x) ((h1.add h2).intervalIntegrable 0 x)
    (fun _ ht => sin_upper ht.1)
  simp only [Pi.add_apply] at h
  rw [integral_sin, intervalIntegral.integral_add (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _), intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ => t).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => t^3/6)).intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_div, integral_pow,
    intervalIntegral.integral_div, integral_pow] at h
  norm_num at h
  linarith only [h]

def packet (x : ℝ) := ∫ t in (0 : ℝ)..1,
  (3/2*(1-t^2)) * Real.cos ((Real.pi * (21/20) * x) * t)

private def polyTerm (k : ℕ) (t : ℝ) := 3/2 * (1-t^2) * t^k

private theorem polyTerm_cont (k : ℕ) : Continuous (polyTerm k) := by
  unfold polyTerm
  fun_prop

private theorem polyTerm_int (k : ℕ) :
    (∫ t in (0 : ℝ)..1, polyTerm k t) = 3 / (((k:ℝ)+1)*((k:ℝ)+3)) := by
  have he (t : ℝ) : polyTerm k t = 3/2*(t^k - t^(k+2)) := by
    unfold polyTerm
    rw [pow_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ => t^k).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => t^(k+2)).intervalIntegrable _ _), integral_pow, integral_pow]
  simp
  field_simp
  ring

theorem packet_taylor {x : ℝ} (hx : 0 ≤ x) :
    let z := Real.pi * (21/20) * x
    1 - z^2/10 + z^4/280 - z^6/15120 ≤ packet x := by
  intro z
  let F (t : ℝ) := polyTerm 0 t - z^2/2 * polyTerm 2 t +
      z^4/24 * polyTerm 4 t - z^6/720 * polyTerm 6 t
  have hF : Continuous F := by unfold F polyTerm; fun_prop
  have he : (∫ t in (0 : ℝ)..1, F t) = 1 - z^2/10 + z^4/280 - z^6/15120 := by
    have hc (k : ℕ) (a : ℝ) : Continuous (fun t => a * polyTerm k t) :=
      continuous_const.mul (polyTerm_cont k)
    have h₂ : Continuous (fun t => polyTerm 0 t - z^2/2 * polyTerm 2 t) :=
      (polyTerm_cont 0).sub (hc 2 (z^2/2))
    have h₄ : Continuous (fun t => polyTerm 0 t - z^2/2 * polyTerm 2 t +
        z^4/24 * polyTerm 4 t) := h₂.add (hc 4 (z^4/24))
    unfold F
    rw [intervalIntegral.integral_sub (h₄.intervalIntegrable _ _)
        ((hc 6 _).intervalIntegrable _ _),
      intervalIntegral.integral_add (h₂.intervalIntegrable _ _) ((hc 4 _).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((polyTerm_cont 0).intervalIntegrable _ _)
        ((hc 2 _).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, polyTerm_int]
    norm_num
    ring
  rw [← he]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hF.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => (3/2*(1-t^2))*Real.cos (z*t)).intervalIntegrable _ _)
  intro t ht
  obtain ⟨ht0,ht1⟩ := ht
  have hz : 0 ≤ z := by unfold z; positivity
  have h := mul_le_mul_of_nonneg_left (cos_lower (mul_nonneg hz ht0))
    (show 0 ≤ 3/2*(1-t^2) by nlinarith)
  unfold F polyTerm
  exact le_trans (le_of_eq (by ring)) h

theorem packet_lower (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : lowerPoly x ≤ packet x := by
  let w := Real.pi * (21/20)
  have h₁ : (3.295 : ℝ) ≤ w := by unfold w; linarith [Real.pi_gt_d4]
  have h₂ : w ≤ (3.3 : ℝ) := by unfold w; linarith [Real.pi_lt_d4]
  have h₃ : 0 ≤ w := by linarith
  apply le_trans _ (packet_taylor hx.1)
  change lowerPoly x ≤ 1 - (w*x)^2/10 + (w*x)^4/280 - (w*x)^6/15120
  unfold lowerPoly
  have ha : w^2 / 10 ≤ 109/100 := by linarith [pow_le_pow_left₀ h₃ h₂ 2]
  have hb : 42/100 ≤ w^4 / 280 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.295) h₁ 4]
  have hc : w^6 / 15120 ≤ 9/100 := by linarith [pow_le_pow_left₀ h₃ h₂ 6]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ x^4 by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ x^6 by positivity)]

/-- Cofinal fixed numerical bound for the explicitly given packet.
This is the remaining estimate on the actual neighboring gaps. -/
def PacketBound : Prop := ∃ᶠ T : ℝ in atTop,
  (∑ j ∈ Finset.range (Ncount 0 T - 1), packet (scaledGap T (width T) j) ^ 2) ≤ 7 / 16

theorem packet_criterion (h : PacketBound) :
    Comparison ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  have hc := comparison_of_packet packet_lower h
  exact ⟨hc, (global_of_comparison hc).2⟩

theorem Z_mono {T r s : ℝ} (ht : 1 < T) (hr : 0 < r) (hrs : r ≤ s) :
    Z T r ≤ Z T s := by
  apply Finset.sum_le_sum
  intro j _
  apply max_le_max _ le_rfl
  exact sub_le_sub_left (div_le_div_of_nonneg_left
    (mul_nonneg (div_nonneg (Real.log_pos ht).le (by positivity))
      (cutoffGap_nonneg T j)) hr hrs) 1

/-- A majorant may use a larger unfolded width. The arithmetic note uses
this to remove the occurrence count from the bandwidth. Four counts the two
orientations and both height signs. The estimate on E is still open. -/
theorem envelope_criterion {E s : ℝ → ℝ}
    (hcover : ∀ᶠ T in atTop, width T ≤ s T ∧
      4 * (∑ j ∈ Finset.range (Ncount 0 T - 1), packet (scaledGap T (s T) j) ^ 2) ≤ E T)
    (hbound : ∃ᶠ T in atTop, E T ≤ 7 / 4) :
    Comparison ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  have hv : Tendsto copyIntensity atTop (𝓝 1) := tendsto_count_div_mainTerm
  have hc : Comparison := by
    apply (hbound.and_eventually (hcover.and ((eventually_gt_atTop (1 : ℝ)).and
      ((hv.eventually_const_lt zero_lt_one).and eventually_above)))).mono
    rintro T ⟨hT, ⟨hs, hmaj⟩, ht, hν, he⟩
    have hn : 0 < Ncount 0 T := by
      by_contra! hn
      rw [copyIntensity, Nat.eq_zero_of_le_zero hn] at hν
      simp at hν
    have hr := (calibration ht hn).1
    refine ⟨ht, hn, (Z_mono ht hr hs).trans
      ((Z_le_packet packet_lower ht (hr.trans_le hs)).trans ?_)⟩
    linarith only [hmaj, hT, he]
  exact ⟨hc, (global_of_comparison hc).2⟩

end RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle
