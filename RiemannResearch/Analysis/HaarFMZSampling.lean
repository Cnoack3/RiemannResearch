/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HaarFMZActualEnergy
import RiemannResearch.Analysis.ActualRationalFMZDomination
import RiemannResearch.Analysis.ActualRationalFMZRate
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualRationalLandauLogPowers
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.FMZReflectedPrimeBlock
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joint sampling of actual prime modes

Source: user-provided suggestion to retain the product of the weight and main term.
The reflected Bessel estimate further controls the whole square mass in one step.
No Riemann hypothesis is used. The constants and thresholds are qualitative.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HaarFMZEnergy
open ActualZeroOrdinate FMZQuantitativeEndpoint GeneralFrequencyFMZ
open ActualMontgomeryExceptionalPairs FMZCriticalSobolev

theorem primes_card_le {X : ℝ} (hX : 1 ≤ X) : ((primes X).card : ℝ) ≤ X := by
  have h : (primes X).card ≤ ⌊X⌋₊ := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (zero_le_one.trans hX))

/-- The single-mode estimate has no log-log loss or RH hypothesis. -/
theorem prime_mode_rate :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ p : ℕ, p.Prime →
      ‖mode T p + (rationalLandauMain p 1 : ℂ)‖ ≤
        K * (1 + Real.log p)^2 / Real.log T := by
  obtain ⟨K,hK,h⟩ := eventually_rational_ordinate_remainder_rate zero_lt_one
    uniformSelbergDensity_one
  refine ⟨K,hK,h.mono fun T ht p hp => ?_⟩
  simpa only [mode, Nat.cast_one, div_one] using ht p 1 le_rfl hp.one_lt

/-- Absolute Gram rows on distinct primes. The only count term is the diagonal. -/
theorem primeGramRows :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ X Y : ℝ, 1 ≤ X → X ≤ Y →
    1 ≤ Real.log Y → 8 * Real.sqrt Y * Real.log Y ≤ Real.log T →
    ∀ i : ↥(primes X), (∑ j : ↥(primes X),
      ‖rawMode T (Real.log (i.val : ℝ) - Real.log (j.val : ℝ))‖) ≤ B * Real.log T := by
  obtain ⟨K,hK,h⟩ := eventually_rational_ordinate_remainder_rate zero_lt_one
    uniformSelbergDensity_one
  obtain ⟨A,hA,ha⟩ := exists_normalized_ordinate_bound
  refine ⟨A+K,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (9:ℝ)] with T ht hT X Y hX hXY hy hL i
  have ht0 := Real.log_pos (show (1:ℝ) < T by linarith)
  have hy0 := zero_lt_one.trans_le hy
  have hY := zero_lt_one.trans_le (hX.trans hXY)
  let E := K * (2 * Real.log Y)^2 / Real.log T
  have hE : 0 ≤ E := by unfold E; positivity
  have ho (p q : ↥(primes X)) (hpq : q.val < p.val) :
      ‖rawMode T (Real.log (p.val : ℝ) - Real.log (q.val : ℝ))‖ ≤ E := by
    obtain ⟨hp,hp1,hpy⟩ := prime_bounds hX p.property
    obtain ⟨hq,hq1,_⟩ := prime_bounds hX q.property
    have hnd : ¬ q.val ∣ p.val := fun hd =>
      hpq.ne ((Nat.dvd_prime hp).mp hd |>.resolve_left hq.ne_one)
    have hh := ht p.val q.val hq.one_lt.le hpq
    rw [rationalLandauMain_eq_vonMangoldt_div_sqrt hq.one_lt.le hpq,
      if_neg hnd, Complex.ofReal_zero, add_zero,
      Real.log_div (zero_lt_one.trans hp1).ne' (zero_lt_one.trans hq1).ne'] at hh
    have hl := Real.log_le_log (zero_lt_one.trans hp1) (hpy.trans hXY)
    have hl0 := Real.log_pos hp1
    refine hh.trans ?_
    unfold E
    gcongr
    linarith
  have he (j : ↥(primes X)) :
      ‖rawMode T (Real.log (i.val : ℝ) - Real.log (j.val : ℝ))‖ ≤
        (if j = i then A * Real.log T else 0) + E := by
    by_cases hij : j = i
    · subst j
      rw [if_pos rfl]
      exact (ha T _ hT).trans (le_add_of_nonneg_right hE)
    rw [if_neg hij,zero_add]
    rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun hji => hij (Subtype.ext hji)) with hl|hl
    · exact ho i j hl
    · rw [← neg_sub, rawMode, ordinateSum_neg, norm_div, norm_star, ← norm_div]
      exact ho j i hl
  refine (Finset.sum_le_sum (fun j _ => he j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i),
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, add_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    ((primes_card_le hX).trans hXY) hE).trans ?_)
  have hs : 2 * Real.sqrt Y * Real.log Y ≤ Real.log T := by
    refine le_trans ?_ hL
    gcongr
    norm_num
  have hs2 := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hY.le] at hs2
  unfold E
  rw [← mul_div_assoc, div_le_iff₀ ht0]
  nlinarith only [mul_le_mul_of_nonneg_left hs2 hK.le]

/-- Reflection and the Bessel bound share a single marked mass for all primes.
The contour error can be summed in square at the same scale. -/
theorem primeModeMass :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ X Y : ℝ,
      1 ≤ X → X ≤ Y → 1 ≤ Real.log Y → 8 * Real.sqrt Y * Real.log Y ≤ Real.log T →
      (∑ p ∈ primes X, ‖mode T p + (rationalLandauMain p 1 : ℂ)‖ ^ 2) ≤
        C * ((Real.log Y)^2 / Real.log T)^2 := by
  classical
  obtain ⟨B,hB,hrow⟩ := primeGramRows
  obtain ⟨D,hD,hmass⟩ := FMZQuantitativeEndpoint.eventually_reflected_exp_mass
    (b := 1/2) (by norm_num) (by norm_num : (1:ℝ)/2 < 1) uniformSelbergDensity_one
  obtain ⟨G,hG,hland⟩ := eventually_rational_landau_error_le_inv_log_pow 2
  refine ⟨2 * (4 * 4^4 * B * D + G^2), by positivity, ?_⟩
  filter_upwards [hrow, hmass, hland, eventually_gt_atTop (1:ℝ)]
    with T hr hm hg ht X Y hx hxy hy hband
  have ht0 := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hy0 := zero_lt_one.trans_le hy
  have hs := Real.one_le_sqrt.mpr (hx.trans hxy)
  have hb : Real.log Y ≤ Real.log T / 8 := by
    linarith only [hband, le_mul_of_one_le_left hy0.le hs]
  have hcard : ((primes X).card : ℝ) ≤ (Real.log T)^2 := by
    have hsl : Real.sqrt Y ≤ Real.log T := by
      linarith only [hband, le_mul_of_one_le_right (Real.sqrt_nonneg Y) hy,
        Real.sqrt_nonneg Y]
    apply ((primes_card_le hx).trans hxy).trans
    simpa only [Real.sq_sqrt (zero_le_one.trans (hx.trans hxy))] using
      pow_le_pow_left₀ (Real.sqrt_nonneg Y) hsl 2
  have hlp (p : ℕ) (hp : p ∈ primes X) : Real.log p ≤ Real.log Y := by
    obtain ⟨_,h1,h2⟩ := prime_bounds hx hp
    exact Real.log_le_log (zero_lt_one.trans h1) (h2.trans hxy)
  let a := Real.log T / 4
  let q := 4 * Real.log Y / Real.log T
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1 / 2 := (div_le_iff₀ hL).mpr (by linarith only [hb])
  have hu (i : ↥(primes X)) : |Real.log (i.val : ℝ)| ≤ q * a := by
    have hi := (prime_bounds hx i.property).2.1
    rw [abs_of_nonneg (Real.log_nonneg hi.le)]
    exact (hlp _ i.property).trans_eq (by dsimp [q,a]; field_simp)
  have he : (∑ c : Copies T, Real.exp (2 * a * copyDisplacement T c)) ≤
      (D * Real.log T) * T := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hm.trans_eq (by ring))
    intro i _
    congr 1
    unfold a ActualMontgomeryExceptionalPairs.mark
    ring
  have hcorr := FMZQuantitativeEndpoint.actual_reflected_block ht0
    (by dsimp [a]; positivity : 0 < a) hq hq'
    (fun i : ↥(primes X) => Real.log (i.val : ℝ)) hu
    (by positivity : 0 ≤ B * Real.log T) (by positivity : 0 ≤ D * Real.log T)
    (hr X Y hx hxy hy hband) he
  let w (p : ℕ) := (landauSum T (Real.log p) - ordinateSum T (Real.log p)) / (T : ℂ)
  change (∑ i : ↥(primes X), ‖w i.val‖ ^ 2) ≤ _ at hcorr
  rw [← Finset.sum_subtype (primes X) (fun p => Iff.rfl) (fun p : ℕ => ‖w p‖ ^ 2)] at hcorr
  have hw : (∑ p ∈ primes X, ‖w p‖ ^ 2) ≤
      (4 * 4^4 * B * D) * ((Real.log Y)^2 / Real.log T)^2 := by
    exact hcorr.trans_eq (by dsimp [q]; field_simp)
  have hc : ((primes X).card : ℝ) * (G / (Real.log T)^2)^2 ≤
      G^2 * ((Real.log Y)^2 / Real.log T)^2 := by
    calc
      _ ≤ (Real.log T)^2 * (G / (Real.log T)^2)^2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = G^2 * (1 / Real.log T)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (one_le_pow₀ hy) hL.le) 2) (sq_nonneg _)
  have hp (p : ℕ) (hp : p ∈ primes X) :
      ‖mode T p + (rationalLandauMain p 1 : ℂ)‖ ^ 2 ≤
        2 * (‖w p‖ ^ 2 + (G / (Real.log T)^2)^2) := by
    have hg' := hg p 1 le_rfl (prime_bounds hx hp).1.one_lt ((hlp p hp).trans hb)
    rw [Nat.cast_one, div_one] at hg'
    have hnorm : ‖mode T p + (rationalLandauMain p 1 : ℂ)‖ ≤
        ‖w p‖ + G / (Real.log T)^2 := by
      rw [mode, rational_ordinate_remainder_eq ht0]
      apply (norm_add_le _ _).trans
      apply add_le_add _ hg'
      dsimp only [w]
      rw [norm_div, norm_div, norm_sub_rev]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
      sq_nonneg (‖w p‖ - G / (Real.log T)^2)]
  refine (Finset.sum_le_sum hp).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add hw hc) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

/-- Exact coefficient of the signed term in `energy_split`, before the factor two. -/
theorem weight_mul_main {p : ℕ} (hp : p.Prime) (f : ℝ) :
    energyWeight p f * rationalLandauMain p 1 = 2 * Real.pi * f * Real.sqrt p := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp'
  have hl := Real.log_pos hp'
  have hπ := Real.pi_pos
  rw [prime_main hp,energyWeight]
  field_simp
  simp only [Real.sq_sqrt hp0.le]
  ring

/-- Convert square mass to absolute error by Young's inequality. -/
theorem energy_young {ι : Type*} (S : Finset ι) (w b : ι → ℝ) (z : ι → ℂ)
    {r : ℝ} (hr : 0 < r) (hw : ∀ i ∈ S, 0 ≤ w i) :
    |(∑ i ∈ S, w i * ‖z i‖ ^ 2) - ∑ i ∈ S, w i * b i ^ 2| ≤
      r * (∑ i ∈ S, w i * b i ^ 2) +
        (1 + 1 / r) * ∑ i ∈ S, w i * ‖z i + (b i : ℂ)‖ ^ 2 := by
  rw [energy_split, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  let u := z i + (b i : ℂ)
  have hq : 2 * |b i| * ‖u‖ ≤ r * b i ^ 2 + 1 / r * ‖u‖ ^ 2 := by
    field_simp
    nlinarith only [sq_nonneg (r * |b i| - ‖u‖),
      show r ^ 2 * |b i| ^ 2 = r ^ 2 * b i ^ 2 by rw [sq_abs]]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)), abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg (hw i hi)]
  have ht := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm u)
    (show 0 ≤ 2 * (w i * |b i|) by have := hw i hi; positivity)
  dsimp only [u] at hq ht
  linarith only [ht, mul_le_mul_of_nonneg_left hq (hw i hi)]

/-- Uniform prime weight bound including small primes. -/
theorem weight_le {p : ℕ} {Y f : ℝ} (hp : p.Prime) (hpy : (p:ℝ) ≤ Y)
    (hf : 0 ≤ f ∧ f ≤ 1) (hy : 0 < Real.log Y) :
    0 ≤ energyWeight p f ∧ energyWeight p f ≤ 12 * Real.pi ^ 2 * Y / Real.log Y := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hY := hp0.trans_le hpy
  have hl := Real.log_pos hp1
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hh : 1 / 2 ≤ Real.log p := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) h2]
  have hu := Real.log_le_self (div_pos hY hp0).le
  rw [Real.log_div hY.ne' hp0.ne', le_div_iff₀ hp0] at hu
  have hu' : (p:ℝ) * Real.log Y ≤ 3 * Y * Real.log p := by
    nlinarith only [hu,mul_le_mul_of_nonneg_right hpy hl.le,
      mul_le_mul_of_nonneg_left hh hY.le]
  obtain ⟨h0,h1⟩ := hf
  unfold energyWeight
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4 * Real.pi ^ 2 * 1 * (p:ℝ) / Real.log p := by gcongr
    _ ≤ _ := by
      rw [div_le_div_iff₀ hl hy]
      linarith only [mul_le_mul_of_nonneg_left hu' (sq_nonneg Real.pi)]

theorem prime_sum_le {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
    (f : ℕ → ℝ) (hf : ∀ p ∈ primes X, 0 ≤ f p ∧ f p ≤ 1) :
    (∑ p ∈ primes X, f p * Real.log p) ≤ Real.log 4 * Y := by
  have he : primes X = (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime := by
    ext p
    simp only [primes,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2⟩⟩
  calc
    _ ≤ ∑ p ∈ primes X, Real.log p := Finset.sum_le_sum fun p hp =>
      mul_le_of_le_one_left (Real.log_nonneg (prime_bounds hX hp).2.1.le) (hf p hp).2
    _ = Chebyshev.theta X := by rw [he]; rfl
    _ ≤ Real.log 4 * X := Chebyshev.theta_le_log4_mul_x (zero_le_one.trans hX)
    _ ≤ _ := mul_le_mul_of_nonneg_left hXY (Real.log_nonneg (by norm_num))

def samplingRate (T Y : ℝ) := Real.log Y * Real.sqrt (Real.log Y) / Real.log T

/-- Simultaneously for all prime tests. The threshold precedes the support,
the coefficients and the observation height within the indicated range. -/
theorem energy_bessel :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ X Y : ℝ,
      1 ≤ X → X ≤ Y → 1 ≤ Real.log Y → 8 * Real.sqrt Y * Real.log Y ≤ Real.log T →
      ∀ f : ℕ → ℝ, (∀ p ∈ primes X, 0 ≤ f p ∧ f p ≤ 1) →
        |energy T X f - ∑ p ∈ primes X, f p * Real.log p| ≤ C * Y * samplingRate T Y := by
  obtain ⟨K,hK,h⟩ := primeModeMass
  have h4 := Real.log_pos (show (1:ℝ) < 4 by norm_num)
  refine ⟨Real.log 4 + 2 * (12 * Real.pi ^ 2 * K),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T hm ht X Y hx hxy hy hb f hf
  let r := samplingRate T Y
  let w (p : ℕ) := energyWeight p (f p)
  let b (p : ℕ) := rationalLandauMain p 1
  have ht0 := Real.log_pos ht
  have hy0 := zero_lt_one.trans_le hy
  have hY := zero_lt_one.trans_le (hx.trans hxy)
  have hr : 0 < r := by unfold r samplingRate; positivity
  have hr1 : r ≤ 1 := by
    apply (div_le_one ht0).mpr
    have hs := Real.sqrt_le_sqrt (Real.log_le_self hY.le)
    nlinarith only [hb,mul_le_mul_of_nonneg_left hs hy0.le,
      mul_nonneg hy0.le (Real.sqrt_nonneg Y)]
  have hw (p : ℕ) (hp : p ∈ primes X) :
      0 ≤ w p ∧ w p ≤ 12 * Real.pi ^ 2 * Y / Real.log Y :=
    weight_le (prime_bounds hx hp).1 ((prime_bounds hx hp).2.2.trans hxy) (hf p hp) hy0
  have hid : (∑ p ∈ primes X, w p * b p ^ 2) = ∑ p ∈ primes X, f p * Real.log p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpr,hpp,_⟩ := prime_bounds hx hp
    rw [show b p = _ from prime_main hpr]
    exact log_energy_identity p (f p) hpp
  let D := 12 * Real.pi ^ 2 * K
  have hD : 0 < D := by unfold D; positivity
  have he : (∑ p ∈ primes X, w p * ‖mode T p + (b p : ℂ)‖ ^ 2) ≤ D * Y * r^2 := by
    calc
      _ ≤ ∑ p ∈ primes X, (12 * Real.pi ^ 2 * Y / Real.log Y) *
          ‖mode T p + (b p : ℂ)‖ ^ 2 := Finset.sum_le_sum fun p hp =>
            mul_le_mul_of_nonneg_right (hw p hp).2 (sq_nonneg _)
      _ ≤ 12 * Real.pi ^ 2 * Y / Real.log Y * (K * ((Real.log Y)^2 / Real.log T)^2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hm X Y hx hxy hy hb) (by positivity)
      _ = _ := by
        unfold D r samplingRate
        simp only [div_pow,mul_pow,Real.sq_sqrt hy0.le]
        field_simp <;> ring
  have hu := energy_young (primes X) w b (mode T) hr (fun p hp => (hw p hp).1)
  rw [hid] at hu
  refine hu.trans ((add_le_add (mul_le_mul_of_nonneg_left (prime_sum_le hx hxy f hf) hr.le)
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 + 1/r))).trans ?_)
  calc
    _ = Real.log 4 * Y * r + D * Y * r * (r + 1) := by field_simp <;> ring
    _ ≤ Real.log 4 * Y * r + D * Y * r * (1 + 1) := by gcongr
    _ = _ := by change _ = (Real.log 4 + 2 * D) * Y * r; ring

/-- Height parameterized by a real power. -/
def powerHeight (a Y : ℝ) := Real.exp (Y ^ a)

theorem powerHeight_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (powerHeight a) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop ha)

theorem log_power_small {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (d : ℝ) :
    ∀ᶠ Y : ℝ in atTop, (Real.log Y)^d ≤ c * Y^b := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop d hb).bound hc,
    eventually_gt_atTop (1:ℝ)] with Y h hY
  have hl := Real.log_pos hY
  have hy := zero_lt_one.trans hY
  simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hl d),
    abs_of_pos (Real.rpow_pos_of_pos hy b)] using h

theorem power_band {a : ℝ} (ha : 1 / 2 < a) :
    ∀ᶠ Y : ℝ in atTop, 8 * Real.sqrt Y * Real.log Y ≤ Real.log (powerHeight a Y) := by
  filter_upwards [log_power_small (sub_pos.mpr ha) (by norm_num : (0:ℝ) < 1/8) 1,
    eventually_gt_atTop (1:ℝ)] with Y h hY
  have hy := zero_lt_one.trans hY
  rw [Real.rpow_one,Real.rpow_sub hy,← Real.sqrt_eq_rpow] at h
  rw [powerHeight,Real.log_exp]
  rw [← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr hy)] at h
  linarith

/-- At every height at least exp(Y^a) the uniform error is o(Y^(-s)).
For dyadic signs s may be negative. -/
theorem energy_power {a s ε : ℝ} (ha : 1 / 2 < a) (hs : 1 + s < a) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ T : ℝ, powerHeight a Y ≤ T →
    ∀ X : ℝ, 1 ≤ X → X ≤ Y → ∀ f : ℕ → ℝ, (∀ p ∈ primes X, 0 ≤ f p ∧ f p ≤ 1) →
      |energy T X f - ∑ p ∈ primes X, f p * Real.log p| ≤ ε / Y ^ s := by
  obtain ⟨C,hC,h⟩ := energy_bessel
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  filter_upwards [power_band ha, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (powerHeight_tendsto (show 0 < a by linarith)).eventually_ge_atTop B,
    log_power_small (sub_pos.mpr hs) (div_pos hε hC) (1 + 1/2),
    eventually_gt_atTop (1:ℝ)] with Y hb hl hT hlog hY T ht X hx hxy f hf
  have hy := zero_lt_one.trans hY
  have hl0 := Real.log_pos hY
  have hge := Real.log_le_log (show 0 < powerHeight a Y from Real.exp_pos _) ht
  have hlarge := hb.trans hge
  rw [powerHeight,Real.log_exp] at hge
  rw [Real.rpow_add hl0,Real.rpow_one,← Real.sqrt_eq_rpow,
    Real.rpow_sub hy, Real.rpow_add hy, Real.rpow_one] at hlog
  refine (hB T (hT.trans ht) X Y hx hxy hl hlarge f hf).trans ?_
  unfold samplingRate
  calc
    _ ≤ C * Y * (Real.log Y * Real.sqrt (Real.log Y) / Y^a) := by gcongr
    _ ≤ C * Y * ((ε / C * (Y^a / (Y * Y^s))) / Y^a) := by gcongr
    _ = _ := by field_simp

theorem energy_power_vanish {a ε : ℝ} (ha : 1 < a) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 1 ≤ X → X ≤ Y →
      ∀ f : ℕ → ℝ, (∀ p ∈ primes X, 0 ≤ f p ∧ f p ≤ 1) →
      |energy (powerHeight a Y) X f - ∑ p ∈ primes X, f p * Real.log p| ≤ ε := by
  filter_upwards [energy_power (a := a) (s := 0) (by linarith) (by linarith) hε] with Y h
  simpa only [Real.rpow_zero, div_one] using h _ le_rfl

theorem energy_power_inverse_sq {a : ℝ} (ha : 3 < a) :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 1 ≤ X → X ≤ Y →
      ∀ f : ℕ → ℝ, (∀ p ∈ primes X, 0 ≤ f p ∧ f p ≤ 1) →
      |energy (powerHeight a Y) X f - ∑ p ∈ primes X, f p * Real.log p| ≤
        3 * weightCap / Y^2 := by
  filter_upwards [energy_power (a := a) (s := (↑(2:ℕ) : ℝ)) (by linarith)
    (by norm_num; linarith) (mul_pos (by norm_num : (0:ℝ) < 3) weightCap_pos)] with Y h
  simpa only [Real.rpow_natCast] using h _ le_rfl

end RiemannResearch.Analysis.HaarFMZEnergy
