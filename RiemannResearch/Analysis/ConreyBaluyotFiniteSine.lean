/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FiniteTwistedMoment
import RiemannResearch.Analysis.ConreyBaluyotLocalPairs
import RiemannResearch.Analysis.ConreyBaluyotMovingTaper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact finite sine criterion

Source: the moving mean square and the finite twisted moment identity.
The sharp height window gives a signed sine difference over all pairs.
This criterion preserves both implications and is distinct from the
sufficient adjacent-interval majorant.
-/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate AdjacentInterval

def sineWindow (T q : ℝ) : ℝ :=
  if q = 0 then T / 2 else (Real.sin (q * T) - Real.sin (q * (T / 2))) / q

theorem unit_twist_real (T q : ℝ) :
    (finiteTwistedMoment (fun _ => 1) (T / 2) T q).re = sineWindow T q := by
  by_cases hq : q = 0
  · subst q
    rw [finiteTwistedMoment_zero]
    simp [sineWindow]
    <;> ring
  let f := fun t : ℝ => exp (I * t * q)
  have hi : IntervalIntegrable f volume (T / 2) T :=
    (show Continuous f by unfold f; fun_prop).intervalIntegrable _ _
  have he : (∫ t in T / 2..T, f t).re = ∫ t in T / 2..T, Real.cos (q * t) := by
    have h : (∫ t in T / 2..T, (f t).re) = (∫ t in T / 2..T, f t).re :=
      Complex.reCLM.intervalIntegral_comp_comm hi
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t _
    change (exp (I * (t : ℂ) * q)).re = Real.cos (q * t)
    rw [show I * (t : ℂ) * q = ((q * t : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      add_re, Complex.ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  simp only [finiteTwistedMoment, norm_one, one_pow, Complex.ofReal_one, one_mul]
  change (∫ t in T / 2..T, f t).re = _
  rw [he, intervalIntegral.integral_comp_mul_left Real.cos hq, integral_cos, smul_eq_mul,
    sineWindow, if_neg hq]
  exact (div_eq_inv_mul _ _).symm

def movingSineSum (T : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ highIndices T k, ∑ n ∈ highIndices T k, if m = n then 0 else
    highCoeff T k m * highCoeff T k n * sineWindow T (Real.log n - Real.log m)

theorem movingHighEnergy_eq_sine {T : ℝ} {k : ℕ} (ht : 2 ≤ T) (hn : 1 ≤ movingLength T k) :
    movingHighEnergy T k = (∑ n ∈ highIndices T k, highCoeff T k n ^ 2) * (T / 2) +
      movingSineSum T k := by
  let S := highIndices T k
  let a := fun n => (highCoeff T k n : ℂ)
  let ω := fun n : ℕ => -Real.log n
  have ht0 : 0 < T := by linarith
  have he (t : ℝ) : (1 : ℂ) * (∑ n ∈ S, a n * exp (I * t * ω n)) = movingHigh T k t := by
    rw [one_mul, movingHigh_eq_wave ht hn, wave]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hw : I * ((t / T : ℝ) : ℂ) * (-scaledLog T n : ℝ) = I * t * ω n := by
      unfold ω scaledLog
      push_cast
      have htc : (T : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      field_simp
    rw [hw]
  have h := integral_finite_sum_norm_sq_diagonal S a ω (fun _ => 1)
    (T / 2) T continuousOn_const
  have hi : (∫ _ in T / 2..T, ‖(1 : ℂ)‖ ^ 2) = T / 2 := by
    rw [intervalIntegral.integral_const, norm_one, one_pow, smul_eq_mul]
    ring
  simp only [he,hi] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at hre
  simp only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hre
  rw [movingHighEnergy,hre]
  congr 1
  rw [finiteTwistedOffDiagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hmn : m = n
  · simp [hmn]
  · rw [if_neg hmn, if_neg hmn, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, unit_twist_real,
      show ω m - ω n = Real.log n - Real.log m by unfold ω; ring]

def MovingSineUpper (B : ℝ) : Prop :=
  ∃ K U : ℝ, 0 ≤ K ∧ ∀ T : ℝ, U ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingSineSum T k ≤ K * T * Real.exp (-2 * (k : ℝ))

theorem moving_energy_iff_sine {B : ℝ} (hB : 0 < B) :
    MovingEnergyUpper B ↔ MovingSineUpper B := by
  rw [moving_energy_iff_high hB]
  obtain ⟨V,hV⟩ := eventually_atTop.mp ((movingLength_bounds hB).and
    ((highCoeff_diagonal hB).and (eventually_ge_atTop (2 : ℝ))))
  constructor
  · rintro ⟨K,U,hK,h⟩
    refine ⟨K,max U V,hK,?_⟩
    intro T ht hd k hk hb
    obtain ⟨hl,_,ht2⟩ := hV T ((le_max_right _ _).trans ht)
    have he := h T ((le_max_left _ _).trans ht) hd k hk hb
    rw [movingHighEnergy_eq_sine ht2 (hl k hk hb).2.1] at he
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (Finset.sum_nonneg
      (fun i _ => sq_nonneg _)) (by linarith))) he
  · rintro ⟨K,U,hK,h⟩
    refine ⟨K + 4 * Real.exp 2 + 4,max U V,by positivity,?_⟩
    intro T ht hd k hk hb
    obtain ⟨hl,hc,ht2⟩ := hV T ((le_max_right _ _).trans ht)
    rw [movingHighEnergy_eq_sine ht2 (hl k hk hb).2.1]
    have hi := mul_le_mul_of_nonneg_right (hc k hk hb) (by linarith : 0 ≤ T / 2)
    linarith only [hi,h T ((le_max_left _ _).trans ht) hd k hk hb]

theorem moving_energy_three_sevenths_iff_sine :
    MovingEnergyUpper (3 / 7) ↔ MovingSineUpper (3 / 7) :=
  moving_energy_iff_sine (by norm_num)

theorem moving_energy_75_14_iff_sine :
    MovingEnergyUpper (75 / 14) ↔ MovingSineUpper (75 / 14) :=
  moving_energy_iff_sine (by norm_num)

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.movingHighEnergy_eq_sine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms movingHighEnergy_eq_sine

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.moving_energy_iff_sine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_energy_iff_sine

end RiemannResearch.Analysis.ConreyBaluyot
