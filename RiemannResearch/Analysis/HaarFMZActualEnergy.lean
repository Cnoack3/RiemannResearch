/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HaarFMZFiniteEnergy
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moving prime energies of the actual positive-height zeta zeros

Source: user-provided Haar–FMZ note, section 2. We choose a larger height
to use only the internal unconditional log-log mode estimate. This gives
one height for *all* positive tests below Y, including adaptive choices.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HaarFMZEnergy
open ActualZeroOrdinate

def height (Y : ℝ) := Real.exp (Y^10)

def mode (T : ℝ) (p : ℕ) := ordinateSum T (Real.log p) / (T : ℂ)

def primes (Y : ℝ) := (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime

def energy (T Y : ℝ) (f : ℕ → ℝ) :=
  ∑ p ∈ primes Y, energyWeight p (f p) * ‖mode T p‖ ^ 2

def weightCap := 4 * Real.pi ^ 2 / Real.log 2

theorem weightCap_pos : 0 < weightCap := by
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold weightCap
  positivity

theorem prime_main {p : ℕ} (hp : p.Prime) :
    rationalLandauMain p 1 = Real.log p / (2 * Real.pi * Real.sqrt p) := by
  rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (by decide) hp.one_lt]
  simp [ArithmeticFunction.vonMangoldt_apply_prime hp]

theorem mode_bound :
    ∀ᶠ Y : ℝ in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Y →
    ‖mode (height Y) p + (rationalLandauMain p 1 : ℂ)‖ ≤ 1 / Y^5 := by
  obtain ⟨K,hK,h⟩ := eventually_rational_ordinate_remainder_loglog
  have hT : Tendsto height atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 10 ≠ 0))
  filter_upwards [hT.eventually h, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (K*100)] with Y hY h1 hbig p hp hpy
  have hy := zero_lt_one.trans_le h1
  have hpp : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hll : 0 ≤ Real.log p := Real.log_nonneg hpp.le
  have h := hY p 1 le_rfl hp.one_lt
  rw [Nat.cast_one,div_one] at h
  refine h.trans ?_
  have hlog : Real.log Y ≤ Y := Real.log_le_self hy.le
  have hlog0 := Real.log_nonneg h1
  have hlog' : 1 + Real.log p ≤ Y := by
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans hpp), hpy]
  rw [horizontalLogRate, height, Real.log_exp, Real.log_pow, Nat.cast_ofNat]
  calc
    _ ≤ K * ((10 * Y)^2 / Y^10) * Y^2 := by gcongr
    _ = K*100 / Y^6 := by field_simp; ring
    _ ≤ Y / Y^6 := by gcongr
    _ = _ := by field_simp

theorem prime_bounds {Y : ℝ} (hY : 1 ≤ Y) {p : ℕ} (hp : p ∈ primes Y) :
    p.Prime ∧ 1 < (p:ℝ) ∧ (p:ℝ) ≤ Y := by
  obtain ⟨hm,hpr⟩ := Finset.mem_filter.mp hp
  refine ⟨hpr,by exact_mod_cast hpr.one_lt,?_⟩
  exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by linarith))

/-- Finite transfer at an arbitrary height with a uniform mode certificate. -/
theorem energy_of_mode {Y T : ℝ} (hY : 1 ≤ Y)
    (h : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Y →
      ‖mode T p + (rationalLandauMain p 1 : ℂ)‖ ≤ 1 / Y^5)
    (X : ℝ) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (f : ℕ → ℝ) (hf : ∀ p ∈ primes X, 0 ≤ f p ∧ f p ≤ 1) :
    |energy T X f - ∑ p ∈ primes X, f p * Real.log p| ≤ 3 * weightCap / Y^2 := by
  have hy := zero_lt_one.trans_le hY
  let w := fun p : ℕ => energyWeight p (f p)
  let b := fun p : ℕ => rationalLandauMain p 1
  have hc : ((primes X).card : ℝ) ≤ Y := by
    have h' : (primes X).card ≤ ⌊X⌋₊ := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    exact (Nat.cast_le.mpr h').trans ((Nat.floor_le (zero_le_one.trans hX)).trans hXY)
  have hw (p : ℕ) (hp : p ∈ primes X) : 0 ≤ w p ∧ w p ≤ weightCap * Y := by
    obtain ⟨hpr, hpp, hpy⟩ := prime_bounds hX hp
    obtain ⟨h0,h1⟩ := hf p hp
    have hlog := Real.log_pos hpp
    have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    have hpy := hpy.trans hXY
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hle := Real.log_le_log (by norm_num : (0:ℝ)<2) h2
    dsimp only [w, energyWeight, weightCap]
    constructor
    · positivity
    · rw [div_mul_eq_mul_div]
      calc
        _ ≤ 4 * Real.pi ^ 2 * 1 * Y / Real.log 2 := by gcongr
        _ = _ := by rw [mul_one]
  have hb (p : ℕ) (hp : p ∈ primes X) : 0 ≤ b p ∧ b p ≤ Y := by
    obtain ⟨hpr,_,hpy⟩ := prime_bounds hX hp
    exact ⟨rationalLandauMain_nonneg _ _, (rationalLandauMain_le_log
      (show 1 ≤ (1:ℕ) from le_rfl) hpr.one_lt).trans
        ((Real.log_le_self (Nat.cast_nonneg _)).trans (hpy.trans hXY))⟩
  have he := uniform_sum_bound (primes X) w b (mode T) hY weightCap_pos hc hw hb
    (fun p hp => h p (prime_bounds hX hp).1 ((prime_bounds hX hp).2.2.trans hXY))
  have hid : (∑ p ∈ primes X, w p * b p ^ 2) = ∑ p ∈ primes X, f p * Real.log p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpr,hpp,_⟩ := prime_bounds hX hp
    rw [show b p = _ from prime_main hpr]
    exact log_energy_identity p (f p) hpp
  rw [hid] at he
  exact he

/-- One finite sampling time simultaneously reads every weight in the unit cube. -/
theorem energy_uniform :
    ∀ᶠ Y : ℝ in atTop, ∀ X : ℝ, 1 ≤ X → X ≤ Y → ∀ f : ℕ → ℝ, (∀ p ∈ primes X, 0 ≤ f p ∧ f p ≤ 1) →
      |energy (height Y) X f - ∑ p ∈ primes X, f p * Real.log p| ≤
        3 * weightCap / Y^2 := by
  filter_upwards [mode_bound, eventually_ge_atTop (1:ℝ)] with Y h hY
  exact energy_of_mode hY h

end RiemannResearch.Analysis.HaarFMZEnergy
