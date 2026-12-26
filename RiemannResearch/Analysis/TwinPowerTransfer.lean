/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TwinPrimorialResidual
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A unit cross coefficient and the diagonal of a positive Gram form

Source: user-provided Prime Pair Correlation note on the positive Gram
diagonal, 22 December 2026. The two energies use exactly the same sites.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.TwinPowerTransfer
open TwinPrimorialResidual

/-- The polynomial of the symmetric matrix with mixed entry 1/2. -/
def unitPSD (a c : ℝ) : Prop := ∀ x y : ℝ, 0 ≤ a*x^2 + x*y + c*y^2

theorem unitPSD_bounds {a c : ℝ} (h : unitPSD a c) :
    0 < a ∧ 0 < c ∧ 1/4 ≤ a*c ∧ 1 ≤ a+c := by
  have ha : 0 < a := by
    by_contra! hn
    nlinarith only [h (-(c+1)) 1, mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (-(c+1)))]
  have hc : 0 < c := by
    by_contra! hn
    nlinarith only [h 1 (-(a+1)), mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (-(a+1)))]
  refine ⟨ha, hc, ?_, by nlinarith only [h 1 (-1)]⟩
  by_contra! hn
  nlinarith only [h (-1) (2*a), mul_lt_mul_of_pos_left hn ha]

theorem diagonal_lower {a c U V L : ℝ} (h : unitPSD a c)
    (hl : 0 ≤ L) (hu : L ≤ U) (hv : L ≤ V) : L ≤ a*U + c*V := by
  obtain ⟨ha,hc,_,ht⟩ := unitPSD_bounds h
  nlinarith only [mul_le_mul_of_nonneg_left hu ha.le, mul_le_mul_of_nonneg_left hv hc.le,
    mul_le_mul_of_nonneg_right ht hl]

theorem sharp_gram : unitPSD (1/2) (1/2) ∧ (1/2 : ℝ) + 1/2 = 1 := by
  refine ⟨?_, by norm_num⟩
  intro x y
  nlinarith only [sq_nonneg (x+y)]

def gramEnergy (s : Finset ℕ) (u v : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ s, (u n + t * v n)^2 / 2

theorem gramEnergy_nonneg (s : Finset ℕ) (u v : ℕ → ℝ) (t : ℝ) :
    0 ≤ gramEnergy s u v t :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)

theorem gram_polarization (s : Finset ℕ) (u v : ℕ → ℝ) :
    gramEnergy s u v 1 - gramEnergy s u v (-1) = 2 * pair s u v := by
  rw [gramEnergy, gramEnergy, pair, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun n _ => by ring

theorem gram_both_orders :
    (∃ u v : ℕ → ℝ, gramEnergy {1} u v 1 < gramEnergy {1} u v (-1)) ∧
    (∃ u v : ℕ → ℝ, gramEnergy {1} u v (-1) < gramEnergy {1} u v 1) := by
  constructor
  · exact ⟨fun _ => 1, fun _ => -1, by norm_num [gramEnergy]⟩
  · exact ⟨fun _ => 1, fun _ => 1, by norm_num [gramEnergy]⟩

end RiemannResearch.Analysis.TwinPowerTransfer

/-!
# Shift two and proper powers at the scale of one pair

Source: user-selected Prime Pair Correlation entry on Gram diagonals
(22 December 2026). The fixed shift uses the Chebyshev estimate from
Mathlib via LogarithmicPrimePairs.pairBlock_sub_primeOnly_bound.
The large ratio below is a ratio of error budgets, not a lower bound
for the actual sum over proper powers.
-/

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TwinPowerTransfer
open LogarithmicPrimePairs

def block (X : ℕ) := Ioc X (2*X)

def raw (X : ℕ) : ℝ := ∑ n ∈ block X, Λ n * Λ (n+2)

def leakage (X : ℕ) := raw X - primeOnlyBlock X (2*X) 2

/-- A prime power with composite value. -/
def proper (n : ℕ) : Prop := IsPrimePow n ∧ ¬n.Prime

theorem proper_iff (n : ℕ) :
    proper n ↔ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p^k = n := by
  constructor
  · rintro ⟨hpow,hn⟩
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    refine ⟨p,k,hp,?_,rfl⟩
    by_contra! h
    have he : k = 1 := by omega
    exact hn (by simpa [he] using hp)
  · rintro ⟨p,k,hp,hk,rfl⟩
    refine ⟨(isPrimePow_nat_iff _).mpr ⟨p,k,hp,by omega,rfl⟩, ?_⟩
    exact Nat.Prime.not_prime_pow hk

open Classical in
theorem leakage_exact (X : ℕ) :
    leakage X = ∑ n ∈ (block X).filter (fun n => proper n ∨ proper (n+2)),
      Λ n * Λ (n+2) := by
  rw [leakage, raw, primeOnlyBlock, sum_filter, block, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases ha : IsPrimePow n
  · by_cases hb : IsPrimePow (n+2)
    · by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;>
        simp [proper, ha, hb, hp, hq]
    · simp [vonMangoldt_eq_zero_iff.mpr hb]
  · simp [vonMangoldt_eq_zero_iff.mpr ha]

def onePair (X : ℕ) : ℝ := (Real.log X)^2 / X

def envelope (k X : ℕ) : ℝ := Real.sqrt X * (Real.log X)^k / X

/-- The one fixed shift costs only one logarithm. -/
theorem leakage_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 4 ≤ X →
      0 ≤ leakage X ∧ leakage X ≤ C * (Real.sqrt X * Real.log X) := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨4 * max 1 c * Real.sqrt 4, by positivity, ?_⟩
  intro X hX
  have h4 : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hx : (0:ℝ) < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hb : 2*X+2 ≤ ⌊4*(X:ℝ)⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast (by omega : 2*X+2 ≤ 4*X)
  have hm (n : ℕ) (hn : n ≤ 2*X+2) : Λ n ≤ 2*Real.log X := by
    by_cases hz : n = 0
    · subst n
      simpa using (show (0:ℝ) ≤ 2*Real.log X by positivity)
    have hn' : (n:ℝ) ≤ 4*X := by exact_mod_cast (by omega : n ≤ 4*X)
    refine (vonMangoldt_le_log (n := n)).trans ?_
    refine (Real.log_le_log (by positivity) hn').trans ?_
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 4) h4]
  have hv := pairBlock_sub_primeOnly_bound (a := X) hb (by positivity) hm
  refine ⟨hv.1, hv.2.trans ?_⟩
  have hs := (hc (4*X)).trans (mul_le_mul_of_nonneg_right (le_max_right 1 c)
    (Real.sqrt_nonneg _))
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(2*Real.log X))).trans ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  exact le_of_eq (by ring)

theorem usual_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      0 ≤ leakage X ∧ leakage X ≤ C * (Real.sqrt X * (Real.log X)^3) := by
  obtain ⟨C,hC,h⟩ := leakage_bound
  refine ⟨C,hC,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (4:ℕ)] with X hl hx
  obtain ⟨h₀,h₁⟩ := h X hx
  refine ⟨h₀, h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (Real.sqrt_nonneg _)) hC.le)⟩
  simpa only [pow_one] using
    (pow_le_pow_right₀ (show 1 ≤ Real.log X from hl) (by decide : (1:ℕ) ≤ 3))

theorem envelope_zero (k : ℕ) :
    Tendsto (envelope k) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (Real.log x)^k / Real.sqrt x) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using
      Real.tendsto_pow_log_div_pow_atTop ((1:ℝ)/2) k (by norm_num)
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
  change (Real.log X)^k / Real.sqrt X = envelope k X
  rw [envelope, div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_right_comm (Real.sqrt X), Real.mul_self_sqrt (by positivity), mul_comm]

theorem leakage_zero : Tendsto (fun X : ℕ => leakage X / X) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := leakage_bound
  have hl := (envelope_zero 1).const_mul C
  rw [mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_ge_atTop (4:ℕ)] with X hX
  obtain ⟨h0,h1⟩ := hC X hX
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by positivity)),
    envelope, pow_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- The two normalized statistics have the same limit whenever either converges. -/
theorem asymptotic_iff (L : ℝ) :
    Tendsto (fun X : ℕ => raw X / X) atTop (𝓝 L) ↔
    Tendsto (fun X : ℕ => primeOnlyBlock X (2*X) 2 / X) atTop (𝓝 L) := by
  constructor
  · intro h
    simpa only [leakage, sub_div, sub_sub_cancel, sub_zero] using h.sub leakage_zero
  · intro h
    simpa only [leakage, sub_div, sub_add_cancel, zero_add] using leakage_zero.add h

theorem onePair_pos {X : ℕ} (hx : 1 < X) : 0 < onePair X := by
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  unfold onePair
  positivity

/-- Even the sharper majorant admits errors of arbitrarily many pair units. -/
theorem sharp_ratio :
    Tendsto (fun X => envelope 1 X / onePair X) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hl := (envelope_zero 1).const_mul b
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (1:ℕ)] with X he hx
  have hx' : (0:ℝ) < X := by positivity
  have hs : 0 < Real.sqrt X := by positivity
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hu : envelope 1 X * (envelope 1 X / onePair X) = 1 := by
    unfold envelope onePair
    rw [pow_one]
    field_simp
    nlinarith [Real.sq_sqrt hx'.le]
  have hp : 0 < envelope 1 X := by unfold envelope; positivity
  apply le_of_mul_le_mul_left _ hp
  rw [hu, mul_comm]
  exact he.le

theorem usual_ratio :
    Tendsto (fun X => envelope 3 X / onePair X) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (1:ℝ)), eventually_gt_atTop (1:ℕ),
    sharp_ratio.eventually (eventually_ge_atTop b)] with X hl hx hb
  refine hb.trans ?_
  refine div_le_div_of_nonneg_right ?_ (onePair_pos hx).le
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    (by positivity)
  exact pow_le_pow_right₀ (show 1 ≤ Real.log X from hl) (by decide)

open CalibratedTwins TiltedPrimeOrdinate

/-- Normalize every jump before applying the mask, including the shifted endpoint. -/
def scaledLambda (X n : ℕ) : ℝ := Real.log X * (Λ n / Real.log n)

open Classical in
def removed (X n : ℕ) : ℝ := if proper n then scaledLambda X n else 0

theorem mask_exact (X : ℕ) : scaledLambda X - removed X = primeWeight X := by
  classical
  funext n
  rw [Pi.sub_apply, removed, primeWeight, indicator]
  by_cases hp : n.Prime
  · have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hp.one_lt)
    simp [proper, hp, scaledLambda, vonMangoldt_apply_prime hp, div_self hl.ne']
  · by_cases h : IsPrimePow n
    · simp [proper, h, hp]
    · simp [proper, hp, h, scaledLambda, vonMangoldt_eq_zero_iff.mpr h]

/-- Before masking, the site p^k supplies exactly 1/k of the prime weight. -/
theorem scaledLambda_pow (X : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    scaledLambda X (p^k) = Real.log X / k := by
  have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  rw [scaledLambda, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp,
    Nat.cast_pow, Real.log_pow]
  field_simp

theorem removed_pow (X : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    removed X (p^k) = Real.log X / k := by
  have h := (proper_iff _).mpr ⟨p,k,hp,hk,rfl⟩
  rw [removed, if_pos h, scaledLambda_pow X hp (by omega)]

/-- A single proper square can contribute exactly half of the signal of
one pair. This is a statement about the individual row (7,9). -/
theorem square_row (X : ℕ) :
    scaledLambda X 7 * scaledLambda X (7+2) / X = onePair X / 2 ∧
    primeWeight X 7 * primeWeight X (7+2) = 0 := by
  have he := scaledLambda_pow X (p := 7) (k := 1) (by decide) (by decide)
  rw [pow_one, Nat.cast_one, div_one] at he
  constructor
  · rw [he, show 7+2 = (3:ℕ)^2 by decide,
      scaledLambda_pow X (by decide : Nat.Prime 3) (by decide)]
    rw [Nat.cast_ofNat, onePair]
    ring
  · simp only [primeWeight, indicator, if_neg (show ¬Nat.Prime (7+2) by decide), mul_zero]

theorem scaled_bounds {X n : ℕ} (hx : 1 < X) (hn : X < n) :
    0 ≤ scaledLambda X n ∧ scaledLambda X n ≤ Λ n := by
  have hX := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hN := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hx.trans hn)
  have hm := Real.log_le_log (by positivity : 0 < (X:ℝ)) (Nat.cast_le.mpr hn.le)
  rw [scaledLambda, ← mul_div_assoc]
  refine ⟨div_nonneg (mul_nonneg hX.le vonMangoldt_nonneg) hN.le,
    (div_le_iff₀ hN).mpr ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hm vonMangoldt_nonneg

/-- Control the actual normalized jump correlation by the raw error.
The two unweighted indicators are multiplied by the same window logarithm. -/
theorem scaled_leakage {X : ℕ} (hx : 1 < X) :
    0 ≤ corr X (scaledLambda X) (scaledLambda X) - corr X (primeWeight X) (primeWeight X) ∧
    corr X (scaledLambda X) (scaledLambda X) - corr X (primeWeight X) (primeWeight X) ≤
      leakage X / X := by
  have hr (n : ℕ) (hn : n ∈ block X) :
      0 ≤ scaledLambda X n * scaledLambda X (n+2) - primeWeight X n * primeWeight X (n+2) ∧
      scaledLambda X n * scaledLambda X (n+2) - primeWeight X n * primeWeight X (n+2) ≤
        Λ n * Λ (n+2) - (if n.Prime ∧ (n+2).Prime then Λ n * Λ (n+2) else 0) := by
    have h := (mem_Ioc.mp hn).1
    obtain ⟨hl,hu⟩ := scaled_bounds hx h
    obtain ⟨hl',hu'⟩ := scaled_bounds hx (by omega : X < n+2)
    by_cases hp : n.Prime ∧ (n+2).Prime
    · have hh (m : ℕ) (hm : m.Prime) : scaledLambda X m = primeWeight X m := by
        have he := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm.one_lt)
        simp [scaledLambda, primeWeight, indicator, hm, vonMangoldt_apply_prime hm,
          div_self he.ne']
      rw [if_pos hp, hh _ hp.1, hh _ hp.2, sub_self, sub_self]
      exact ⟨le_rfl,le_rfl⟩
    · have hz : primeWeight X n * primeWeight X (n+2) = 0 := by
        rcases not_and_or.mp hp with h₁|h₂
        · simp [primeWeight, indicator, h₁]
        · simp [primeWeight, indicator, h₂]
      rw [if_neg hp, hz, sub_zero, sub_zero]
      exact ⟨mul_nonneg hl hl', mul_le_mul hu hu' hl' vonMangoldt_nonneg⟩
  rw [corr, corr, ← sub_div, ← sum_sub_distrib, leakage, raw, block,
    primeOnlyBlock, ← sum_sub_distrib]
  exact ⟨div_nonneg (sum_nonneg fun n hn => (hr n hn).1) (by positivity),
    div_le_div_of_nonneg_right (sum_le_sum fun n hn => (hr n hn).2) (by positivity)⟩

theorem scaled_limit :
    Tendsto (fun X => corr X (scaledLambda X) (scaledLambda X) -
      corr X (primeWeight X) (primeWeight X)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ leakage_zero
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
  obtain ⟨hl,hu⟩ := scaled_leakage hx
  rw [Real.norm_eq_abs, abs_of_nonneg hl]
  exact hu

/-- The background may be arbitrary. It stays in the residual at a deleted site. -/
def correction (X : ℕ) (g : ℕ → ℝ) :=
  corr X (removed X) (scaledLambda X - g) +
  corr X (scaledLambda X - g) (removed X) -
  corr X (removed X) (removed X)

theorem corrected_residual (X : ℕ) (g : ℕ → ℝ) :
    corr X (scaledLambda X - g) (scaledLambda X - g) - correction X g =
      corr X (primeWeight X - g) (primeWeight X - g) := by
  rw [← mask_exact X]
  unfold correction corr
  simp only [← add_div, ← sub_div, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun n _ => by simp only [Pi.sub_apply]; ring

/-- Two nonnegative energies on the same ordered interval. -/
def energy (X : ℕ) (f : ℕ → ℝ) (t : ℝ) :=
  gramEnergy (block X) f (fun n => f (n+2)) t

theorem energy_corr (X : ℕ) (f : ℕ → ℝ) :
    (energy X f 1 - energy X f (-1)) / (2*(X:ℝ)) = corr X f f := by
  rw [energy, energy, gram_polarization, TwinPrimorialResidual.pair, block, corr,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- A signed detector using the jumps and the two energy readings.
The comparison terms are computed after masking. -/
def detector (X : ℕ) (g : ℕ → ℝ) : ℝ :=
  (energy X (scaledLambda X - g) 1 - energy X (scaledLambda X - g) (-1)) /
    (2*(X:ℝ)) - correction X g +
    corr X (scaledLambda X - removed X) g +
    corr X g (scaledLambda X - removed X) - corr X g g

theorem detector_exact (X : ℕ) (g : ℕ → ℝ) :
    detector X g = onePair X * count (block X) := by
  rw [detector, energy_corr, corrected_residual, mask_exact, residual_exact, twin_rate]
  unfold onePair count block
  ring

theorem block_covers : Covers block := by
  apply Eventually.of_forall
  intro X
  exact ⟨fun _ hn => (mem_Ioc.mp hn).1, fun _ h k _ _ => mem_Ioc.mpr ⟨h,k⟩⟩

/-- The half-unit threshold permits inexact cancellation, if the remaining
error is strictly smaller than half a pair. -/
theorem half_test {X : ℕ} (hx : 1 < X) (g : ℕ → ℝ) {z : ℝ}
    (he : |z - detector X g| < onePair X / 2) :
    onePair X / 2 < z ↔ 0 < count (block X) := by
  rw [detector_exact, abs_lt] at he
  constructor
  · intro h
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero, sub_zero] at he
    exact h.not_ge he.2.le
  · intro h
    have hc : (1:ℝ) ≤ count (block X) := by
      exact_mod_cast (show 1 ≤ count (block X) from h)
    linarith only [he.1, mul_le_mul_of_nonneg_left hc (onePair_pos hx).le]

theorem infinite_iff (g : ℕ → ℕ → ℝ) (z : ℕ → ℝ)
    (he : ∀ᶠ X in atTop, |z X - detector X (g X)| < onePair X / 2) :
    Twins ↔ ∃ᶠ X in atTop, onePair X / 2 < z X := by
  rw [← count_iff block_covers]
  constructor
  · intro h
    apply (h.and_eventually (he.and (eventually_gt_atTop 1))).mono
    rintro X ⟨hc,hz,hx⟩
    exact (half_test hx (g X) hz).mpr hc
  · intro h
    apply (h.and_eventually (he.and (eventually_gt_atTop 1))).mono
    rintro X ⟨hc,hz,hx⟩
    exact (half_test hx (g X) hz).mp hc

/-- A full uncertainty interval of half a pair cannot distinguish zero
from one. This is independent of the way the estimate was obtained. -/
theorem half_ambiguous {X : ℕ} (hx : 1 < X) :
    ∃ z : ℝ, |z - 0| ≤ onePair X / 2 ∧ |z - onePair X| ≤ onePair X / 2 := by
  refine ⟨onePair X / 2, ?_, ?_⟩ <;> rw [abs_le] <;>
    constructor <;> linarith [onePair_pos hx]

/-- One positive corrected value arbitrarily far out suffices, with no
density premise. This is an equivalence, with neither side assumed. -/
theorem positive_iff (g : ℕ → ℕ → ℝ) :
    Twins ↔ ∃ᶠ X in atTop, 0 < detector X (g X) := by
  rw [← count_iff block_covers]
  constructor
  · intro h
    apply (h.and_eventually (eventually_gt_atTop 1)).mono
    rintro X ⟨hc,hx⟩
    rw [detector_exact]
    exact mul_pos (onePair_pos hx) (Nat.cast_pos.mpr hc)
  · intro h
    apply h.mono
    intro X hX
    rw [detector_exact] at hX
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hX
    exact lt_irrefl _ hX

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.leakage_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leakage_bound

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.usual_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms usual_ratio

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.asymptotic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms asymptotic_iff

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.scaled_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaled_limit

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.detector_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms detector_exact

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.positive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_iff

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.infinite_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms infinite_iff

end RiemannResearch.Analysis.TwinPowerTransfer

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TwinPowerTransfer
open LogarithmicPrimePairs CalibratedTwins

theorem primeOnly_count_squeeze {X : ℕ} (hx : 1 < X) :
    onePair X * (count (block X) : ℝ) ≤ primeOnlyBlock X (2*X) 2 / X ∧
    primeOnlyBlock X (2*X) 2 / X ≤
      (1 + Real.log 4 / Real.log X)^2 * (onePair X * (count (block X) : ℝ)) := by
  let J := (block X).filter fun n => n.Prime ∧ (n+2).Prime
  have hp : (1:ℝ) < X := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hp
  have hl := Real.log_pos hp
  have hb (m : ℕ) (ha : X < m) (hc : m ≤ 4*X) :
      Real.log X ≤ Real.log m ∧ Real.log m ≤ Real.log 4 + Real.log X := by
    have h₁ : (X:ℝ) ≤ m := by exact_mod_cast ha.le
    have h₂ : (m:ℝ) ≤ 4*X := by exact_mod_cast hc
    refine ⟨Real.log_le_log hx0 h₁, ?_⟩
    rw [← Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hx0.ne']
    exact Real.log_le_log (hx0.trans_le h₁) h₂
  have hr (n : ℕ) (hn : n ∈ J) :
      Real.log X ^ 2 ≤ Λ n * Λ (n+2) ∧
      Λ n * Λ (n+2) ≤ (Real.log 4 + Real.log X)^2 := by
    obtain ⟨h, h₁, h₂⟩ := mem_filter.mp hn
    obtain ⟨ha,hc⟩ := mem_Ioc.mp h
    obtain ⟨a,b⟩ := hb n ha (by omega)
    obtain ⟨c,d⟩ := hb (n+2) (by omega) (by omega)
    rw [vonMangoldt_apply_prime h₁, vonMangoldt_apply_prime h₂, sq, sq]
    exact ⟨mul_le_mul a c hl.le (hl.le.trans a),
      mul_le_mul b d (hl.le.trans c) ((hl.le.trans a).trans b)⟩
  have he : primeOnlyBlock X (2*X) 2 = ∑ n ∈ J, Λ n * Λ (n+2) := by
    simp only [primeOnlyBlock, J, block, sum_filter]
  have hs (t : ℝ) : (∑ _n ∈ J, t) = t * (count (block X) : ℝ) := by
    change (∑ _n ∈ J, t) = t * (J.card : ℝ)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hq : (1 + Real.log 4 / Real.log X) * Real.log X =
      Real.log 4 + Real.log X := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hl.ne', add_comm]
  rw [he]
  constructor
  · rw [onePair, div_mul_eq_mul_div, ← hs]
    exact div_le_div_of_nonneg_right (sum_le_sum fun n hn => (hr n hn).1) hx0.le
  · calc
      _ ≤ (∑ _n ∈ J, (Real.log 4 + Real.log X)^2) / (X:ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun n hn => (hr n hn).2) hx0.le
      _ = _ := by rw [hs, ← hq, mul_pow, onePair]; ring

theorem raw_count_iff (C : ℝ) :
    Tendsto (fun X : ℕ => raw X / X) atTop (𝓝 C) ↔
    Tendsto (fun X : ℕ => onePair X * (count (block X) : ℝ)) atTop (𝓝 C) := by
  rw [asymptotic_iff C]
  let P := fun X : ℕ => primeOnlyBlock X (2*X) 2 / X
  let T := fun X : ℕ => onePair X * (count (block X) : ℝ)
  let Q := fun X : ℕ => (1 + Real.log 4 / Real.log X)^2
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hD : Tendsto (fun X : ℕ => Real.log 4 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hQ : Tendsto Q atTop (𝓝 1) := by
    simpa only [add_zero, one_pow, Q] using
      ((tendsto_const_nhds (x := (1:ℝ))).add hD).pow 2
  have hB : ∀ᶠ X in atTop, T X ≤ P X ∧ P X ≤ Q X * T X :=
    (eventually_gt_atTop (1:ℕ)).mono fun _ hx => primeOnly_count_squeeze hx
  change Tendsto P atTop (𝓝 C) ↔ Tendsto T atTop (𝓝 C)
  constructor
  · intro hP
    have h := hP.div hQ one_ne_zero
    rw [div_one] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hP
    · filter_upwards [hB, hQ.eventually (lt_mem_nhds zero_lt_one)] with X hb hq
      exact (div_le_iff₀ hq).mpr (hb.2.trans_eq (mul_comm _ _))
    · exact hB.mono fun _ h' => h'.1
  · intro hT
    have h := hQ.mul hT
    rw [one_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hT h
      (hB.mono fun _ h' => h'.1) (hB.mono fun _ h' => h'.2)

end RiemannResearch.Analysis.TwinPowerTransfer

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.primeOnly_count_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.TwinPowerTransfer.primeOnly_count_squeeze

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.raw_count_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.TwinPowerTransfer.raw_count_iff

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TwinPowerTransfer
open CalibratedTwins

/-- The natural indices in a dyadic interval with real endpoints. -/
noncomputable def floorBlock (x : ℝ) : Finset ℕ := Ioc ⌊x⌋₊ ⌊2*x⌋₊

theorem floorBlock_split {x : ℝ} (hx : 0 ≤ x) :
    floorBlock x = block ⌊x⌋₊ ∨
    floorBlock x = insert (2*⌊x⌋₊+1) (block ⌊x⌋₊) := by
  have lo : 2*⌊x⌋₊ ≤ ⌊2*x⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le hx]
  have hi : ⌊2*x⌋₊ < 2*⌊x⌋₊+2 := by
    apply (Nat.floor_lt (by positivity : 0 ≤ 2*x)).mpr
    push_cast
    linarith [Nat.lt_floor_add_one x]
  rcases (show ⌊2*x⌋₊ = 2*⌊x⌋₊ ∨ ⌊2*x⌋₊ = 2*⌊x⌋₊+1 by omega) with h|h
  · left
    rw [floorBlock, h, block]
  · right
    ext n
    simp only [floorBlock, block, h, mem_insert, mem_Ioc]
    omega

theorem floorBlock_iff (F : Finset ℕ → ℝ) (k : ℕ) (C : ℝ)
    (he : Tendsto (fun n : ℕ => Real.log n ^ k / n *
      (F (insert (2*n+1) (block n)) - F (block n))) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => Real.log x ^ k / x * F (floorBlock x)) atTop (𝓝 C) ↔
    Tendsto (fun n : ℕ => Real.log n ^ k / n * F (block n)) atTop (𝓝 C) := by
  constructor
  · intro h
    refine (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards with n
    have h2 : 2*(n:ℝ) = ((2*n:ℕ):ℝ) := by push_cast <;> rfl
    simp only [Function.comp_apply, floorBlock, h2, Nat.floor_natCast, block]
  intro hn
  have hf := tendsto_nat_floor_atTop (α := ℝ)
  have hr : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ) / x) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  have hL := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hf)
  have hD := (hr.log one_ne_zero).div_atTop hL
  have hQ := ((tendsto_const_nhds (x := (1:ℝ))).sub hD).pow k
  rw [sub_zero, one_pow] at hQ
  have hE := (he.comp hf).norm
  rw [norm_zero] at hE
  have hd : Tendsto (fun x : ℝ => Real.log ⌊x⌋₊ ^ k / ⌊x⌋₊ *
      (F (floorBlock x) - F (block ⌊x⌋₊))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rcases floorBlock_split hx with h|h
    · rw [h, sub_self, mul_zero, norm_zero]
      exact norm_nonneg _
    · rw [h]
      exact le_rfl
  have H := (hr.mul hQ).mul ((hn.comp hf).add hd)
  rw [one_mul, one_mul, add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hf.eventually (eventually_gt_atTop (1:ℕ))] with x hx hm
  have hp : (1:ℝ) < ⌊x⌋₊ := by exact_mod_cast (show 1 < ⌊x⌋₊ from hm)
  have hm0 := zero_lt_one.trans hp
  have hl := Real.log_pos hp
  simp only [Function.comp_apply, Real.log_div hm0.ne' hx.ne']
  rw [show 1 - (Real.log ⌊x⌋₊ - Real.log x) / Real.log ⌊x⌋₊ =
    Real.log x / Real.log ⌊x⌋₊ by field_simp <;> ring]
  rw [div_pow]
  field_simp <;> ring

theorem raw_count_floor_iff (C : ℝ) :
    Tendsto (fun x : ℝ => (∑ n ∈ floorBlock x, Λ n * Λ (n+2)) / x) atTop (𝓝 C) ↔
    Tendsto (fun x : ℝ => Real.log x ^ 2 / x * (count (floorBlock x) : ℝ))
      atTop (𝓝 C) := by
  have hz : Tendsto onePair atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / n) atTop (𝓝 0)
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_pow_atTop (1:ℝ) 2 zero_lt_one).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hN (m : ℕ) : 2*m+1 ∉ block m := by
    simp only [block, mem_Ioc]
    omega
  have hw := floorBlock_iff (fun I => ∑ n ∈ I, Λ n * Λ (n+2)) 0 C (by
    have h4 := hz.const_mul 4
    rw [mul_zero] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_ge_atTop (4:ℕ)] with m hm
    have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0:ℝ) < m := by linarith
    have hL := Real.log_pos (show (1:ℝ) < m by linarith)
    have hb (n : ℕ) (hn : 0 < n) (hu : n ≤ 4*m) : Λ n ≤ 2 * Real.log m := by
      refine (vonMangoldt_le_log (n := n)).trans ?_
      refine (Real.log_le_log (by positivity : (0:ℝ) < n)
        (show (n:ℝ) ≤ 4*m by exact_mod_cast hu)).trans ?_
      rw [Real.log_mul (by norm_num) hm0.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ) < 4) hm4]
    rw [sum_insert (hN m), add_sub_cancel_right, pow_zero,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))]
    have h := mul_le_mul (hb (2*m+1) (by omega) (by omega))
      (hb (2*m+1+2) (by omega) (by omega)) vonMangoldt_nonneg (by positivity)
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1 / m)).trans_eq
      (by unfold onePair; ring))
  have hc := floorBlock_iff (fun I => (count I : ℝ)) 2 C (by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_gt_atTop (1:ℕ)] with m hm
    have hp := onePair_pos hm
    have hmiss : 2*m+1 ∉ (block m).filter (fun n => n.Prime ∧ (n+2).Prime) :=
      fun h => hN m (mem_filter.mp h).1
    rw [count, count, filter_insert]
    split
    · rw [card_insert_of_notMem hmiss, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        mul_one]
      change ‖onePair m‖ ≤ onePair m
      rw [Real.norm_eq_abs, abs_of_pos hp]
    · rw [sub_self, mul_zero, norm_zero]
      exact hp.le)
  refine Iff.trans ?_ ((raw_count_iff C).trans hc.symm)
  simpa only [raw, pow_zero, one_div, inv_mul_eq_div] using hw

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.floorBlock_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floorBlock_split

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.floorBlock_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floorBlock_iff

/-- info: 'RiemannResearch.Analysis.TwinPowerTransfer.raw_count_floor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raw_count_floor_iff
end RiemannResearch.Analysis.TwinPowerTransfer
