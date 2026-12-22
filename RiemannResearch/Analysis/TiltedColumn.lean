/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.CalibratedMultiplicity
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniform tilted marks at finite height

Source: Section 4 of THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md.
The deletion height is arbitrary. The Landau bound below retains the
lower-order term and the cost of deleting a single occurrence.
-/
noncomputable section
open Finset Zeta23
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate
open ActualZeroOrdinate CalibratedTwins UnifiedPrimeOrdinate

/-- The factor at the replaced site costs δ. All other factors cost at
most 1+δ, including when some of the indicators vanish. -/
theorem product_stability (D : Finset ℕ) (u v : ℕ → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (hv : ∀ d ∈ D, |v d| ≤ 1) (he : ∀ d ∈ D, |u d - v d| ≤ δ) :
    |(∏ d ∈ D, u d) - ∏ d ∈ D, v d| ≤
      (D.card : ℝ) * δ * (1+δ)^(D.card - 1) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have hsub : D ⊆ insert a D := subset_insert _ _
    have ih' := ih (fun d h => hv d (hsub h)) (fun d h => he d (hsub h))
    have hu : |∏ d ∈ D, u d| ≤ (1+δ)^D.card := by
      rw [Finset.abs_prod, ← Finset.prod_const]
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun d h => ?_
      have h1 := he d (hsub h)
      have h2 := hv d (hsub h)
      linarith [abs_sub_abs_le_abs_sub (u d) (v d)]
    have hpow : (1+δ)^(D.card - 1) ≤ (1+δ)^D.card :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hb := ih'.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    rw [show u a * (∏ d ∈ D, u d) - v a * (∏ d ∈ D, v d) =
      (u a - v a) * (∏ d ∈ D, u d) + v a * ((∏ d ∈ D, u d) - ∏ d ∈ D, v d) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul (he a (mem_insert_self _ _)) hu (abs_nonneg _) hd
    have h₂ := mul_le_mul (hv a (mem_insert_self _ _)) hb (abs_nonneg _) zero_le_one
    linarith only [h₁,h₂]

theorem signal_error_of_columns (D : Finset ℕ) {X : ℕ} (hx : 1 < X)
    (T y : ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ n ∈ Ioc X (2 * X), ∀ d ∈ D,
      |column T y (n + (d - 1)) - indicator (n + (d - 1))| ≤ δ) :
    |signal D X T y - rate D X| ≤
      (Real.log X)^D.card * ((D.card : ℝ) * δ * (1+δ)^(D.card - 1)) := by
  have he : ((actual D X).card : ℝ) =
      ∑ n ∈ Ioc X (2 * X), ∏ d ∈ D, indicator (n + (d - 1)) := by
    simp only [indicator_prod, sum_boole, actual]
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have hs : 0 ≤ scale D X := by unfold scale; positivity
  rw [signal, rate, he, ← mul_sub, abs_mul, abs_of_nonneg hs, ← sum_sub_distrib]
  let E := (D.card : ℝ) * δ * (1+δ)^(D.card - 1)
  have hb (n : ℕ) (hn : n ∈ Ioc X (2 * X)) :
      |(∏ d ∈ D, column T y (n + (d - 1))) - ∏ d ∈ D, indicator (n + (d - 1))| ≤ E := by
    refine product_stability D (fun d => column T y (n + (d - 1)))
      (fun d => indicator (n + (d - 1))) hd ?_ (h n hn)
    intro d _
    unfold indicator
    split <;> norm_num
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)) hs).trans ?_
  rw [sum_const, Nat.card_Ioc, show 2 * X-X = X by omega, nsmul_eq_mul, scale]
  change (Real.log X)^D.card / X * ((X:ℝ) * E) ≤ (Real.log X)^D.card * E
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : (X:ℝ) ≠ 0)]

private theorem landau_ordinate (rh : RiemannHypothesis) (T u : ℝ) :
    landauSum T u = ordinateSum T u := by
  rw [landauSum_eq_cosh, ordinateSum, ActualZeroOrdinate.sum, ActualZeroOrdinate.sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  simp only [RH_implies_on_line rh (mem_cutoff.mp hρ).1, sub_self, mul_zero,
    Real.cosh_zero, Complex.ofReal_one, mul_one]

def columnBudget (C U T L : ℝ) : ℝ :=
  (2*Real.pi*Real.sqrt U) *
    (C * (U ^ (5/2:ℝ) + U ^ (3/2:ℝ) * (Real.log (T+3))^2 +
      U * Real.log (T+3)) + 1) / (T * L)

private theorem budget_nonneg {C U T L : ℝ} (hc : 0 < C) (hu : 0 < U)
    (ht : 9 ≤ T) (hl : 0 < L) : 0 ≤ columnBudget C U T L := by
  have ht' : 0 < T := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ T+3 by linarith)
  unfold columnBudget
  positivity

/-- A single constant works for all tested sites, all deletion heights,
and every upper endpoint U. -/
theorem column_budget_RH (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T U L y : ℝ) (m : ℕ), 9 ≤ T → 1 < m →
      (m:ℝ) ≤ U → 0 < L → L ≤ Real.log m →
      |column T y m - indicator m| ≤ columnBudget C U T L := by
  classical
  obtain ⟨C,hC,h⟩ := exists_uniform_rational_landau_rpow_bound
  refine ⟨C,hC,?_⟩
  intro T U L y m ht hm hu hl hlog
  have ht' : 0 < T := by linarith
  have hm' : (0:ℝ) < m := by positivity
  have hU := hm'.trans_le hu
  have hlog' := hl.trans_le hlog
  by_cases hv : Valid m
  · rw [column, if_pos hv, ← jump_indicator hv, CalibratedMultiplicity.psi_jump]
    let K : ℝ := 2*Real.pi*Real.sqrt m
    let E := C * (U ^ (5/2:ℝ) + U ^ (3/2:ℝ) * (Real.log (T+3))^2 +
      U * Real.log (T+3))
    have hk : 0 < K := by unfold K; positivity
    have hh := h T U m 1 ht le_rfl hm hu
    rw [landau_ordinate rh, rationalLandauMain_eq_vonMangoldt_div_sqrt le_rfl hm] at hh
    simp only [Nat.cast_one, div_one, one_dvd, if_true, Nat.div_one] at hh
    have hr := (Complex.abs_re_le_norm _).trans hh
    rw [Complex.add_re, Complex.ofReal_re] at hr
    let z := (ordinateSum T (Real.log m)).re + T * (Λ m / K)
    change |z| ≤ E at hr
    have hz : |z - Real.cos (Real.log m * y)| ≤ E + 1 := by
      rw [sub_eq_add_neg]
      have ha := abs_add_le z (-Real.cos (Real.log m * y))
      rw [abs_neg] at ha
      exact ha.trans (add_le_add hr (Real.abs_cos_le_one _))
    have he : row T y m - Λ m / Real.log m =
        -K * (z - Real.cos (Real.log m * y)) / (T * Real.log m) := by
      rw [row, Complex.div_ofReal_re]
      change -K * ((ordinateSum T (Real.log m)).re / T - Real.cos (Real.log m*y)/T) /
        Real.log m - Λ m / Real.log m = _
      dsimp only [z]
      field_simp
      <;> ring
    rw [he, abs_div, abs_mul, abs_neg, abs_of_pos hk, abs_of_pos (mul_pos ht' hlog')]
    have hK : K ≤ 2*Real.pi*Real.sqrt U :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (by positivity)
    rw [columnBudget, div_le_div_iff₀ (mul_pos ht' hlog') (mul_pos ht' hl)]
    have hn := mul_le_mul hK hz (abs_nonneg _) (by positivity)
    exact mul_le_mul hn (mul_le_mul_of_nonneg_left hlog ht'.le) (mul_pos ht' hl).le
      (mul_nonneg (by positivity) ((abs_nonneg _).trans hz))
  · have hp : ¬ m.Prime := fun hp => hv ⟨hm, fun _ => hp⟩
    rw [column, if_neg hv, indicator, if_neg hp, sub_self, abs_zero]
    exact budget_nonneg hC hU ht hl

theorem signal_budget_RH (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset ℕ) (X : ℕ) (T y : ℝ), 1 < X → 9 ≤ T →
      (∀ d ∈ D, d - 1 ≤ X) →
      let δ := columnBudget C (3*X) T (Real.log X)
      |signal D X T y - rate D X| ≤
        (Real.log X)^D.card * ((D.card : ℝ)*δ*(1+δ)^(D.card - 1)) := by
  obtain ⟨C,hC,h⟩ := column_budget_RH rh
  refine ⟨C,hC,?_⟩
  intro D X T y hx ht hd
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  refine signal_error_of_columns D hx T y (budget_nonneg (U := 3*(X:ℝ)) hC (by positivity) ht hl) ?_
  intro n hn d hD
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  have hd' := hd d hD
  refine h T _ _ y _ ht (by omega) ?_ hl ?_
  · exact_mod_cast (by omega : n + (d - 1) ≤ 3*X)
  · exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega))

/-- The two powers of the endpoint in the catalog follow by absorbing
the left-line and single-deletion costs for U at least one. -/
theorem budget_polynomial {C U T L : ℝ} (hc : 0 < C) (hu : 1 ≤ U)
    (ht : 9 ≤ T) (hl : 0 < L) :
    columnBudget C U T L ≤
      2*Real.pi*(2*C+1)*(U^3 + U^2*(Real.log (T+3))^2)/(T*L) := by
  have hu' : 0 < U := zero_lt_one.trans_le hu
  have ht' : 0 < T := by linarith
  have hs : Real.sqrt U ≤ U := by
    rw [Real.sqrt_le_iff]
    exact ⟨hu'.le,by nlinarith⟩
  have h₃ : Real.sqrt U * U ^ (5/2:ℝ) = U^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu', show (1:ℝ)/2 + 5/2 = (3:ℕ) by norm_num,
      Real.rpow_natCast]
  have h₂ : Real.sqrt U * U ^ (3/2:ℝ) = U^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu', show (1:ℝ)/2 + 3/2 = (2:ℕ) by norm_num,
      Real.rpow_natCast]
  let t := Real.log (T+3)
  have hL : 0 ≤ t := Real.log_nonneg (by linarith)
  have hU : U^2 ≤ U^3 := pow_le_pow_right₀ hu (by decide)
  have hs' : Real.sqrt U ≤ U^3 := hs.trans (by nlinarith)
  have hlow : Real.sqrt U * U * t ≤ U^3 + U^2*t^2 := by
    have hf : Real.sqrt U * U ≤ U^2 := by simpa [pow_two] using mul_le_mul_of_nonneg_right hs hu'.le
    have hg : t ≤ 1+t^2 := by nlinarith [sq_nonneg (t-1)]
    nlinarith only [mul_le_mul hf hg hL (sq_nonneg _),hU]
  unfold columnBudget
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc (2*Real.pi) (Real.sqrt U), mul_assoc (2*Real.pi) (2*C+1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change Real.sqrt U * (C * (U ^ (5/2:ℝ) + U ^ (3/2:ℝ) * t^2 + U*t) + 1) ≤
    (2*C+1)*(U^3+U^2*t^2)
  linarith only [congrArg (fun x => C*x) h₃, congrArg (fun x => C*x*t^2) h₂,
    mul_le_mul_of_nonneg_left hlow hc.le, hs', mul_nonneg (sq_nonneg U) (sq_nonneg t)]

end RiemannResearch.Analysis.TiltedPrimeOrdinate
