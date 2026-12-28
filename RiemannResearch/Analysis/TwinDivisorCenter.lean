import RiemannResearch.Analysis.SignedFourLimits
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwinDivisorLimits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The second-order term of the shifted total

Source: The signed correction and the four limits, p. 2.
For the dyadic block in the shifted-divisor decomposition, apply discrete
partial summation to ψ(n) log(n+3). The discrete correction has mean one.
The endpoint error follows from the GRH progression bound at modulus one.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open TwinPowerTransfer
open RiemannResearch.NumberTheory.GRHProgressions

private def cumPsi (n : ℕ) : ℝ := ∑ j ∈ range (n+1), Λ j
private def nextLog (n : ℕ) : ℝ := Real.log (n+2 : ℕ)
private def endpoint (n : ℕ) : ℝ := cumPsi n * nextLog (n+1)
private def discreteVariation (n : ℕ) : ℝ := cumPsi n * (nextLog (n+1) - nextLog n)

private theorem discrete_abel {a b : ℕ} (hab : a ≤ b) :
    (∑ n ∈ Ioc a b, Λ n * nextLog n) + (∑ n ∈ Ioc a b, discreteVariation n) =
      endpoint b - endpoint a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb, sum_Ioc_succ_top hb]
    have hc : cumPsi (b+1) = cumPsi b + Λ (b+1) := by
      rw [cumPsi, sum_range_succ, cumPsi]
    have step : endpoint (b+1) - endpoint b =
        Λ (b+1) * nextLog (b+1) + discreteVariation (b+1) := by
      unfold endpoint discreteVariation
      rw [hc]
      ring
    linarith only [ih, step]

private theorem cum_estimate (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |cumPsi n - n| ≤ C * Real.sqrt n * Real.log n ^ 2 := by
  obtain ⟨C,hC,h⟩ := progression_error grh
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have he : |cumPsi n - n| ≤ C * Real.sqrt n * Real.log (2 * (n:ℝ)) ^ 2 := by
    have hmod (j : ℕ) : j % 1 = 0 := by omega
    simpa [cumPsi, hmod] using h 1 0 n zero_lt_one (by simp) hn
  have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hlo : 0 ≤ Real.log (2 * (n:ℝ)) := Real.log_nonneg (by linarith)
  have hhi : Real.log (2 * (n:ℝ)) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hr]
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hhi 2)
    (show 0 ≤ C * Real.sqrt n by positivity)]

private theorem cum_limit (grh : Goldbach.GRH) :
    Tendsto (fun n : ℕ => cumPsi n / n) atTop (𝓝 1) := by
  obtain ⟨C,_,h⟩ := cum_estimate grh
  have h0 := (envelope_zero 2).const_mul C
  rw [mul_zero] at h0
  suffices ht : Tendsto (fun n : ℕ => cumPsi n / n - 1) atTop (𝓝 0) by
    simpa using ht.add_const 1
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with n he hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, show cumPsi n / n - 1 = (cumPsi n - n) / n by field_simp,
    abs_div, abs_of_pos hp, envelope, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right he hp.le

private theorem shift_ratio (c : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ) + c) / n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => c / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := ht.const_add 1
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [add_div, div_self hp.ne']

private theorem endpoint_limit (grh : Goldbach.GRH) :
    Tendsto (fun n : ℕ => (endpoint n - n * Real.log n) / n) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := cum_estimate grh
  have h0 := (envelope_zero 3).const_mul (2*C)
  rw [mul_zero] at h0
  have hb : Tendsto (fun n : ℕ =>
      |cumPsi n - n| * Real.log ((n:ℝ) + 3) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [h, eventually_ge_atTop (3:ℕ)] with n he hn
    have hr : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by linarith
    have hlo : 0 ≤ Real.log ((n:ℝ) + 3) := Real.log_nonneg (by linarith)
    have hhi : Real.log ((n:ℝ) + 3) ≤ 2 * Real.log n := by
      have hh := Real.log_le_log (by positivity : (0:ℝ) < n + 3)
        (show (n:ℝ) + 3 ≤ (n:ℝ)^2 by nlinarith)
      rw [Real.log_pow] at hh
      norm_num at hh
      exact hh
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ |cumPsi n - n| * Real.log ((n:ℝ) + 3) / n), envelope, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul he hhi hlo (by positivity)).trans (le_of_eq (by ring))) hp.le
  have hz : Tendsto (fun n : ℕ =>
      (cumPsi n - n) * Real.log ((n:ℝ) + 3) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards with n
    have hl : 0 ≤ Real.log ((n:ℝ) + 3) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hl,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht := hz.add ((shift_ratio 3).log one_ne_zero)
  rw [Real.log_one, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.log_div (by positivity) hp.ne', endpoint, nextLog]
  push_cast
  rw [show (n:ℝ)+1+2 = n+3 by ring]
  field_simp
  ring

private theorem cum_shift_limit (grh : Goldbach.GRH) (c : ℝ) :
    Tendsto (fun n : ℕ => cumPsi n / ((n:ℝ)+c)) atTop (𝓝 1) := by
  have ht := (cum_limit grh).div (shift_ratio c) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact div_div_div_cancel_right₀ hp.ne' _ _

private theorem variation_limit (grh : Goldbach.GRH) :
    Tendsto discreteVariation atTop (𝓝 1) := by
  have bounds (n : ℕ) : cumPsi n / ((n:ℝ)+3) ≤ discreteVariation n ∧
      discreteVariation n ≤ cumPsi n / ((n:ℝ)+2) := by
    have hc : 0 ≤ cumPsi n := sum_nonneg fun _ _ => vonMangoldt_nonneg
    have h2 : 0 < (n:ℝ)+2 := by positivity
    have h3 : 0 < (n:ℝ)+3 := by positivity
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos h3 h2)
    have hu := Real.log_le_sub_one_of_pos (div_pos h3 h2)
    rw [inv_div, show 1 - ((n:ℝ)+2) / (n+3) = 1 / (n+3) by field_simp; ring] at hl
    rw [show ((n:ℝ)+3) / (n+2) - 1 = 1 / (n+2) by field_simp; ring] at hu
    unfold discreteVariation nextLog
    push_cast
    rw [show (n:ℝ)+1+2 = n+3 by ring, ← Real.log_div h3.ne' h2.ne']
    constructor
    · simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hl hc
    · simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hu hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (cum_shift_limit grh 3)
    (cum_shift_limit grh 2) (fun n => (bounds n).1) (fun n => (bounds n).2)

private theorem variation_average (grh : Goldbach.GRH) :
    Tendsto (fun X : ℕ => (∑ n ∈ block X, discreteVariation n) / X) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp (variation_limit grh)) (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0:ℕ)] with X hx hp
  have hr : (0:ℝ) < X := by exact_mod_cast hp
  have hs : |∑ n ∈ block X, (discreteVariation n - 1)| ≤ (X:ℝ) * (ε/2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh : (∑ n ∈ block X, |discreteVariation n - 1|) ≤ ∑ _n ∈ block X, ε/2 := by
      refine sum_le_sum fun n hn => ?_
      simpa only [Real.dist_eq] using (hN n (hx.trans (mem_Ioc.mp hn).1.le)).le
    simpa only [block, sum_const, nsmul_eq_mul, Nat.card_Ioc,
      show 2 * X - X = X by omega] using hh
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, block, Nat.card_Ioc,
      show 2 * X - X = X by omega] at hs
  rw [Real.dist_eq, show (∑ n ∈ block X, discreteVariation n) / X - 1 =
      ((∑ n ∈ block X, discreteVariation n) - X) / X by field_simp, abs_div, abs_of_pos hr,
      div_lt_iff₀ hr]
  exact lt_of_le_of_lt hs (by nlinarith)

theorem total_second_order (grh : Goldbach.GRH) :
    Tendsto (fun X : ℕ => (total X - X * Real.log X) / X) atTop
      (𝓝 (2 * Real.log 2 - 1)) := by
  have hd : Tendsto (fun X : ℕ => 2 * X) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with X hx
    omega
  have he := endpoint_limit grh
  have ht := ((((he.comp hd).const_mul 2).sub he).add_const (2 * Real.log 2)).sub
    (variation_average grh)
  rw [mul_zero, sub_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
  have hp : (0:ℝ) < X := by exact_mod_cast hx
  have h : total X + (∑ n ∈ block X, discreteVariation n) = endpoint (2 * X) - endpoint X :=
    discrete_abel (show X ≤ 2 * X by omega)
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne', eq_sub_of_add_eq h]
  field_simp
  ring

theorem restore_second_order (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun X : ℕ => restore C X / X) atTop (𝓝 (2 * Real.log 2 - 1)) := by
  have hp : Tendsto (fun X : ℕ => PrimorialProjection.progressionBudget C X 1 *
      Real.log X / X) atTop (𝓝 0) := by
    have ht := (envelope_zero 3).const_mul (36*C+2)
    rw [mul_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (6:ℕ), log_top.eventually (eventually_ge_atTop 1)]
      with X hx hl
    have hx' : (6:ℝ) ≤ X := by exact_mod_cast hx
    have hv : 0 ≤ Real.log (3*(X:ℝ)) := Real.log_nonneg (by linarith)
    have hlog : 0 ≤ Real.log X := by linarith
    have hn : 0 ≤ PrimorialProjection.progressionBudget C X 1 := by
      unfold PrimorialProjection.progressionBudget
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg (mul_nonneg hn hlog) (Nat.cast_nonneg X)), envelope, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
    exact (mul_le_mul_of_nonneg_right
      (progress_cap hc hx hl (show 0 < (1:ℕ) by decide) (by omega)) hlog).trans
        (le_of_eq (by ring))
  have ht := ((total_second_order grh).add hp).add (cost_linear_zero hc)
  rw [add_zero, add_zero] at ht
  refine ht.congr fun X => ?_
  unfold restore
  simp only [sub_div, add_div]
  ring

run_cmd do
  for decl in [``total_second_order, ``restore_second_order] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
