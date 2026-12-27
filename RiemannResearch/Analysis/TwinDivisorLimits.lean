import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorMertens
import RiemannResearch.Analysis.TwinDivisorSieve
import RiemannResearch.Analysis.TwinDivisorProgressions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialParseval
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The first-order GRH lower bound persists after deleting all prime companions
Source: the TP-06 signed progression calculation in TwinDivisorProgressions.md.
-/
noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open PrimorialProjection TwinPowerTransfer CalibratedTwins LogarithmicPrimePairs
open RiemannResearch.NumberTheory.GRHProgressions

theorem term_eq (X D : ℕ) : mainTerm X D = X * mainTerm 1 D := by
  rw [mainTerm,mainTerm,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hn : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hd).1
  rw [model,model,dif_neg hn,dif_neg hn]
  push_cast
  ring

theorem term_limit :
    Tendsto (fun X => mainTerm X (cutoff X) / size X) atTop (𝓝 (1/2:ℝ)) := by
  obtain ⟨B,_,hb⟩ := model_mertens
  have he : Tendsto (fun X => (mainTerm 1 (cutoff X) - Real.log (cutoff X)) / Real.log X)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := B) |>.div_atTop log_top)
    filter_upwards [eventually_gt_atTop (1:ℕ),cutoff_top.eventually
      (eventually_gt_atTop 0)] with X hx hd
    have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hb _ hd) hl.le
  have h := he.add cutoff_log
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  rw [term_eq X,size]
  field_simp
  ring

theorem progression_zero {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun X : ℕ => progressionBudget C X 1 / X) atTop (𝓝 0) := by
  have ht := (envelope_zero 2).const_mul (36*C+2)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop (6:ℕ), log_top.eventually (eventually_ge_atTop 1)]
    with X hx hl
  have hx' : (6:ℝ) ≤ X := by exact_mod_cast hx
  have hv : 0 ≤ Real.log (3*(X:ℝ)) := Real.log_nonneg (by linarith)
  have hn : 0 ≤ progressionBudget C X 1 := by unfold progressionBudget; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn (Nat.cast_nonneg X)),
    envelope,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (progress_cap hc hx hl zero_lt_one (by omega))
    (Nat.cast_nonneg X)

theorem lower_limit {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun X => lower C X (cutoff X) / size X) atTop (𝓝 (1/2:ℝ)) := by
  have ht := (((tendsto_const_nhds (x := (1:ℝ))).sub (progression_zero hc)).sub
    term_limit).sub (cost_zero hc)
  rw [show (1:ℝ)-0-1/2-0 = 1/2 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  rw [lower, size, sub_div, sub_div]
  field_simp

theorem large_limit (grh : Goldbach.GRH) :
    Tendsto (fun X => large X (cutoff X) / size X) atTop (𝓝 (1/2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := lower_of_GRH grh
  have he : Tendsto (fun X => signedError X (cutoff X) / size X) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (cost_zero hC.le)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
    have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    have hs : 0 < size X := by unfold size; positivity
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right (h X _ hx).1 hs.le
  have ht := ((total_limit grh).sub term_limit).sub he
  rw [show (1:ℝ)-1/2-0 = 1/2 by norm_num] at ht
  refine ht.congr fun X => ?_
  rw [large_signed,sub_div,sub_div]

theorem row_nonneg (X d : ℕ) : 0 ≤ row X d := by
  unfold row
  refine sum_nonneg fun n _ => ?_
  split
  · exact vonMangoldt_nonneg
  · exact le_rfl

theorem raw_small :
    Tendsto (fun X => raw X / size X) atTop (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := raw_linear
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := B)).div_atTop log_top)
  filter_upwards [eventually_gt_atTop (1:ℕ),hb] with X hx h
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hn : 0 ≤ raw X :=
    sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  rw [size,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ raw X / (X*Real.log X))]
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (X:ℝ) * Real.log X)).trans
    (le_of_eq (by field_simp))

theorem composite_limit (grh : Goldbach.GRH) :
    Tendsto (fun X => compositeLarge X (cutoff X) / size X) atTop (𝓝 (1/2:ℝ)) := by
  have hl := (large_limit grh).sub raw_small
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (large_limit grh)
  · filter_upwards [cutoff_le,eventually_gt_atTop (1:ℕ)] with X hd hx
    have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    have he : large X (cutoff X) - compositeLarge X (cutoff X) ≤ raw X := by
      rw [deleted_exact (hd.1.trans (Nat.le_succ _)),raw]
      apply sum_le_sum
      intro n _
      split
      · exact le_rfl
      · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [he]) (by unfold size; positivity)
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
    have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    exact div_le_div_of_nonneg_right (large_dominates_composite _ _) (by unfold size; positivity)

/-- Even the proper divisors alone have the full leading term. -/
theorem proper_limit (grh : Goldbach.GRH) :
    Tendsto (fun X => charge X (Ioc (cutoff X) (X + 1)) / size X)
      atTop (𝓝 (1/2:ℝ)) := by
  have ht := (large_limit grh).sub raw_small
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [cutoff_le] with X hd
  rw [← sub_div,large_exact (hd.1.trans (Nat.le_succ _)),leakage]
  ring

/-- Retain the measured total and subtract the proper divisors without
estimating them. The price for modeling the short sum is sublinear. -/
def measured (X : ℕ) : ℝ :=
  total X - mainTerm X (cutoff X) - charge X (Ioc (cutoff X) (X + 1))

theorem measured_exact {X : ℕ} (hd : cutoff X ≤ X + 1) :
    measured X - primeOnlyBlock X (2 * X) 2 = signedError X (cutoff X) + leakage X := by
  unfold measured
  have hh := large_exact hd
  rw [large_signed] at hh
  linarith only [hh]

theorem measured_limit (grh : Goldbach.GRH) :
    Tendsto (fun X : ℕ => (measured X - primeOnlyBlock X (2 * X) 2) / X)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := lower_of_GRH grh
  have he : Tendsto (fun X : ℕ => signedError X (cutoff X) / X) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (cost_linear_zero hC.le)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
    exact div_le_div_of_nonneg_right (h X _ hx).1 (Nat.cast_nonneg X)
  have ht := he.add leakage_zero
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [cutoff_le] with X hd
  rw [measured_exact (hd.1.trans (Nat.le_succ _)),add_div]

end RiemannResearch.Analysis.TwinDivisorProgressions
