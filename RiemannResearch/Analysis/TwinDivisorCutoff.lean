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
# The shifted-divisor cutoff and the GRH progression budget
Source: the TP-06 signed progression calculation in TwinDivisorProgressions.md.
-/
noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open PrimorialProjection TwinPowerTransfer CalibratedTwins LogarithmicPrimePairs
open RiemannResearch.NumberTheory.GRHProgressions

def scale (X : ℕ) : ℝ := Real.sqrt X / (Real.log X) ^ 6
def cutoff (X : ℕ) : ℕ := ⌊scale X⌋₊
def size (X : ℕ) : ℝ := X * Real.log X

theorem log_top : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem scale_top : Tendsto scale atTop atTop := by
  have hz : Tendsto (fun X : ℕ => Real.log X ^ 6 / Real.sqrt X) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x ^ 6 / Real.sqrt x) atTop (𝓝 0) := by
      simpa [Real.sqrt_eq_rpow] using
        Real.tendsto_pow_log_div_pow_atTop ((1:ℝ)/2) 6 (by norm_num)
    exact h.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b => ?_
  have hv : 0 < (max b 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  filter_upwards [hz.eventually (gt_mem_nhds hv),eventually_gt_atTop (1:ℕ)] with X hx hX
  have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  have hb : 0 < max b 1 := zero_lt_one.trans_le (le_max_right _ _)
  have he : Real.log X ^ 6 / Real.sqrt X < (max b 1)⁻¹ := hx
  rw [← one_div,div_lt_div_iff₀ (by positivity) hb,one_mul] at he
  exact (le_max_left b 1).trans ((le_div_iff₀ (by positivity : 0 < Real.log X ^ 6)).mpr
    (by linarith only [he]))

theorem cutoff_top : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp scale_top

theorem cutoff_le :
    ∀ᶠ X : ℕ in atTop, cutoff X ≤ X ∧ (cutoff X : ℝ) ≤ scale X := by
  filter_upwards [eventually_ge_atTop (1:ℕ),log_top.eventually (eventually_ge_atTop 1)]
    with X hx hl
  have hu : (cutoff X : ℝ) ≤ scale X := Nat.floor_le (by unfold scale; positivity)
  refine ⟨?_,hu⟩
  have hs : Real.sqrt X ≤ (X:ℝ) := by
    have hr : (1:ℝ) ≤ X := by exact_mod_cast hx
    nlinarith only [hr, Real.sq_sqrt (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  have h : (cutoff X : ℝ) ≤ X :=
    hu.trans ((div_le_self (Real.sqrt_nonneg X) (one_le_pow₀ hl)).trans hs)
  exact_mod_cast h

theorem cutoff_log :
    Tendsto (fun X : ℕ => Real.log (cutoff X) / Real.log X) atTop (𝓝 (1/2:ℝ)) := by
  have hfloor : Tendsto (fun X : ℕ => (cutoff X : ℝ) / scale X) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp scale_top
  have hl : Tendsto (fun X : ℕ => Real.log (Real.log X) / Real.log X) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_pow_atTop (1:ℝ) 1 zero_lt_one
    exact h.comp log_top
  have ht := ((hfloor.log one_ne_zero).div_atTop log_top).add
    ((tendsto_const_nhds (x := (1/2:ℝ))).sub (hl.const_mul 6))
  rw [mul_zero,sub_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),cutoff_top.eventually
    (eventually_gt_atTop 0)] with X hx hd
  have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hs : 0 < scale X := by unfold scale; positivity
  rw [Real.log_div (by positivity) hs.ne',scale,
    Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_pow]
  push_cast
  field_simp
  ring

theorem progress_cap {X d : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hx : 6 ≤ X) (hl : 1 ≤ Real.log X) (hd : 0 < d) (hu : d ≤ X) :
    progressionBudget C X d ≤ (36*C+2) * Real.sqrt X * Real.log X ^ 2 := by
  have hX : (6:ℝ) ≤ X := by exact_mod_cast hx
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hq : (d:ℝ) ≤ X := by exact_mod_cast hu
  have ho : 0 ≤ Real.log (6 * (d:ℝ) * X) :=
    Real.log_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg X : (0:ℝ) ≤ X)])
  have ha : Real.log (6 * (d:ℝ) * X) ≤ 3 * Real.log X := by
    rw [show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [show (X:ℝ)^3 = X * (X:ℝ) * X by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hX hq (by positivity) (by positivity)) (by positivity)
  have hb : Real.log (3 * (X:ℝ)) ≤ 2 * Real.log X := by
    rw [show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith : (3:ℝ) ≤ X) (by positivity)
  have hs : 1 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  unfold progressionBudget
  have hsq := pow_le_pow_left₀ ho ha 2
  nlinarith only [mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 4 * C * Real.sqrt X by positivity), hb,hl,
    mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log X))]

theorem cost_linear_zero {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun X : ℕ => cost C X (cutoff X) / X) atTop (𝓝 0) := by
  have hv : Tendsto (fun X : ℕ => (36*C+2) / Real.log X ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [log_top.eventually (eventually_ge_atTop 1), log_top.eventually
        (eventually_ge_atTop b)] with X hx hb
      exact hb.trans (le_self_pow₀ hx (by decide : (3 : ℕ) ≠ 0)))
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [eventually_ge_atTop (6:ℕ), log_top.eventually (eventually_ge_atTop 1),
    cutoff_le] with X hx hl hd
  have hX : (6:ℝ) ≤ X := by exact_mod_cast hx
  have hp : 0 < Real.log X := by linarith
  have hn : 0 ≤ cost C X (cutoff X) := by
    apply sum_nonneg
    intro d _
    apply mul_nonneg vonMangoldt_nonneg
    have ht : 0 ≤ Real.log (3*(X:ℝ)) := Real.log_nonneg (by linarith)
    unfold progressionBudget
    positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn (Nat.cast_nonneg X))]
  have hb : cost C X (cutoff X) ≤
      scale X * (Real.log X * ((36*C+2) * Real.sqrt X * Real.log X ^ 2)) := by
    have he : cost C X (cutoff X) ≤
        ∑ _d ∈ Icc 1 (cutoff X), Real.log X * ((36*C+2) * Real.sqrt X * Real.log X ^ 2) := by
      refine sum_le_sum fun d h => ?_
      obtain ⟨hl',hd'⟩ := mem_Icc.mp h
      have hu := hd'.trans hd.1
      have hv : 0 ≤ Real.log (3*(X:ℝ)) := Real.log_nonneg (by linarith)
      exact mul_le_mul (vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0 < d from hl')) (by exact_mod_cast hu)))
        (progress_cap hc hx hl hl' hu) (by unfold progressionBudget; positivity) hp.le
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at he
    exact he.trans (mul_le_mul_of_nonneg_right hd.2 (by positivity))
  refine (div_le_div_of_nonneg_right hb (Nat.cast_nonneg X)).trans (le_of_eq ?_)
  rw [scale]
  have hr := Real.sq_sqrt (Nat.cast_nonneg X : (0:ℝ) ≤ X)
  have hx' : (0:ℝ) < X := by linarith
  field_simp
  exact hr

theorem cost_zero {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun X : ℕ => cost C X (cutoff X) / size X) atTop (𝓝 0) := by
  have ht := (cost_linear_zero hc).div_atTop log_top
  exact ht.congr fun X => by simp only [size, div_eq_mul_inv, mul_inv_rev]; ring

theorem row_limit (grh : Goldbach.GRH) :
    Tendsto (fun X : ℕ => row X 1 / X) atTop (𝓝 1) := by
  obtain ⟨C,hC,h⟩ := row_of_GRH grh
  have ht := (envelope_zero 2).const_mul (36*C+2)
  rw [mul_zero] at ht
  suffices hh : Tendsto (fun X : ℕ => row X 1 / X - 1) atTop (𝓝 0) by
    simpa using hh.add_const 1
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop (6:ℕ), log_top.eventually (eventually_ge_atTop 1)]
    with X hx hl
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have he := (h X 1 (by omega) zero_lt_one).trans
    (progress_cap hC.le hx hl zero_lt_one (by omega))
  rw [model_one] at he
  rw [Real.norm_eq_abs, show row X 1 / X - 1 = (row X 1 - X)/X by field_simp,
    abs_div,abs_of_pos hx',envelope,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right he hx'.le

theorem total_limit (grh : Goldbach.GRH) :
    Tendsto (fun X : ℕ => total X / size X) atTop (𝓝 1) := by
  have hl := row_limit grh
  have hu := hl.mul ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := Real.log 4)).div_atTop log_top))
  rw [add_zero,mul_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
    have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    rw [size]
    have he : row X 1 * Real.log X ≤ total X := by
      rw [mass_one,sum_mul,total]
      refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      have hh := (mem_Ioc.mp hn).1
      exact Real.log_le_log (by positivity) (by exact_mod_cast (show X ≤ n + 2 by omega))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
    have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    have hx' : (0:ℝ) < X := by positivity
    have he : total X ≤ row X 1 * (Real.log X + Real.log 4) := by
      rw [mass_one,sum_mul,total]
      refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      have hh := (mem_Ioc.mp hn).2
      rw [← Real.log_mul hx'.ne' (by norm_num : (4:ℝ) ≠ 0)]
      exact Real.log_le_log (by positivity) (by exact_mod_cast (show n + 2 ≤ X * 4 by omega))
    rw [size]
    refine (div_le_div_of_nonneg_right he (by positivity)).trans (le_of_eq ?_)
    field_simp

end RiemannResearch.Analysis.TwinDivisorProgressions
