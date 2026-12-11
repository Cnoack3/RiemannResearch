import RiemannResearch.RH.SparseParetoZeroRates
import RiemannResearch.RH.SparseParetoCoreEvaluation
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reflection and omitted mass on the one-sided Mellin window

Reflection conjugates each selected feature. Its two half-windows have
equal mass. The expanding symmetric box budget therefore pays for both.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates

open MellinFrequency

private theorem critical_reflect (t : ℝ) : criticalPoint (-t) = conj (criticalPoint t) := by
  have h2 : conj (2:ℂ) = 2 := by
    rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [criticalPoint,Complex.conj_I,h2]

private theorem residue_reflect (i : ℕ) (t : ℝ) : residueSymbol i (-t) = conj (residueSymbol i t) := by
  let n := i+2
  have hn : ((n:ℂ).arg) ≠ Real.pi := by
    have harg : (n:ℂ).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨by simp,by simp⟩
    rw [harg]
    exact Real.pi_ne_zero.symm
  have he := Complex.cpow_conj (n:ℂ) (-criticalPoint t) hn
  change 1/(n:ℂ) - (n:ℂ)^(-criticalPoint (-t)) = conj (1/(n:ℂ) - (n:ℂ)^(-criticalPoint t))
  rw [critical_reflect,map_sub,map_div₀,map_one,map_natCast]
  congr 1
  simpa only [map_neg,map_natCast] using he

theorem feature_reflect (k : ℕ) (t : ℝ) : feature k (-t) = conj (feature k t) := by
  have he : zetaEnvelope (-t) = conj (zetaEnvelope t) := by
    rw [zetaEnvelope,zetaEnvelope,critical_reflect,riemannZeta_conj (criticalPoint_ne_one t),map_div₀]
  have hc : arithmeticCore k (-t) = conj (arithmeticCore k t) := by
    simp only [arithmeticCore,map_sum,map_mul,Complex.conj_ofReal,residue_reflect]
  rw [feature_factorization,feature_factorization,map_mul,he,hc]

theorem symmetric_window_mass (k : ℕ) :
    mass (Ioc (-1 : ℝ) 1) k = 2*mass unitBand k := by
  let g := fun t : ℝ => ‖feature k t‖^2
  have even (t : ℝ) : g (-t) = g t := by simp only [g,feature_reflect,Complex.norm_conj]
  have hc : Continuous g := (modeFeature_continuous (index k)).norm.pow 2
  have hr : (∫ t in (0:ℝ)..1, g t) = ∫ t in (-1:ℝ)..0, g t := by
    simpa only [even,neg_zero] using (intervalIntegral.integral_comp_neg (a:=0) (b:=1) g)
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (-1:ℝ) 0) (hc.intervalIntegrable (μ:=volume) (0:ℝ) 1)
  rw [← hr,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
  have hu := ArithmeticCore.volume_feature_mass unitBand k
  have hv := ArithmeticCore.volume_feature_mass (Ioc (-1:ℝ) 1) k
  change (∫ t in unitBand, g t) = (2*Real.pi)*mass unitBand k at hu
  change (∫ t in Ioc (-1:ℝ) 1, g t) = (2*Real.pi)*mass (Ioc (-1:ℝ) 1) k at hv
  change (∫ t in unitBand, g t)+(∫ t in unitBand, g t) = ∫ t in Ioc (-1:ℝ) 1, g t at h
  rw [hu,hv] at h
  apply (mul_left_cancel₀ (by positivity : (2*Real.pi : ℝ) ≠ 0))
  linarith

theorem one_sided_mode_budget {k : ℕ} (hk : 1 ≤ k) : mass unitBand k ≤ (1/2:ℝ)*(1/2:ℝ)^k := by
  have hr : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hs : Ioc (-1:ℝ) 1 ⊆ box k := by
    intro x hx
    exact ⟨(neg_le_neg hr).trans hx.1.le,hx.2.trans hr⟩
  have h := (mass_mono hs k).trans (mass_box k)
  rw [symmetric_window_mass] at h
  linarith

/-- The factor of two in the symmetric-box bound disappears on (0,1]. -/
theorem one_sided_tail {r : ℕ} (hr : 1 ≤ r) : tailMass r ≤ (1/2 : ℝ)^r := by
  let a := (1/2:ℝ)
  have hgeo : HasSum (fun k : ℕ => a ^ (k+r)) (2*a^r) := by
    simpa only [a,pow_add] using hasSum_geometric_two.mul_right ((1/2:ℝ)^r)
  have hsum := hgeo.mul_left a
  have hm := (summable_nat_add_iff r).2 (mass_summable unitWindow_subset_box)
  have hle := hm.tsum_le_tsum (g := fun k : ℕ => a*a^(k+r))
    (fun k => one_sided_mode_budget (show 1 ≤ k+r by omega)) hsum.summable
  change (∑' k, mass unitBand (k+r)) ≤ a^r
  exact hle.trans_eq (hsum.tsum_eq.trans (by dsimp only [a]; ring))

theorem unit_trace_le_one : (∑' k, mass unitBand k) ≤ 1 := by
  have hx (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h : (∫ t, star (feature 0 t) * feature 0 t ∂frequencyMeasure) = (1:ℂ) := by
    simpa using feature_gram 0 0
  simp only [hx,integral_complex_ofReal] at h
  have htot : mass univ 0 = 1 := by
    change (∫ t in univ, ‖feature 0 t‖^2 ∂frequencyMeasure) = 1
    rw [setIntegral_univ]
    exact_mod_cast h
  have he := mass_mono (subset_univ (Ioc (-1:ℝ) 1)) 0
  rw [symmetric_window_mass,htot] at he
  have ht := one_sided_tail (r:=1) le_rfl
  rw [pow_one] at ht
  have hs := (mass_summable unitWindow_subset_box).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hs
  change (∑' k, mass unitBand (k+1)) ≤ 1/2 at ht
  rw [← hs]
  linarith

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates
