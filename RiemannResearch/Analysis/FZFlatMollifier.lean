import RiemannResearch.Analysis.ActualInghamMixedMomentBound
import RiemannResearch.Analysis.ActualInghamCriticalMoment
import RiemannResearch.Analysis.ActualMobiusZeroDetector
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

/-!
# Flat logarithmic taper for the actual zeta product

For X < Y the weights of the sharp Möbius sums telescope. The coefficient
through X is exactly μ(n), then it is μ(n) log(Y/n)/log(Y/X) through Y.
For Y = X² this gives the two-taper combination of RH/FZEndpointEstimates.md
§2. We work at arbitrary integer endpoints and use a four-thirds moment.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open InghamMollifier

def taperWeight (X Y k : ℕ) :=
  (Real.log ((k:ℝ)+1) - Real.log k) / (Real.log Y - Real.log X)

def flatMollifier (X Y : ℕ) (s : ℂ) :=
  ∑ k ∈ Finset.Ico X Y, (taperWeight X Y k : ℂ) * mollifier k s

def linePoint (t : ℝ) := (1/2:ℂ) + Complex.I * t

def productError (X Y : ℕ) (t : ℝ) :=
  riemannZeta (linePoint t) * flatMollifier X Y (linePoint t) - 1

def productPower (X Y : ℕ) (t : ℝ) := ‖productError X Y t‖ ^ (4/3:ℝ)

theorem taper_nonneg {X Y k : ℕ} (hx : 1 ≤ X) (hy : X < Y) (hk : k ∈ Finset.Ico X Y) :
    0 ≤ taperWeight X Y k := by
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hk' : 0 < (k:ℝ) := hx'.trans_le (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hk' (by linarith)))
    (sub_nonneg.mpr (Real.log_le_log hx' (by exact_mod_cast hy.le)))

theorem taper_tail (X Y n : ℕ) (hn : n ≤ Y) :
    ∑ k ∈ Finset.Ico n Y, taperWeight X Y k =
      (Real.log Y - Real.log n) / (Real.log Y - Real.log X) := by
  unfold taperWeight
  rw [← Finset.sum_div]
  congr 1
  simpa using Finset.sum_Ico_sub (fun k : ℕ => Real.log k) hn

theorem taper_sum {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y) :
    ∑ k ∈ Finset.Ico X Y, taperWeight X Y k = 1 := by
  have hp := Real.log_lt_log (by exact_mod_cast hx : 0 < (X:ℝ))
    (show (X:ℝ) < (Y:ℝ) by exact_mod_cast hy)
  rw [taper_tail X Y X hy.le,div_self (sub_pos.mpr hp).ne']

theorem flat_analytic (X Y : ℕ) (s : ℂ) :
    AnalyticAt ℂ (flatMollifier X Y) s := by
  unfold flatMollifier mollifier
  fun_prop

theorem productPower_cont (X Y : ℕ) : Continuous (productPower X Y) := by
  have h : Continuous (fun t => flatMollifier X Y (linePoint t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (flat_analytic X Y _).continuousAt.comp (by unfold linePoint; fun_prop)
  exact ((continuous_critical_zeta.mul h).sub continuous_const).norm.rpow_const
    fun _ => Or.inr (by norm_num)

theorem product_error_average {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y) (t : ℝ) :
    productError X Y t = ∑ k ∈ Finset.Ico X Y, (taperWeight X Y k : ℂ) *
      (riemannZeta (linePoint t) * mollifier k (linePoint t) - 1) := by
  simp only [productError,flatMollifier,Finset.mul_sum,mul_sub,mul_one,Finset.sum_sub_distrib]
  rw [← Complex.ofReal_sum,taper_sum hx hy,Complex.ofReal_one]
  exact congrArg (fun z : ℂ => z-1) (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)

theorem power_average {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y) (t : ℝ) :
    productPower X Y t ≤ ∑ k ∈ Finset.Ico X Y, taperWeight X Y k *
      ‖riemannZeta (linePoint t) * mollifier k (linePoint t) - 1‖ ^ (4/3:ℝ) := by
  let f (k : ℕ) := ‖riemannZeta (linePoint t) * mollifier k (linePoint t) - 1‖
  have hnorm : ‖productError X Y t‖ ≤ ∑ k ∈ Finset.Ico X Y, taperWeight X Y k * f k := by
    rw [product_error_average hx hy]
    refine (_root_.norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (taper_nonneg hx hy hk)]
  have h := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 4/3)).map_sum_le
    (fun k hk => taper_nonneg hx hy hk) (taper_sum hx hy)
    (show ∀ k ∈ Finset.Ico X Y, f k ∈ Ici (0:ℝ) from fun _ _ => norm_nonneg _)
  simp only [smul_eq_mul] at h
  exact (Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num : (0:ℝ) ≤ 4/3)).trans h


theorem flat_four_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ X Y : ℕ, 1 ≤ X → X < Y → (Y : ℝ) ≤ T →
      (∫ t in (0:ℝ)..T, productPower X Y t) ≤ C*T*(Real.log T)^2 := by
  obtain ⟨C,hC,h⟩ := exists_actual_critical_error_moment_log_bound
  refine ⟨C,hC,?_⟩
  intro T ht X Y hx hy hY
  let P (k : ℕ) (t : ℝ) :=
    ‖riemannZeta (linePoint t) * mollifier k (linePoint t) - 1‖ ^ (4/3:ℝ)
  have hp (k : ℕ) : Continuous (P k) := by
    have hm : Continuous (fun t => mollifier k (linePoint t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (mollifier_analyticAt k _).continuousAt.comp (by unfold linePoint; fun_prop)
    exact ((continuous_critical_zeta.mul hm).sub continuous_const).norm.rpow_const
      fun _ => Or.inr (by norm_num)
  let F (k : ℕ) (t : ℝ) := taperWeight X Y k * P k t
  have hi (k : ℕ) (_ : k ∈ Finset.Ico X Y) : IntervalIntegrable (F k) volume 0 T :=
    (continuous_const.mul (hp k)).intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on (by linarith : 0 ≤ T)
    ((productPower_cont X Y).intervalIntegrable _ _)
    ((show Continuous (fun t => ∑ k ∈ Finset.Ico X Y, F k t) from
      continuous_finsetSum _ (fun k _ => continuous_const.mul (hp k))).intervalIntegrable _ _)
    (fun t _ => power_average hx hy t)).trans ?_
  rw [intervalIntegral.integral_finsetSum hi]
  refine le_trans (b:=∑ k ∈ Finset.Ico X Y, taperWeight X Y k * (C*T*(Real.log T)^2)) ?_
    (by rw [← Finset.sum_mul,taper_sum hx hy,one_mul])
  refine Finset.sum_le_sum fun k hk => ?_
  unfold F
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h T ht k (hx.trans (Finset.mem_Ico.mp hk).1)
    ((show (k:ℝ) ≤ Y by exact_mod_cast (Finset.mem_Ico.mp hk).2.le).trans hY))
      (taper_nonneg hx hy hk)

#print axioms flat_four_thirds

end RiemannResearch.Analysis.FZInterval
