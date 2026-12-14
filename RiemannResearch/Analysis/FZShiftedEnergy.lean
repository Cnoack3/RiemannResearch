import RiemannResearch.Analysis.FZSampleEnergy
import RiemannResearch.Analysis.ConreyBaluyotSquareRootEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import Mathlib.Tactic

/-!
# Unconditional square means for a shifted true mollified product

Use the project's square root scale Mellin mollifier. A horizontal
shift of ceil(log log T) / log T pays for the sampling factor log T.
No complex disk comparison is used in this estimate.
-/

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate ConreyBaluyot MontgomeryPoisson

def shiftEnergy (α T z : ℝ) (k : ℕ) (j : ℤ) :=
  Real.log T * ∫ t in T/2..T, ‖gridProduct T k 2 t - 1‖ ^ 2 * sampleWeight α T z j t

def logStrike (T : ℝ) := ⌈Real.log (Real.log T)⌉₊

theorem shifted_square_cont {T : ℝ} (ht : 0 < T) (k : ℕ) :
    ContinuousOn (fun t => ‖gridProduct T k 2 t - 1‖ ^ 2) (uIcc (T / 2) T) := by
  let σ := 1 / 2 + (k : ℝ) / Real.log T
  let f := gridProduct T k 2
  let g := fun t => f t - 1
  have hst : T / 2 ≤ T := by linarith
  have hc : ContinuousOn f (uIcc (T / 2) T) := by
    let z := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I
    have hz : Continuous z := by unfold z; fun_prop
    intro t h
    rw [uIcc_of_le hst] at h
    have hn : z t ≠ 1 := by
      intro he
      have hi := congrArg Complex.im he
      simp [z] at hi
      linarith only [ht,h.1,hi]
    exact (((analyticAt_riemannZeta hn).mul (analyticAt_integerMollifier σ (movingScale T 2)
      (movingLength T 2) (z t))).continuousAt.comp hz.continuousAt).continuousWithinAt
  have hg : ContinuousOn g (uIcc (T / 2) T) := hc.sub continuousOn_const
  exact hg.norm.pow 2

theorem shiftEnergy_nonneg {T : ℝ} (ht : 1 < T) (α z : ℝ) (k : ℕ) (j : ℤ) :
    0 ≤ shiftEnergy α T z k j := by
  refine mul_nonneg (Real.log_pos ht).le
    (intervalIntegral.integral_nonneg (by linarith : T/2 ≤ T) ?_)
  intro t _
  unfold sampleWeight cauchyWeight
  positivity

theorem shiftEnergy_identity {T : ℝ} (ht : 0 < T) (α z : ℝ) (k : ℕ) (J : Finset ℤ) :
    ∑ j ∈ J, shiftEnergy α T z k j =
      Real.log T * ∫ t in T/2..T,
        ‖gridProduct T k 2 t - 1‖ ^ 2 * ∑ j ∈ J, sampleWeight α T z j t := by
  unfold shiftEnergy
  simp_rw [Finset.mul_sum]
  have h (j : ℤ) (_ : j ∈ J) : IntervalIntegrable
      (fun t => ‖gridProduct T k 2 t - 1‖ ^ 2 * sampleWeight α T z j t)
        volume (T/2) T :=
    ((shifted_square_cont ht k).mul (sampleWeight_cont α T z j).continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum h,Finset.mul_sum]

theorem shiftEnergy_bound {T : ℝ} (ht : 1 < T) (hl : 1 ≤ Real.log T)
    (α z : ℝ) (k : ℕ) (J : Finset ℤ) :
    ∑ j ∈ J, shiftEnergy α T z k j ≤ Real.log T * (32 * gridEnergy T k 2) := by
  have ht0 := zero_lt_one.trans ht
  have hc := shifted_square_cont ht0 k
  have hi := (hc.mul (continuous_finsetSum J
    (fun j _ => sampleWeight_cont α T z j)).continuousOn).intervalIntegrable (μ:=volume)
  rw [shiftEnergy_identity ht0]
  have hm := intervalIntegral.integral_mono_on (by linarith : T/2 ≤ T) hi
    ((continuousOn_const.mul hc : ContinuousOn (fun t => 32 * ‖gridProduct T k 2 t - 1‖ ^ 2)
      (uIcc (T / 2) T)).intervalIntegrable)
    (fun t _ => by
      simp only [Pi.mul_apply]
      rw [mul_comm (32:ℝ)]
      exact mul_le_mul_of_nonneg_left (sampleWeight_sum hl α z t J) (sq_nonneg _))
  simp only [Pi.mul_apply] at hm
  rw [intervalIntegral.integral_const_mul] at hm
  exact mul_le_mul_of_nonneg_left hm (Real.log_pos ht).le

theorem shiftEnergy_log_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ α z : ℝ, ∀ J : Finset ℤ, ∑ j ∈ J, shiftEnergy α T z (logStrike T) j ≤ C*T := by
  let D := 2 * (128 * Real.pi * 64000) + 2704
  refine ⟨32*D,by unfold D; positivity,?_⟩
  filter_upwards [squareRoot_energy (B:=2) (by norm_num),eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (2:ℝ))] with T he ht hl hll
  change 2 ≤ Real.log (Real.log T) at hll
  have hk : Real.log (Real.log T) ≤ (logStrike T : ℝ) := Nat.le_ceil _
  have hk0 : 2 ≤ logStrike T := by exact_mod_cast hll.trans hk
  have hk1 : (logStrike T : ℝ) ≤ 2 * Real.log (Real.log T) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ Real.log (Real.log T) by linarith)
    unfold logStrike
    linarith
  have hb : gridEnergy T (logStrike T) 2 ≤ D*T*Real.exp (-(logStrike T : ℝ)) :=
    he _ hk0 hk1
  have hL := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hsave : Real.log T * Real.exp (-(logStrike T : ℝ)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact (Real.exp_log hL).symm.le.trans (Real.exp_le_exp.mpr hk)
  intro α z J
  refine (shiftEnergy_bound ht hl α z _ J).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 32))
    hL.le).trans ?_
  calc
    _ = 32 * D * T * (Real.log T * Real.exp (-(logStrike T : ℝ))) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by unfold D; positivity) hsave

#print axioms shiftEnergy_log_sum

end RiemannResearch.Analysis.FZInterval
