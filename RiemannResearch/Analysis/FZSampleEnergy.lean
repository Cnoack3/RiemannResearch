import RiemannResearch.Analysis.FZFlatMollifier
import RiemannResearch.Analysis.FZLatticeMass
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.MontgomeryCauchyGram
import Mathlib.Tactic

/-!
# Translated local energies of the actual flat mollified zeta product

The centers are (j+z)/α. The kernel is Cauchy's weight in the
dimensionless coordinate L(αt-z-j). All arithmetic estimates are
uniform in the shift and in the integer endpoints of the taper.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open MontgomeryPoisson MontgomeryLocalMass

def sampleWeight (α T z : ℝ) (j : ℤ) (t : ℝ) :=
  cauchyWeight (Real.log T * (α*t-z-j))

def sampleEnergy (α T z : ℝ) (X Y : ℕ) (j : ℤ) :=
  Real.log T * ∫ t in (0:ℝ)..(2*T), productPower X Y t * sampleWeight α T z j t

theorem sampleWeight_node {α : ℝ} (ha : 0 < α) (T z : ℝ) (j : ℤ) (t : ℝ) :
    sampleWeight α T z j t = cauchyWeight (Real.log T * α * (t-node α z j)) := by
  unfold sampleWeight node
  congr 1
  field_simp
  ring

theorem sampleWeight_cont (α T z : ℝ) (j : ℤ) : Continuous (sampleWeight α T z j) := by
  unfold sampleWeight cauchyWeight
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

theorem sampleEnergy_nonneg {T : ℝ} (ht : 1 < T) (α z : ℝ) (X Y : ℕ) (j : ℤ) :
    0 ≤ sampleEnergy α T z X Y j := by
  refine mul_nonneg (Real.log_pos ht).le
    (intervalIntegral.integral_nonneg (by linarith : (0:ℝ) ≤ 2*T) ?_)
  intro t _
  unfold productPower sampleWeight cauchyWeight
  positivity

theorem sampleWeight_sum {T : ℝ} (hT : 1 ≤ Real.log T) (α z t : ℝ) (J : Finset ℤ) :
    ∑ j ∈ J, sampleWeight α T z j t ≤ 32 := by
  refine le_trans ?_ (inverseSquareEnvelope_row_le J ⌊α*t-z⌋)
  refine Finset.sum_le_sum fun j _ => ?_
  have h := cauchyWeight_le_cell_envelope (α*t-z) j
  rw [Int.floor_intCast] at h
  refine le_trans ?_ h
  unfold sampleWeight cauchyWeight
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  rw [mul_pow]
  exact add_le_add (le_refl _) (le_mul_of_one_le_left
    (sq_nonneg _) (one_le_pow₀ hT))

theorem sampleEnergy_identity (α T z : ℝ) (X Y : ℕ) (J : Finset ℤ) :
    ∑ j ∈ J, sampleEnergy α T z X Y j =
      Real.log T * ∫ t in (0:ℝ)..(2*T),
        productPower X Y t * ∑ j ∈ J, sampleWeight α T z j t := by
  unfold sampleEnergy
  simp_rw [Finset.mul_sum]
  have h (j : ℤ) (_ : j ∈ J) : IntervalIntegrable
      (fun t => productPower X Y t * sampleWeight α T z j t) volume 0 (2*T) :=
    ((productPower_cont X Y).mul (sampleWeight_cont α T z j)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum h,Finset.mul_sum]

theorem sampleEnergy_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 < T → 1 ≤ Real.log T →
      ∀ X Y : ℕ, 1 ≤ X → X < Y → (Y:ℝ) ≤ 2*T →
        ∀ α z : ℝ, ∀ J : Finset ℤ, ∑ j ∈ J, sampleEnergy α T z X Y j ≤
          C * T * Real.log T ^ 3 := by
  obtain ⟨C,hC,h⟩ := flat_four_thirds
  refine ⟨256*C,by positivity,?_⟩
  intro T ht hL X Y hx hy hY α z J
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos ht
  have hb : Real.log (2*T) ≤ 2*Real.log T := by
    rw [Real.log_mul (by norm_num) ht0.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hs := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 2*T)) hb 2
  have hi := ((productPower_cont X Y).mul (continuous_finsetSum J
    (fun j _ => sampleWeight_cont α T z j))).intervalIntegrable (μ:=volume) 0 (2*T)
  rw [sampleEnergy_identity]
  have hm := intervalIntegral.integral_mono_on (by linarith : (0:ℝ) ≤ 2*T) hi
    ((continuous_const.mul (productPower_cont X Y) :
      Continuous (fun t => 32*productPower X Y t)).intervalIntegrable _ _)
    (fun t _ => by
      simp only [Pi.mul_apply]
      rw [mul_comm (32:ℝ)]
      exact mul_le_mul_of_nonneg_left (sampleWeight_sum hL α z t J)
        (by unfold productPower; positivity))
  simp only [Pi.mul_apply] at hm
  rw [intervalIntegral.integral_const_mul] at hm
  have he := (h (2*T) (by linarith) X Y hx hy hY).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  exact (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left he (by norm_num))) hl.le).trans_eq (by ring)

end RiemannResearch.Analysis.FZInterval
