import RiemannResearch.Analysis.FZSampleEnergy
import RiemannResearch.Analysis.FZWeakProduct
import Mathlib.Tactic

/-!
# Large-level distribution on every translated lattice

The levels are defined from the actual mollified product on the critical
line. They are not bounds on the complex disk without an additional estimate.
See RH/FZLocalMass.md for the original sufficient weak distribution condition.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def sampleLevel (α T z : ℝ) (X Y : ℕ) (j : ℤ) :=
  Real.exp ((3/4:ℝ) * Real.log (1 + sampleEnergy α T z X Y j))

theorem sampleLevel_ge_one {T : ℝ} (ht : 1 < T) (α z : ℝ) (X Y : ℕ) (j : ℤ) :
    1 ≤ sampleLevel α T z X Y j := by
  unfold sampleLevel
  exact Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num)
    (Real.log_nonneg (le_add_of_nonneg_right (sampleEnergy_nonneg ht α z X Y j))))

theorem sampleLevel_identity {T : ℝ} (ht : 1 < T) (α z : ℝ) (X Y : ℕ) (j : ℤ) :
    Real.exp ((4/3:ℝ) * Real.log (sampleLevel α T z X Y j)) =
      1 + sampleEnergy α T z X Y j := by
  unfold sampleLevel
  rw [Real.log_exp,← mul_assoc,show (4/3:ℝ)*(3/4) = 1 by norm_num,one_mul,
    Real.exp_log (by linarith [sampleEnergy_nonneg ht α z X Y j])]

theorem sampleLevel_tail {T : ℝ} (ht : 1 < T) (α z : ℝ) (X Y : ℕ) (J : Finset ℤ)
    {u : ℝ} (hu : 1 ≤ u) :
    ((J.filter (fun j => u ≤ Real.log (sampleLevel α T z X Y j))).card : ℝ) *
      Real.exp (4/3*u) ≤ 2 * ∑ j ∈ J, sampleEnergy α T z X Y j := by
  let S := J.filter (fun j => u ≤ Real.log (sampleLevel α T z X Y j))
  have h (j : ℤ) (hj : j ∈ S) : Real.exp (4/3*u) ≤ 2 * sampleEnergy α T z X Y j := by
    have ha := (Finset.mem_filter.mp hj).2
    have hb := (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4/3))).trans_eq
        (sampleLevel_identity ht α z X Y j)
    linarith [Real.add_one_le_exp (4/3*u)]
  refine le_trans (b:=∑ j ∈ S, Real.exp (4/3*u)) (by simp [S]) ?_
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => sampleEnergy_nonneg ht α z X Y j)) (by norm_num)


/-- Uniform in the moving shift, the taper, the sample set and real levels. -/
theorem sample_tail_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 < T → 1 ≤ Real.log T →
      ∀ X Y : ℕ, 1 ≤ X → X < Y → (Y:ℝ) ≤ 2*T →
        ∀ α z : ℝ, ∀ J : Finset ℤ, ∀ u : ℝ, 1 ≤ u →
          ((J.filter (fun j => u ≤ Real.log (sampleLevel α T z X Y j))).card : ℝ) ≤
            C*T*Real.exp (3*Real.log (Real.log T) - 4/3*u) := by
  obtain ⟨C,hC,h⟩ := sampleEnergy_sum
  refine ⟨2*C,by positivity,?_⟩
  intro T ht hl X Y hx hy hY α z J u hu
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  have hlog := Real.log_pos ht
  rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hlog]
  refine (sampleLevel_tail ht α z X Y J hu).trans ?_
  exact (mul_le_mul_of_nonneg_left (h T ht hl X Y hx hy hY α z J)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem sample_band_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 < T → 1 ≤ Real.log T →
      ∀ X Y : ℕ, 1 ≤ X → X < Y → (Y:ℝ) ≤ 2*T →
        ∀ α z : ℝ, ∀ J : Finset ℤ, ∀ b : ℝ, ∀ n : ℕ, 1 ≤ n →
          3*Real.log (Real.log T) ≤ (4/3-b)*n →
          ((logBand J (sampleLevel α T z X Y) n).card : ℝ) ≤ C*T*Real.exp (-b*n) := by
  obtain ⟨C,hC,h⟩ := sample_tail_unconditional
  refine ⟨C,hC,?_⟩
  intro T ht hl X Y hx hy hY α z J b n hn hb
  have ht0 : 0 < T := by linarith
  refine le_trans ?_ ((h T ht hl X Y hx hy hY α z J n (by exact_mod_cast hn)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨h1,?_⟩
  rw [← h2]
  exact Nat.floor_le (Real.log_nonneg (sampleLevel_ge_one ht α z X Y j))

#print axioms sample_tail_unconditional
#print axioms sample_band_unconditional

end RiemannResearch.Analysis.FZInterval
