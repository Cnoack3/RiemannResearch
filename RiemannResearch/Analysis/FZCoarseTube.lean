import RiemannResearch.Analysis.FZJensenTube
import Mathlib.Tactic

/-!
# An unconditional bound when a tube does not need the small disk test

The actual local zero count handles large radii. The unit interval is
open on the left, so we take the half-width strictly below one half.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem unit_count_le (T a : ℝ) :
    (∑ i : Copies T, if a < i.1.1.im ∧ i.1.1.im ≤ a + 1 then (1 : ℝ) else 0)
      ≤ Ncount a (a+1) := by
  classical
  rw [← realSum_eq_copies (f:=fun u : ℂ => if a < u.im ∧ u.im ≤ a+1 then 1 else 0)]
  unfold realSum Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a (a+1)),Nat.cast_sum]
  let s := (cutoff T).filter (fun u : ℂ => a < u.im ∧ u.im ≤ a+1)
  have hsub : s ⊆ (zerosIn_finite a (a+1)).toFinset := by
    intro u hu
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    rw [Set.Finite.mem_toFinset]
    exact ⟨(mem_cutoff.mp hu).1,he⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun u => (zeroMult u : ℝ))
    hsub (fun u _ _ => by positivity)
  simpa only [s,Finset.sum_filter,mul_ite,mul_one,mul_zero] using h

theorem tubeMass_unit {T c t h r : ℝ} (hT : 1 < T) (hc : 0 ≤ c)
    (hh : h < 1 / 2) {δ : ℝ} (hr : Real.log T * δ ≤ r) :
    tubeMass T c δ t h ≤
      Real.exp (c*r) * (Ncount (t-1/2) (t-1/2+1) : ℝ) := by
  classical
  have hl := Real.log_pos hT
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (unit_count_le T (t-1/2)) (Real.exp_nonneg _))
  rw [tubeMass,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : InTube δ t h i.1.1
  · obtain ⟨ha,hb⟩ := abs_le.mp hi.2
    have he : t-1/2 < i.1.1.im ∧ i.1.1.im ≤ t-1/2+1 := ⟨by linarith,by linarith⟩
    rw [if_pos hi,if_pos he,mul_one,tilt,Real.exp_le_exp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    have hd : copyDisplacement T i ≤ δ := hi.1
    exact (mul_le_mul_of_nonneg_left hd hl.le).trans hr
  · rw [if_neg hi]
    split <;> positivity

theorem tubeMass_nonneg (T c δ t h : ℝ) : 0 ≤ tubeMass T c δ t h := by
  classical
  unfold tubeMass tilt
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem uniform_tubeCost {K : ℝ} (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {T c δ t h r : ℝ}, 4 ≤ T → 0 ≤ c → |t| ≤ T+1 →
      h < 1 / 2 → 1 ≤ r → h ≤ r / Real.log T →
      ((Real.log T ≤ 256*r ∧ Real.log T * δ ≤ r) ∨ DiskTest T δ t h r K) →
      tubeMass T c δ t h ≤ D * (r * Real.exp (c*r)) := by
  obtain ⟨B,hB,hb⟩ := local_zero_count
  let D := max (512*B) ((K+Real.log 2)/Real.log 2)
  have hd : 512*B ≤ D := le_max_left _ _
  refine ⟨D,by linarith,?_⟩
  intro T c δ t h r hT hc ht hh hr hw htest
  have hT' : 1 < T := by linarith
  have ht0 := zero_lt_one.trans hT'
  have hr' := zero_lt_one.trans_le hr
  rcases htest with ⟨hlarge,hmark⟩|hdisk
  · have hlt : |t-1/2|+3 ≤ T^2 := by
      obtain ⟨h1,h2⟩ := abs_le.mp ht
      have hh' : |t-1/2| ≤ T+2 := abs_le.mpr ⟨by linarith,by linarith⟩
      nlinarith
    have hlog := Real.log_le_log (by positivity) hlt
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hcount : (Ncount (t-1/2) (t-1/2+1) : ℝ) ≤ D*r := by
      refine (hb _).trans ?_
      calc
        _ ≤ B*(512*r) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 512*B*r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hd hr'.le
    exact (tubeMass_unit hT' hc hh hmark).trans ((mul_le_mul_of_nonneg_left hcount
      (Real.exp_nonneg _)).trans_eq (by ring))
  · exact (diskTest_weighted hT' hc hr hw hK hdisk).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms uniform_tubeCost

end RiemannResearch.Analysis.FZInterval
