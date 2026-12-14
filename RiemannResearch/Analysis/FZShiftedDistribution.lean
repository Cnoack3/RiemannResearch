import RiemannResearch.Analysis.FZShiftedEnergy
import RiemannResearch.Analysis.FZSampleCriterion
import RiemannResearch.Analysis.FZWeakProduct
import Mathlib.Tactic

/-!
# Weak distribution in every logarithmic bin at a moving horizontal shift

An arbitrary finite stack of descending height blocks is allowed, down to
one absolute starting height. The same phase shift is used on all blocks.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval

def blockTop (T : ℝ) (i : ℕ) := T / 2^i

def blockRange (H T : ℝ) (m : ℕ) : Prop :=
  ∀ i ∈ Finset.range m, H ≤ blockTop T i

def shiftedStack (α T z : ℝ) (m : ℕ) (j : ℤ) :=
  ∑ i ∈ Finset.range m, shiftEnergy α (blockTop T i) z (logStrike (blockTop T i)) j

def shiftedLevel (α T z : ℝ) (m : ℕ) (j : ℤ) :=
  Real.exp (Real.log (1 + shiftedStack α T z m j) / 2)

theorem block_sum (T : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, blockTop T i = 2*T - 2 * blockTop T m := by
  induction m with
  | zero => simp [blockTop]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    unfold blockTop
    rw [pow_succ]
    field_simp
    <;> ring

theorem stack_nonneg {H T : ℝ} {m : ℕ} (hH : 1 < H) (hm : blockRange H T m)
    (α z : ℝ) (j : ℤ) : 0 ≤ shiftedStack α T z m j :=
  Finset.sum_nonneg fun i hi => shiftEnergy_nonneg (hH.trans_le (hm i hi)) _ _ _ _

theorem shiftedLevel_ge_one {H T : ℝ} {m : ℕ} (hH : 1 < H) (hm : blockRange H T m)
    (α z : ℝ) (j : ℤ) : 1 ≤ shiftedLevel α T z m j := by
  have h := stack_nonneg hH hm α z j
  exact Real.one_le_exp_iff.mpr (div_nonneg
    (Real.log_nonneg (le_add_of_nonneg_right h)) (by norm_num))

theorem shiftedLevel_identity {H T : ℝ} {m : ℕ} (hH : 1 < H) (hm : blockRange H T m)
    (α z : ℝ) (j : ℤ) :
    Real.exp (2 * Real.log (shiftedLevel α T z m j)) = 1 + shiftedStack α T z m j := by
  unfold shiftedLevel
  rw [Real.log_exp,show ∀ x : ℝ, 2 * (x / 2) = x from fun x => by ring,
    Real.exp_log (by linarith [stack_nonneg hH hm α z j])]

theorem shiftedStack_sum :
    ∃ H C : ℝ, 1 < H ∧ 0 < C ∧ ∀ T : ℝ, 1 < T →
      ∀ m : ℕ, blockRange H T m → ∀ α z : ℝ, ∀ J : Finset ℤ,
        ∑ j ∈ J, shiftedStack α T z m j ≤ C*T := by
  obtain ⟨C,hC,he⟩ := shiftEnergy_log_sum
  obtain ⟨H,h⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop (1:ℝ)))
  refine ⟨H,2*C,(h _ le_rfl).2,by positivity,?_⟩
  intro T ht m hm α z J
  unfold shiftedStack
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s:=Finset.range m)
    (fun i hi => (h _ (hm i hi)).1 α z J)).trans ?_
  rw [← Finset.mul_sum,block_sum]
  have hp : 0 < blockTop T m := by
    have ht0 := zero_lt_one.trans ht
    unfold blockTop
    positivity
  nlinarith [mul_pos hC hp]

/-- Strong square bound for the levels on every full translated lattice. -/
theorem shiftedLevel_sum {α : ℝ} (ha : 0 < α) :
    ∃ H B : ℝ, 1 < H ∧ 0 < B ∧ ∀ T : ℝ, 1 < T →
      ∀ m : ℕ, blockRange H T m → ∀ z : ℝ,
      ∑ j ∈ nodes α T z, Real.exp (2 * Real.log (shiftedLevel α T z m j)) ≤ B*T := by
  obtain ⟨H,C,hH,hC,he⟩ := shiftedStack_sum
  refine ⟨H,α+3+C,hH,by positivity,?_⟩
  intro T ht m hm z
  simp_rw [shiftedLevel_identity hH hm]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,add_mul]
  exact add_le_add (nodes_card ht ha z) (he T ht m hm α z _)

theorem shifted_band_unconditional {α : ℝ} (ha : 0 < α) :
    ∃ H B : ℝ, 1 < H ∧ 0 < B ∧ ∀ T : ℝ, 1 < T →
      ∀ m : ℕ, blockRange H T m → ∀ z : ℝ, ∀ n : ℕ,
      ((logBand (nodes α T z) (shiftedLevel α T z m) n).card : ℝ) ≤
        B*T * Real.exp (-2*(n:ℝ)) := by
  obtain ⟨H,B,hH,hB,he⟩ := shiftedLevel_sum ha
  refine ⟨H,B,hH,hB,?_⟩
  intro T ht m hm z n
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  let J := logBand (nodes α T z) (shiftedLevel α T z m) n
  refine le_trans (b:=∑ _ ∈ J, Real.exp (2*(n:ℝ))) (by simp [J]) ?_
  refine le_trans (b:=∑ j ∈ J, Real.exp (2 * Real.log (shiftedLevel α T z m j))) ?_ ?_
  · refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← (Finset.mem_filter.mp hj).2]
    exact Nat.floor_le (Real.log_nonneg (shiftedLevel_ge_one hH hm α z j))
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => Real.exp_nonneg _)).trans (he T ht m hm z)

#print axioms shifted_band_unconditional

end RiemannResearch.Analysis.FZInterval
