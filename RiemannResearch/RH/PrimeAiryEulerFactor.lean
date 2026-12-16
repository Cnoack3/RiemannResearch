import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff

/-!
# Deleting an Euler factor from the finite arithmetic barrier

Source: C. Noack, Prime phases and the Airy sheet, Theorem 5.
These are finite signed identities, including the strict first step
for the prime two at center three. The probabilistic strict inequality
requires a separate support argument.
-/
noncomputable section
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.Analysis.PurePrimeFactorialHeads
open RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
open RiemannResearch.RH.Burnol.PrimeMomentCapacity
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

def headPrimes (s k : ℕ) :=
  (Finset.range (ratioCutoff s k + 1)).filter Nat.Prime

def primeTerm (s k p : ℕ) : ℝ :=
  (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^s

def removedDeficit (s k p : ℕ) (R : ℝ) :=
  (1/((s:ℝ)-1)^(k+1) - ∑ q ∈ (headPrimes s k).erase p, primeTerm s k q) * R^(k+1)

theorem removal_identity (s k p : ℕ) (R : ℝ) :
    removedDeficit s k p R = deficit s R k +
      if p ∈ headPrimes s k then primeTerm s k p * R^(k+1) else 0 := by
  rw [deficit, pureCoefficient_eq_prime_logs, removedDeficit]
  change _ = (1/((s:ℝ)-1)^(k+1) - ∑ q ∈ headPrimes s k, primeTerm s k q) * R^(k+1) + _
  by_cases hp : p ∈ headPrimes s k
  · rw [if_pos hp, ← Finset.add_sum_erase (headPrimes s k) (primeTerm s k) hp]
    ring
  rw [if_neg hp, Finset.erase_eq_of_notMem hp, add_zero]

theorem primeTerm_pos {p : ℕ} (hp : p.Prime) (s k : ℕ) :
    0 < primeTerm s k p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hlog := Real.log_pos h
  have hp' : 0 < (p:ℝ) := by linarith
  unfold primeTerm
  positivity

def removedHeight (s p j : ℕ) : ℝ :=
  (if j = 0 then 0 else Real.log (1+max (removedDeficit s (j-1) p (testRadius s)) 0)) -
    (j:ℝ)^(2/3:ℝ)

theorem height_le_removed (s p j : ℕ) :
    height s j ≤ removedHeight s p j := by
  unfold height signal removedHeight
  refine sub_le_sub ?_ le_rfl
  split_ifs with hj
  · exact le_rfl
  apply Real.log_le_log (by positivity)
  refine add_le_add le_rfl (max_le_max ?_ le_rfl)
  rw [removal_identity]
  apply le_add_of_nonneg_right
  split_ifs with hp
  · exact mul_nonneg (primeTerm_pos (Finset.mem_filter.mp hp).2 _ _).le
      (pow_nonneg (Real.sqrt_nonneg _) _)
  exact le_rfl

theorem center_three_two :
    height 3 1 < removedHeight 3 2 1 := by
  have he : headPrimes 3 0 = {2} := by decide
  have hr : 0 < testRadius 3 := Real.sqrt_pos.mpr (by norm_num)
  have ht : primeTerm 3 0 2 < 1/2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num [primeTerm]
    linarith
  have hd : 0 < deficit 3 (testRadius 3) 0 := by
    rw [deficit,pureCoefficient_eq_prime_logs]
    change 0 < (1/((3:ℝ)-1)^(0+1:ℕ) - ∑ q ∈ headPrimes 3 0, primeTerm 3 0 q) *
      testRadius 3^(0+1:ℕ)
    rw [he, Finset.sum_singleton]
    apply mul_pos _ (pow_pos hr _)
    norm_num
    linarith
  have hd' : deficit 3 (testRadius 3) 0 < removedDeficit 3 0 2 (testRadius 3) := by
    rw [removal_identity,if_pos (by simp [he] : 2 ∈ headPrimes 3 0)]
    exact lt_add_of_pos_right _ (mul_pos (primeTerm_pos Nat.prime_two _ _) (pow_pos hr _))
  simp only [height,signal,removedHeight,if_neg (by decide : (1:ℕ) ≠ 0),Nat.sub_self,
    max_eq_left hd.le,max_eq_left (hd.trans hd').le]
  have hh := Real.log_lt_log
    (show 0 < 1 + deficit 3 (testRadius 3) 0 by linarith)
    (show 1 + deficit 3 (testRadius 3) 0 < 1 + removedDeficit 3 0 2 (testRadius 3) by linarith)
  linarith only [hh]

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.removal_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms removal_identity
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.primeTerm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeTerm_pos
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.height_le_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms height_le_removed
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.center_three_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms center_three_two

end RiemannResearch.RH.Burnol.PrimeAiryGrid
