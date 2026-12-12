/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunTightness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A bounded logarithmic mean on selected prime blocks

Only the positive excess of the finite prime sum over its main term,
in units of the square scale, is charged. A single finite mean bound
on arbitrarily late and long intervals suffices. For a desired exceptional
fraction ε, choose the excess cutoff exp(2M/ε) before choosing an interval.
Proving that such a bounded mean exists remains the arithmetic problem.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeRuns

def runExcess (n : ℕ) : ℝ := max 0 (-sampled runReading n)

def runLogCost (n : ℕ) : ℝ := Real.log (1 + runExcess n)

private theorem upperTail_zero_excess {C : ℝ} {n : ℕ} (h : upperTail 0 C n) :
    C < runExcess n := by
  unfold upperTail at h
  rw [mul_zero,Real.exp_zero,mul_one] at h
  have hs : 0 < sampled runScale n := runScale_pos (runSlope n) (runCenter n)
  unfold runExcess
  apply lt_of_lt_of_le _ (le_max_right _ _)
  change C < -((sampled runMain n - sampled runPrimeSum n) / sampled runScale n)
  rw [← neg_div,lt_div_iff₀ hs]
  linarith only [h]

/-- Finite Markov inequality with exactly the same half-open interval
and endpoint convention as the sparse prime criterion. -/
theorem runCount_charge {P : ℕ → Prop} {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hp : ∀ n, P n → y ≤ w n) (a L : ℕ) :
    (runCount P a L : ℝ) * y ≤ ∑ n ∈ Finset.Ico a (a+L), w n := by
  classical
  let S := (Finset.range (a+L)).filter (fun n => a ≤ n ∧ P n)
  have hsub : S ⊆ Finset.Ico a (a+L) := by
    intro n hn
    obtain ⟨hi,hl,_⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Ico.mpr ⟨hl,Finset.mem_range.mp hi⟩
  change (S.card : ℝ) * y ≤ _
  calc
    _ = ∑ _n ∈ S, y := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, w n := Finset.sum_le_sum fun n hn => hp n (Finset.mem_filter.mp hn).2.2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hw n)

/-- The cost can diverge as slowly as desired. It need only be
nonnegative on nonnegative inputs and vanish at zero. -/
theorem bounded_cost_iff_RH {f : ℝ → ℝ}
    (h0 : f 0 = 0) (hf : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hlarge : ∀ y : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C < x → y ≤ f x) :
    (∃ M : ℝ, 0 < M ∧ ∀ A K : ℕ, ∃ a L : ℕ, A ≤ a ∧ K < L ∧
      (∑ n ∈ Finset.Ico a (a+L), f (runExcess n)) ≤ M * (L:ℝ)) ↔
      RiemannHypothesis := by
  constructor
  · rintro ⟨M,hM,hmean⟩
    apply tightAbove_zero_iff_RH.mp
    intro ε hε
    let y := 2*M/ε
    have hy : 0 < y := by unfold y; positivity
    have he : ε*y = 2*M := by
      unfold y
      rw [mul_comm,div_mul_cancel₀ _ hε.ne']
    obtain ⟨C,hC,hcost⟩ := hlarge y
    refine ⟨C,hC,?_⟩
    intro A K
    obtain ⟨a,L,ha,hL,hbound⟩ := hmean A K
    have hL0 : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
    have hmark := runCount_charge (P := upperTail 0 C)
      (w := fun n => f (runExcess n)) (fun n => hf _ (le_max_left _ _))
      (fun n hn => hcost _ (upperTail_zero_excess hn)) a L
    refine ⟨a,L,ha,hL,?_⟩
    rw [runFraction,div_lt_iff₀ hL0]
    apply lt_of_mul_lt_mul_right _ hy.le
    rw [mul_right_comm ε (L:ℝ) y,he]
    exact (hmark.trans hbound).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hM]) hL0)
  · intro hr
    have hrun := (longRuns_nonneg_iff_RH prime_comparison).mpr hr
    refine ⟨1,one_pos,?_⟩
    intro A K
    obtain ⟨a,ha,hblock⟩ := hrun.after A (K+1)
    refine ⟨a,K+1,ha,Nat.lt_succ_self K,?_⟩
    have hz : (∑ n ∈ Finset.Ico a (a+(K+1)), f (runExcess n)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
      rw [runExcess,max_eq_left (neg_nonpos.mpr (hblock n hl hu)),h0]
    rw [hz]
    positivity

/-- For the logarithm, an excess above exp(2M/ε) costs at least 2M/ε.
Thus at most ε/2 of a selected interval can exceed that fixed cutoff. -/
theorem bounded_log_cost_iff_RH :
    (∃ M : ℝ, 0 < M ∧ ∀ A K : ℕ, ∃ a L : ℕ, A ≤ a ∧ K < L ∧
      (∑ n ∈ Finset.Ico a (a+L), runLogCost n) ≤ M * (L:ℝ)) ↔
      RiemannHypothesis := by
  refine bounded_cost_iff_RH (f := fun x => Real.log (1+x)) ?_ ?_ ?_
  · simp
  · exact fun x hx => Real.log_nonneg (le_add_of_nonneg_right hx)
  · intro y
    refine ⟨Real.exp y,Real.exp_pos _,?_⟩
    intro x hx
    calc
      y = Real.log (Real.exp y) := (Real.log_exp y).symm
      _ ≤ Real.log (1+x) := Real.log_le_log (Real.exp_pos _) (by linarith only [hx])

#print axioms runCount_charge
#print axioms bounded_cost_iff_RH
#print axioms bounded_log_cost_iff_RH

end RiemannResearch.Analysis.PrimeRuns
