/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunLogCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A vanishing mean of logarithmic cost per index

At an exponential peak of rate d the logarithmic cost is at least d n.
After division by n+1 every such peak with n ≥ 1 costs at least d/2.
The formula is also defined at zero. The counting argument discards this
one index before applying the positive fraction theorem.
-/

noncomputable section
open Filter
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def normalizedRunCost (n : ℕ) : ℝ := runLogCost n / ((n:ℝ) + 1)

theorem normalizedRunCost_nonneg (n : ℕ) : 0 ≤ normalizedRunCost n := by
  have hx : 0 ≤ runExcess n := le_max_left _ _
  unfold normalizedRunCost runLogCost
  exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right hx)) (by positivity)

/-- The scale runCenter n is at least n, independently of the slope. -/
private theorem normalized_peak {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n)
    (h : sampled runReading n < -Real.exp (runCenter n * d)) :
    d/2 ≤ normalizedRunCost n := by
  have hx : Real.exp (runCenter n * d) < runExcess n := by
    unfold runExcess
    exact lt_of_lt_of_le (by linarith only [h]) (le_max_right _ _)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold normalizedRunCost
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ) + 1)).mpr
  calc
    d/2 * ((n:ℝ)+1) ≤ (n:ℝ) * d := by
      linarith only [mul_le_mul_of_nonneg_right hn' hd.le]
    _ ≤ runCenter n * d := mul_le_mul_of_nonneg_right (le_runCenter n) hd.le
    _ = Real.log (Real.exp (runCenter n * d)) := (Real.log_exp _).symm
    _ ≤ Real.log (1 + runExcess n) :=
      Real.log_le_log (Real.exp_pos _) (by linarith only [hx])

/-- A counterexample to RH forces a fixed positive lower mean on every
long enough interval, with no restriction on the starting index. -/
theorem normalized_cost_floor (h : ¬ RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ a L : ℕ, K ≤ L →
      c * (L:ℝ) ≤ ∑ n ∈ Finset.Ico a (a+L), normalizedRunCost n := by
  have hD : 0 < maximalDisplacement := lt_of_le_of_ne maximalDisplacement_nonneg
    (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp h))
  obtain ⟨d,hd,hD'⟩ := exists_between hD
  let P := fun n : ℕ => 1 ≤ n ∧ sampled runReading n < -Real.exp (runCenter n * d)
  have hg : BoundedGaps P := by
    apply (both_prime_gaps hd.le hD').1.eventually_mono
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn hx
    exact ⟨hn,hx⟩
  obtain ⟨p,hp,K,hK⟩ := hg.positive_fraction
  refine ⟨p*(d/2),by positivity,K+1,?_⟩
  intro a L hL
  have hpos : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : p * (L:ℝ) ≤ (runCount P a L:ℝ) :=
    (le_div_iff₀ hpos).mp (hK a L (by omega))
  rw [mul_right_comm p (d/2) (L:ℝ)]
  apply (mul_le_mul_of_nonneg_right hb (half_pos hd).le).trans
  exact runCount_charge (P := P) normalizedRunCost_nonneg
    (fun _ hx => normalized_peak hd hx.1 hx.2) a L

/-- Only a vanishing selected mean is required after dividing each
logarithmic cost by its own index plus one. -/
theorem normalized_log_cost_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∀ A K : ℕ, ∃ a L : ℕ, A ≤ a ∧ K < L ∧
      (∑ n ∈ Finset.Ico a (a+L), normalizedRunCost n) ≤ ε * (L:ℝ)) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,hc,K,hK⟩ := normalized_cost_floor hn
    obtain ⟨a,L,_,hL,hb⟩ := h (c/2) (half_pos hc) 0 K
    have hpos : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
    exact (mul_lt_mul_of_pos_right (half_lt_self hc) hpos).not_ge ((hK a L hL.le).trans hb)
  · intro hr ε hε A K
    have hrun := (longRuns_nonneg_iff_RH prime_comparison).mpr hr
    obtain ⟨a,ha,hblock⟩ := hrun.after A (K+1)
    refine ⟨a,K+1,ha,Nat.lt_succ_self K,?_⟩
    have hz : (∑ n ∈ Finset.Ico a (a+(K+1)), normalizedRunCost n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
      rw [normalizedRunCost,runLogCost,runExcess,max_eq_left (neg_nonpos.mpr (hblock n hl hu)),
        add_zero,Real.log_one,zero_div]
    rw [hz]
    positivity

#print axioms normalized_cost_floor
#print axioms normalized_log_cost_iff_RH

end RiemannResearch.Analysis.PrimeRuns
