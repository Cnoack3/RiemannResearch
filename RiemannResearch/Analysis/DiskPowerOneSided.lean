/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DiskPowerBlocks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A positive witness near the end of the prime Airy grid

Source: The Critical Line, the original cubic grid. For each mode choose a
power in the left half-plane and the conjugate quadratic killing that power.
The statements take the resulting nonnegative coefficients as data. Iterating
the exact three-term identity turns an upper bound on a block into a lower
bound at its start. There are no pairwise separation assumptions.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.DiskPowerDetection

variable {ι : Type*}

theorem trace_three (S : Finset ι) (z c : ι → ℂ) (m j : ℕ) (u v : ℝ) :
    traceAt S z c j + u * traceAt S z c (j+m) + v * traceAt S z c (j+2*m) =
      traceAt S z (fun i => c i * (1 + u * z i ^ m + v * z i ^ (2*m))) j := by
  simp only [traceAt, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add, pow_add]
  ring

theorem trace_onesided (S : Finset ι) (z c : ι → ℂ) (L : ℕ)
    {C B : ℝ} (hc : 1 ≤ C) (hb : 0 ≤ B)
    (root : ∀ i ∈ S, ∃ (m : ℕ) (u v : ℝ), 2*m ≤ L ∧ 0 ≤ u ∧ 0 ≤ v ∧
      1 + u + v ≤ C ∧ (1 + u * z i ^ m + v * z i ^ (2*m) : ℂ) = 0)
    (h : ∀ j ≤ S.card * L, (traceAt S z c j).re ≤ B) :
    -(C ^ S.card - 1) * B ≤ (traceAt S z c 0).re := by
  classical
  induction S using Finset.induction_on generalizing c B with
  | empty => simp [traceAt]
  | @insert a S ha ih =>
    obtain ⟨m,u,v,hm,hu,hv,hcuv,he⟩ := root a (mem_insert_self _ _)
    let f := fun j => (traceAt (insert a S) z c j).re
    let d := fun i => c i * (1 + u * z i ^ m + v * z i ^ (2*m))
    have eq (j : ℕ) : f j + u * f (j+m) + v * f (j+2*m) = (traceAt S z d j).re := by
      have ht := trace_three (insert a S) z c m j u v
      have hd : d a = 0 := by simp [d, he]
      change _ = traceAt (insert a S) z d j at ht
      rw [show traceAt (insert a S) z d j = traceAt S z d j by
        simp [traceAt, ha, hd]] at ht
      simpa [f] using congrArg Complex.re ht
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul] at h
    have bound (j : ℕ) (hj : j ≤ S.card * L) :
        u * f (j+m) + v * f (j+2*m) ≤ (C-1)*B := by
      have p : f (j+m) ≤ B := h _ (by omega)
      have q : f (j+2*m) ≤ B := h _ (by omega)
      linarith only [mul_le_mul_of_nonneg_left p hu, mul_le_mul_of_nonneg_left q hv,
        mul_le_mul_of_nonneg_right hcuv hb]
    have hs : ∀ j ≤ S.card * L, (traceAt S z d j).re ≤ C*B := by
      intro j hj
      rw [← eq]
      have p : f j ≤ B := h _ (by omega)
      linarith only [bound j hj,p]
    have hp := ih d (mul_nonneg (by linarith : 0 ≤ C) hb)
      (fun i hi => root i (mem_insert_of_mem hi)) hs
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    change _ ≤ f 0
    linarith only [hp, eq 0, bound 0 (Nat.zero_le _)]

end RiemannResearch.Analysis.DiskPowerDetection
