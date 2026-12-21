/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GapLaplaceOrder
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # A finite table controls lattice Laplace errors

Source: the Compact Orbit question on neighboring gaps. Both signs of
the error are bounded using positive shortfalls alone. The truncation
cost depends only on the reference law, including when the competing
law has atoms on the axes.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def window (m n N : ℕ) := Finset.Ico m N ×ˢ Finset.Ico n N

def total (μ : ProbabilityMeasure Plane) (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ S, mass μ p.1 p.2

def deficit (μ ν : ProbabilityMeasure Plane) (N : ℕ) : ℝ :=
  ∑ p ∈ window 0 0 N, max (mass μ p.1 p.2 - mass ν p.1 p.2) 0

theorem total_eq (μ : ProbabilityMeasure Plane) {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    total μ (window m n N) = lap μ m n - lap μ m N - lap μ N n + lap μ N N := by
  have h (i : ℕ) : ∑ j ∈ Finset.Ico n N, mass μ i j =
      (lap μ i n - lap μ i N) - (lap μ (i + 1) n - lap μ (i + 1) N) := by
    have t := Finset.sum_Ico_sub (fun j => lap μ i j - lap μ (i + 1) j) hn
    rw [← neg_inj, ← Finset.sum_neg_distrib]
    convert! t using 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [mass_eq]
      ring
    · ring
  unfold total window
  rw [Finset.sum_product]
  simp_rw [h]
  have t := Finset.sum_Ico_sub (fun i => lap μ i n - lap μ i N) hm
  rw [Finset.sum_sub_distrib] at t ⊢
  linarith

private theorem total_le (μ : ProbabilityMeasure Plane) {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    total μ (window m n N) ≤ lap μ m n := by
  have ha : Antitone (lap μ N) := antitone_nat_of_succ_le (lap_right μ N)
  rw [total_eq μ hm hn]
  linarith [ha hn, lap_nonneg μ m N]

private theorem total_rest_le (μ : ProbabilityMeasure Plane) {m n N : ℕ}
    (hm : m ≤ N) (hn : n ≤ N) :
    total μ (window 0 0 N) - total μ (window m n N) ≤ 1 - lap μ m n := by
  have ha : Antitone (lap μ N) := antitone_nat_of_succ_le (lap_right μ N)
  have hb : Antitone (fun i => lap μ i N) := antitone_nat_of_succ_le (fun i => lap_left μ i N)
  rw [total_eq μ (Nat.zero_le N) (Nat.zero_le N), total_eq μ hm hn]
  linarith [ha (Nat.zero_le n), hb (Nat.zero_le m), show lap μ 0 0 = 1 by simp [lap]]

/-- A finite one-sided error certificate valid throughout the order square. -/
theorem lap_error_le (μ ν : ProbabilityMeasure Plane) {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    |lap ν m n - lap μ m n| ≤ deficit μ ν N + lap μ N 0 + lap μ 0 N - lap μ N N := by
  have hs : window m n N ⊆ window 0 0 N := by
    intro p hp
    simp only [window, Finset.mem_product, Finset.mem_Ico] at hp ⊢
    exact ⟨⟨Nat.zero_le _, hp.1.2⟩, ⟨Nat.zero_le _, hp.2.2⟩⟩
  have h (s : Finset (ℕ × ℕ)) (hs' : s ⊆ window 0 0 N) :
      total μ s - total ν s ≤ deficit μ ν N := by
    unfold total deficit
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun _ _ => le_max_left _ (0 : ℝ)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => le_max_right _ _)
  have e (ρ : ProbabilityMeasure Plane) : total ρ (window 0 0 N \ window m n N) =
      total ρ (window 0 0 N) - total ρ (window m n N) := by
    apply eq_sub_of_add_eq
    exact Finset.sum_sdiff hs
  have h₂ := h (window 0 0 N \ window m n N) Finset.sdiff_subset
  rw [e, e] at h₂
  have he := total_eq μ (Nat.zero_le N) (Nat.zero_le N)
  rw [show lap μ 0 0 = 1 by simp [lap]] at he
  rw [abs_le]
  constructor
  · linarith [h _ hs, total_le ν hm hn, total_rest_le μ hm hn]
  · linarith [total_rest_le ν hm hn, total_le μ hm hn]

/--
info: 'RiemannResearch.Analysis.GapLaplace.lap_error_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lap_error_le

end RiemannResearch.Analysis.GapLaplace
