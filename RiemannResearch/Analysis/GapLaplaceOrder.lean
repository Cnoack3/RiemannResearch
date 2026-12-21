/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A one-sided comparison of mixed Laplace differences

Source: the Compact Orbit question on neighboring gaps. For a positive gap x,
the weights exp(-i x) (1 - exp(-x)) sum to one. Thus lower bounds alone
can pin down a two-variable transform. We allow the competing probability
to charge either axis. Only the reference law needs strictly positive gaps.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A decreasing first difference that cannot stay negative. -/
private theorem first_diff {D B : ℕ → ℕ → ℝ}
    (hd : ∀ i j, D i (j + 1) - D (i + 1) (j + 1) ≤ D i j - D (i + 1) j)
    (hb : ∀ i j, -B i j ≤ D i j - D (i + 1) j)
    (ht : ∀ i, Tendsto (B i) atTop (𝓝 0)) (i j : ℕ) :
    D (i + 1) j ≤ D i j := by
  have ha : Antitone (fun k => D i k - D (i + 1) k) := antitone_nat_of_succ_le (hd i)
  have h : -(0 : ℝ) ≤ D i j - D (i + 1) j := by
    apply le_of_tendsto (ht i).neg
    filter_upwards [eventually_ge_atTop j] with k hk
    exact (hb i k).trans (ha hk)
  linarith

/-- Discrete maximum principle. The lower bounds on the two edge
differences and the array may come from the *reference* moments alone. -/
theorem mixed_order {D B : ℕ → ℕ → ℝ} (h₀ : D 0 0 = 0)
    (hd : ∀ i j, 0 ≤ D i j - D (i + 1) j - D i (j + 1) + D (i + 1) (j + 1))
    (hb : ∀ i j, -B i j ≤ D i j ∧ -B i j ≤ D i j - D (i + 1) j ∧
      -B i j ≤ D i j - D i (j + 1))
    (hr : ∀ i, Tendsto (B i) atTop (𝓝 0))
    (hc : ∀ j, Tendsto (fun i => B i j) atTop (𝓝 0)) (i j : ℕ) : D i j = 0 := by
  have h₁ (n : ℕ) : Antitone (fun k => D k n) :=
    antitone_nat_of_succ_le fun k => first_diff (D := D)
      (fun a b => by linarith [hd a b]) (fun a b => (hb a b).2.1) hr k n
  have h₂ (n : ℕ) : Antitone (D n) :=
    antitone_nat_of_succ_le fun k => first_diff (D := fun a b => D b a)
      (B := fun a b => B b a) (fun a b => by linarith [hd b a])
      (fun a b => (hb b a).2.2) hc k n
  apply le_antisymm
  · exact ((h₁ j (Nat.zero_le i)).trans (h₂ 0 (Nat.zero_le j))).trans h₀.le
  · rw [← neg_zero]
    apply le_of_tendsto (hr i).neg
    filter_upwards [eventually_ge_atTop j] with k hk
    exact (hb i k).1.trans (h₂ i hk)

/-- The exponential coordinates, clipped continuously outside the gap quadrant. -/
def decay (x : ℝ) : ℝ := Real.exp (-max x 0)

theorem decay_pos (x : ℝ) : 0 < decay x := Real.exp_pos _

theorem decay_le (x : ℝ) : decay x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))

theorem decay_lt {x : ℝ} (h : 0 < x) : decay x < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (lt_max_of_lt_left h))

@[fun_prop] theorem continuous_decay : Continuous decay := by unfold decay; fun_prop

/-- The lattice Laplace transform on the nonnegative quadrant. -/
def lap (μ : ProbabilityMeasure Plane) (i j : ℕ) : ℝ :=
  ∫ x, decay (x 0) ^ i * decay (x 1) ^ j ∂(μ : Measure Plane)

/-- Product of the two geometric masses. -/
def cell (i j : ℕ) (x : Plane) : ℝ :=
  decay (x 0) ^ i * (1 - decay (x 0)) * (decay (x 1) ^ j * (1 - decay (x 1)))

@[fun_prop] theorem continuous_cell (i j : ℕ) : Continuous (cell i j) := by
  unfold cell
  fun_prop

theorem cell_nonneg (i j : ℕ) (x : Plane) : 0 ≤ cell i j x :=
  mul_nonneg (mul_nonneg (pow_nonneg (decay_pos _).le _) (sub_nonneg.mpr (decay_le _)))
    (mul_nonneg (pow_nonneg (decay_pos _).le _) (sub_nonneg.mpr (decay_le _)))

theorem decay_pow_le (x : ℝ) (i : ℕ) : decay x ^ i ≤ 1 :=
  pow_le_one₀ (decay_pos _).le (decay_le _)

theorem cell_le (i j : ℕ) (x : Plane) : cell i j x ≤ 1 := by
  have h (y : ℝ) (n : ℕ) : decay y ^ n * (1 - decay y) ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg (decay_pos y).le _)
      (sub_le_self _ (decay_pos y).le)).trans (decay_pow_le y n)
  exact (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg (decay_pos _).le _) (sub_nonneg.mpr (decay_le _)))
    (h _ _)).trans (h _ _)

def mass (μ : ProbabilityMeasure Plane) (i j : ℕ) : ℝ :=
  ∫ x, cell i j x ∂(μ : Measure Plane)

theorem lap_integrable (μ : ProbabilityMeasure Plane) (i j : ℕ) :
    Integrable (fun x : Plane => decay (x 0) ^ i * decay (x 1) ^ j) (μ : Measure Plane) := by
  refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (decay_pos _).le _)
    (pow_nonneg (decay_pos _).le _))]
  exact (mul_le_of_le_one_right (pow_nonneg (decay_pos _).le _)
    (decay_pow_le _ _)).trans (decay_pow_le _ _)

theorem mass_eq (μ : ProbabilityMeasure Plane) (i j : ℕ) :
    mass μ i j = lap μ i j - lap μ (i + 1) j - lap μ i (j + 1) + lap μ (i + 1) (j + 1) := by
  unfold mass lap
  have h := lap_integrable μ
  erw [← integral_sub (h i j) (h (i + 1) j),
    ← integral_sub ((h i j).sub (h (i + 1) j)) (h i (j + 1)),
    ← integral_add (((h i j).sub (h (i + 1) j)).sub (h i (j + 1))) (h (i + 1) (j + 1))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [cell, pow_succ, Pi.sub_apply]
  ring

theorem lap_nonneg (μ : ProbabilityMeasure Plane) (i j : ℕ) : 0 ≤ lap μ i j :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg (decay_pos _).le _)
    (pow_nonneg (decay_pos _).le _)

theorem lap_left (μ : ProbabilityMeasure Plane) (i j : ℕ) : lap μ (i + 1) j ≤ lap μ i j := by
  apply integral_mono (lap_integrable μ _ _) (lap_integrable μ _ _)
  intro x
  simp only [pow_succ]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg (decay_pos _).le _)
    (decay_le _)) (pow_nonneg (decay_pos _).le _)

theorem lap_right (μ : ProbabilityMeasure Plane) (i j : ℕ) : lap μ i (j + 1) ≤ lap μ i j := by
  apply integral_mono (lap_integrable μ _ _) (lap_integrable μ _ _)
  intro x
  simp only [pow_succ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg (decay_pos _).le _)
    (decay_le _)) (pow_nonneg (decay_pos _).le _)

def PositivePair (μ : ProbabilityMeasure Plane) : Prop :=
  ∀ᵐ x ∂(μ : Measure Plane), 0 < x 0 ∧ 0 < x 1

theorem lap_eq_of_mass_le {μ ν : ProbabilityMeasure Plane} (hp : PositivePair μ)
    (h : ∀ i j, mass μ i j ≤ mass ν i j) (i j : ℕ) : lap ν i j = lap μ i j := by
  have bound (a b : ℕ) (x : Plane) : ‖decay (x 0) ^ a * decay (x 1) ^ b‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (decay_pos _).le _)
      (pow_nonneg (decay_pos _).le _))]
    exact (mul_le_of_le_one_right (pow_nonneg (decay_pos _).le _)
      (decay_pow_le _ _)).trans (decay_pow_le _ _)
  apply sub_eq_zero.mp
  apply mixed_order (D := fun a b => lap ν a b - lap μ a b) (B := lap μ) _ _ _ _ _ i j
  · simp [lap]
  · intro a b
    have hh := h a b
    rw [mass_eq, mass_eq] at hh
    linarith
  · intro a b
    exact ⟨by linarith [lap_nonneg ν a b],
      by linarith [lap_left ν a b, lap_nonneg μ (a + 1) b],
      by linarith [lap_right ν a b, lap_nonneg μ a (b + 1)]⟩
  · intro a
    unfold lap
    rw [← integral_zero Plane ℝ (μ := (μ : Measure Plane))]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (lap_integrable μ a n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (bound a n)) ?_
    filter_upwards [hp] with x hx
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (decay_pos _).le
      (decay_lt hx.2)).const_mul (decay (x 0) ^ a)
  · intro b
    unfold lap
    rw [← integral_zero Plane ℝ (μ := (μ : Measure Plane))]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (lap_integrable μ n b).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (fun x => bound n b x)) ?_
    filter_upwards [hp] with x hx
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (decay_pos _).le
      (decay_lt hx.1)).mul_const (decay (x 1) ^ b)

end RiemannResearch.Analysis.GapLaplace
