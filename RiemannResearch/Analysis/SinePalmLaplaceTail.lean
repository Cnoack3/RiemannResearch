/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SinePalmLaplaceTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The high-order corner of the sine-Palm comparison table

Source: the Compact Orbit integrated discrepancy problem. The model's
eighth-order repulsion bounds the *sum* of all one-sided shortfalls with
both Laplace indices at least n. This is uniform over heights. It uses no
repulsion estimate on zeta zeros.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace
open SinePalmJointGap

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The rectangular tail telescopes, with both outer boundary terms
retained. This formula also applies when either coordinate has an atom at zero. -/
theorem mass_rectangle (μ : ProbabilityMeasure Plane) (n a b : ℕ) :
    ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, mass μ (n + i) (n + j) ≤ lap μ n n := by
  have h (i : ℕ) : ∑ j ∈ Finset.range b, mass μ i (n + j) =
      (lap μ i n - lap μ i (n + b)) - (lap μ (i + 1) n - lap μ (i + 1) (n + b)) := by
    have t := Finset.sum_range_sub
      (fun j => lap μ i (n + j) - lap μ (i + 1) (n + j)) b
    have he : (∑ j ∈ Finset.range b, mass μ i (n + j)) =
        -∑ j ∈ Finset.range b,
          ((lap μ i (n + (j + 1)) - lap μ (i + 1) (n + (j + 1))) -
            (lap μ i (n + j) - lap μ (i + 1) (n + j))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mass_eq, Nat.add_assoc]
      ring
    rw [he, t]
    ring
  simp_rw [h]
  have t := Finset.sum_range_sub (fun i => lap μ (n + i) n - lap μ (n + i) (n + b)) a
  have ht : Antitone (lap μ (n + a)) := antitone_nat_of_succ_le (lap_right μ _)
  have hb := ht (Nat.le_add_right n b)
  simp only [← Nat.add_assoc, Nat.add_zero] at t
  rw [Finset.sum_sub_distrib] at t ⊢
  linarith [lap_nonneg μ n (n + b)]

/-- One step of the Laplace bound, splitting at the square of side s.
Outside that square at least one coordinate gives the exponential saving. -/
theorem lap_split {μ : ProbabilityMeasure Plane} (n k : ℕ) (s : ℝ) :
    lap μ (n + k) (n + k) ≤ (μ : Measure Plane).real {x | x 0 ≤ s ∧ x 1 ≤ s} +
      Real.exp (-(k : ℝ) * s) * lap μ n n := by
  let A : Set Plane := {x | x 0 ≤ s ∧ x 1 ≤ s}
  have hm : MeasurableSet A := by unfold A; measurability
  have hu (y : ℝ) (l : ℕ) : 0 ≤ decay y ^ l := pow_nonneg (decay_pos _).le _
  have hstep (y : ℝ) (hy : s < y) : decay y ^ k ≤ Real.exp (-(k : ℝ) * s) := by
    rw [decay, ← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hy.le.trans (le_max_left _ _)) (by positivity))
  erw [← integral_indicator_one hm, lap, lap, ← integral_const_mul,
    ← integral_add ((integrable_const (1 : ℝ)).indicator hm)
      ((lap_integrable μ n n).const_mul _)]
  apply integral_mono (lap_integrable μ _ _) (((integrable_const (1 : ℝ)).indicator hm).add
    ((lap_integrable μ n n).const_mul _))
  intro x
  simp only [Set.indicator_apply, Pi.one_apply, Pi.add_apply]
  split_ifs with hx
  · exact le_add_of_le_of_nonneg ((mul_le_of_le_one_right (hu _ _) (decay_pow_le _ _)).trans
      (decay_pow_le _ _)) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hu _ _) (hu _ _)))
  · rw [zero_add, pow_add, pow_add, mul_mul_mul_comm, mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hu _ _) (hu _ _))
    by_cases h : s < x 0
    · exact (mul_le_of_le_one_right (hu _ _) (decay_pow_le _ _)).trans (hstep _ h)
    · have h' : s < x 1 := lt_of_not_ge fun h' => hx ⟨le_of_not_gt h, h'⟩
      exact (mul_le_of_le_one_left (hu _ _) (decay_pow_le _ _)).trans (hstep _ h')

private theorem exp_saving {r : ℝ} (hr : 16 ≤ r) :
    Real.exp (-r) * 3 ^ 8 ≤ 1 / 2 := by
  have h : 2 * 3 ^ 8 ≤ Real.exp r := by
    calc
      (2 : ℝ) * 3 ^ 8 ≤ 2 ^ 16 := by norm_num
      _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp r := Real.exp_le_exp.mpr hr
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

/-- A uniform, log-free eighth-power estimate. Halving the order after
removing a square of side 32/n contracts the rescaled residual by at least half. -/
theorem palm_lap_eighth {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ 8 * lap (palm Q) n n ≤ C := by
  let A := 31 * Real.pi ^ 6 / 16200 + 1
  have ha : 0 < A := by unfold A; positivity
  have ht : Tendsto (fun n : ℕ => (32 : ℝ) / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    change 0 < (32 : ℝ) / n
    exact div_pos (by norm_num) (by exact_mod_cast hn)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((jointGapCDF_equal_threshold_constant.comp ht).eventually
    (gt_mem_nhds (show 31 * Real.pi ^ 6 / 16200 < A by unfold A; linarith)))
  let C : ℝ := 2 * (((N : ℝ) + 2) ^ 8 + A * 32 ^ 8)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N + 2
    · have h1 : lap (palm Q) n n ≤ 1 := by
        have hl : Antitone (fun j => lap (palm Q) j n) :=
          antitone_nat_of_succ_le (fun j => lap_left _ j n)
        have hr : Antitone (lap (palm Q) 0) := antitone_nat_of_succ_le (lap_right _ 0)
        exact ((hl (Nat.zero_le n)).trans (hr (Nat.zero_le n))).trans (by simp [lap])
      have hp : (n : ℝ) ^ 8 ≤ ((N : ℝ) + 2) ^ 8 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn.le) _
      refine (mul_le_of_le_one_right (by positivity) h1).trans (hp.trans ?_)
      dsimp [C]
      linarith [show 0 ≤ ((N : ℝ) + 2) ^ 8 by positivity]
    let m := n / 2
    let k := n - m
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs : 0 < (32 : ℝ) / n := by positivity
    have hd : jointGapCDF (32 / n) (32 / n) ≤ A * (32 / n) ^ 8 := by
      apply le_of_lt
      apply (div_lt_iff₀ (pow_pos hs 8)).mp
      exact hN n (by omega)
    have he : 16 ≤ (k : ℝ) * (32 / n) := by
      rw [← mul_div_assoc, le_div_iff₀ hn0]
      linarith [show (n : ℝ) ≤ 2 * k by exact_mod_cast (show n ≤ 2 * k by dsimp [k, m]; omega)]
    have hsmall : (n : ℝ) ^ 8 * jointGapCDF (32 / n) (32 / n) ≤ C / 2 := by
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
      rw [show (n : ℝ) ^ 8 * (A * (32 / n) ^ 8) = A * 32 ^ 8 by field_simp]
      dsimp [C]
      linarith [show 0 ≤ ((N : ℝ) + 2) ^ 8 by positivity]
    have hlarge : (n : ℝ) ^ 8 * (Real.exp (-(k : ℝ) * (32 / n)) * lap (palm Q) m m) ≤ C / 2 := by
      have hl := lap_nonneg (palm Q) m m
      have hm := ih m (by dsimp [m]; omega)
      have hnm : (n : ℝ) ≤ 3 * m := by exact_mod_cast (show n ≤ 3 * m by dsimp [m]; omega)
      rw [neg_mul]
      calc
        _ ≤ (3 * (m : ℝ)) ^ 8 * (Real.exp (-(k * (32 / (n : ℝ)))) * lap (palm Q) m m) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnm _) (by positivity)
        _ = (Real.exp (-((k : ℝ) * (32 / n))) * 3 ^ 8) * ((m : ℝ) ^ 8 * lap (palm Q) m m) :=
          by ring
        _ ≤ 1 / 2 * C := mul_le_mul (exp_saving he) hm (by positivity) (by norm_num)
        _ = _ := by ring
    have hsplit := lap_split (μ := palm Q) m k (32 / n)
    rw [show m + k = n by dsimp [k, m]; omega, palm_square hQ hs.le] at hsplit
    exact (mul_le_mul_of_nonneg_left hsplit (pow_nonneg hn0.le 8)).trans
      (by rw [mul_add]; linarith)

/-- Sum of the positive parts of all shortfalls on any high-order rectangle.
The bound holds simultaneously for every height and both side lengths. -/
theorem gapTest_corner_deficit {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (n a b : ℕ),
      (n : ℝ) ^ 8 * (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        max (mass (palm Q) (n + i) (n + j) - gapTest T (n + i) (n + j)) 0) ≤ C := by
  obtain ⟨C, hC, h⟩ := palm_lap_eighth hQ
  refine ⟨C, hC, fun T n a b => ?_⟩
  refine le_trans ?_ (h n)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mass_rectangle (palm Q) n a b)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply max_le
  · exact sub_le_self _ (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => cell_nonneg _ _ _))
  · exact integral_nonneg (cell_nonneg _ _)

/--
info: 'RiemannResearch.Analysis.GapLaplace.gapTest_corner_deficit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gapTest_corner_deficit

end RiemannResearch.Analysis.GapLaplace
