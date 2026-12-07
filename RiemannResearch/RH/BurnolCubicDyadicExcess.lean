import RiemannResearch.RH.BurnolCubicPowerStrip
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Weighted exceedance counts in the cubic stop-loss window

Use the actual Pareto mass of every dyadic amplitude level. This sums the
physical sites exactly and needs only one family of amplitude levels.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

private def siteExcess (N j : ℕ) : ℝ :=
  max (|1 - value N j| - powerWindowStrike N) 0

/-- Pareto mass of sites in the trimmed window above the specified excess. -/
def powerWindowExceedance (N d : ℕ) (t u : ℝ) : ℝ :=
  ∑ j ∈ (powerWindowSites N d t).filter (fun j => u ≤ siteExcess N j), positiveWeight j

/-- Exact weighted version of the level-count lower bound, at any real
nonnegative amplitude. -/
theorem threshold_mass_le_powerWindowExcess (N d : ℕ) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 * powerWindowExceedance N d t u ≤ powerWindowExcess N d t := by
  let S := powerWindowSites N d t
  let T := S.filter (fun j => u ≤ siteExcess N j)
  calc
    u ^ 2 * powerWindowExceedance N d t u = ∑ j ∈ T, positiveWeight j * u ^ 2 := by
      rw [powerWindowExceedance, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ ≤ ∑ j ∈ T, positiveWeight j * (siteExcess N j) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ hu (le_max_right _ _)).mpr (Finset.mem_filter.mp hj).2) (positiveWeight_nonneg j)
    _ ≤ powerWindowExcess N d t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _))

private def dyadicLayers (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, if (2 : ℝ) ^ k ≤ x then (4 : ℝ) ^ k else 0

private theorem layers_full (n : ℕ) {x : ℝ} (h : (2 : ℝ) ^ n ≤ x) :
    1 + 3 * dyadicLayers n x = 4 ^ n := by
  induction n with
  | zero => simp [dyadicLayers]
  | succ n ih =>
    have hs : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := by
      rw [pow_succ]; linarith [show 0 ≤ (2 : ℝ) ^ n by positivity]
    have hn := hs.trans h
    have hh := ih hn
    simp only [dyadicLayers, Finset.sum_range_succ, if_pos hn, pow_succ] at hh ⊢
    linarith

private theorem square_two_pow (n : ℕ) : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
  calc
    ((2 : ℝ) ^ n) ^ 2 = (2 ^ n) * (2 ^ n) := sq _
    _ = (2 * 2 : ℝ) ^ n := (mul_pow _ _ _).symm
    _ = _ := by norm_num

private theorem layers_lower (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    3 * dyadicLayers n x ≤ 4 * x ^ 2 := by
  induction n with
  | zero => simp [dyadicLayers, sq_nonneg]
  | succ n ih =>
    by_cases h : (2 : ℝ) ^ n ≤ x
    · have he := layers_full n h
      have hs := (sq_le_sq₀ (by positivity : 0 ≤ (2 : ℝ) ^ n) hx).mpr h
      rw [square_two_pow] at hs
      simp only [dyadicLayers, Finset.sum_range_succ, if_pos h] at he ⊢
      linarith
    · simpa only [dyadicLayers, Finset.sum_range_succ, if_neg h, add_zero] using ih

private theorem layers_upper (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ (2 : ℝ) ^ n) :
    x ^ 2 ≤ 1 + 3 * dyadicLayers n x := by
  induction n with
  | zero =>
    simp only [pow_zero] at h
    simpa [dyadicLayers] using (sq_le_sq₀ hx zero_le_one).mpr h
  | succ n ih =>
    by_cases hn : (2 : ℝ) ^ n ≤ x
    · have he := layers_full n hn
      have hs := (sq_le_sq₀ hx (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1))).mpr h
      rw [square_two_pow, pow_succ (4 : ℝ) n] at hs
      simp only [dyadicLayers, Finset.sum_range_succ, if_pos hn] at he ⊢
      linarith
    · simpa only [dyadicLayers, Finset.sum_range_succ, if_neg hn, add_zero]
        using ih (le_of_not_ge hn)

private theorem sum_weight_layers (N d n : ℕ) (t : ℝ) :
    (∑ j ∈ powerWindowSites N d t, positiveWeight j * dyadicLayers n (siteExcess N j)) =
      ∑ k ∈ Finset.range n, (4 : ℝ) ^ k * powerWindowExceedance N d t (2 ^ k) := by
  simp only [dyadicLayers, powerWindowExceedance, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

private theorem window_mass_le (N d : ℕ) (t : ℝ) :
    (∑ j ∈ powerWindowSites N d t, positiveWeight j) ≤ 1 / ((N : ℝ) + 1) := by
  let b := subpowerWindowEnd N (powerWindowDivisor N t)
  have hs : powerWindowSites N d t ⊆ Finset.Ico (N + 1) b := Finset.filter_subset _ _
  have hc := Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => positiveWeight_nonneg j)
  have hb : N + 1 ≤ b := le_max_left _ _
  rw [positiveWeight_interval (N + 1) b (Nat.succ_pos _) hb] at hc
  push_cast at hc
  exact hc.trans (sub_le_self _ (by positivity))

/-- Two-sided estimate from all the weighted dyadic exceedance counts.
The contribution below the first level costs at most the physical mass.
It applies at every cutoff, including an empty window. -/
theorem powerWindow_dyadic_exceedance_bounds {N : ℕ} (hN : 0 < N) (d n : ℕ) (t : ℝ)
    (hn : 4 * (N : ℝ) ≤ (2 : ℝ) ^ n) :
    let A := ∑ k ∈ Finset.range n, (4 : ℝ) ^ k * powerWindowExceedance N d t (2 ^ k)
    3 * A ≤ 4 * powerWindowExcess N d t ∧
      powerWindowExcess N d t ≤ 1 / ((N : ℝ) + 1) + 3 * A := by
  dsimp only
  rw [← sum_weight_layers]
  let S := powerWindowSites N d t
  have hlo (j : ℕ) := mul_le_mul_of_nonneg_left
    (layers_lower n (le_max_right (|1 - value N j| - powerWindowStrike N) 0)) (positiveWeight_nonneg j)
  have hup (j : ℕ) : siteExcess N j ≤ (2 : ℝ) ^ n := by
    apply le_trans _ hn
    exact max_le ((sub_le_self _ (Nat.cast_nonneg _)).trans (defect_bound hN j)) (by positivity)
  have hhi (j : ℕ) := mul_le_mul_of_nonneg_left
    (layers_upper n (le_max_right _ _) (hup j)) (positiveWeight_nonneg j)
  have hl := Finset.sum_le_sum (s := S) (fun j _ => hlo j)
  have hu := Finset.sum_le_sum (s := S) (fun j _ => hhi j)
  change 3 * (∑ j ∈ S, positiveWeight j * dyadicLayers n (siteExcess N j)) ≤
    4 * (∑ j ∈ S, positiveWeight j * (siteExcess N j) ^ 2) ∧
    (∑ j ∈ S, positiveWeight j * (siteExcess N j) ^ 2) ≤ _ +
      3 * (∑ j ∈ S, positiveWeight j * dyadicLayers n (siteExcess N j))
  constructor
  · simpa only [Finset.mul_sum, mul_left_comm, siteExcess] using hl
  · have hh : (∑ j ∈ S, positiveWeight j * (siteExcess N j) ^ 2) ≤
        (∑ j ∈ S, positiveWeight j) +
        3 * (∑ j ∈ S, positiveWeight j * dyadicLayers n (siteExcess N j)) := by
      simpa only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add, mul_one, mul_left_comm,
        siteExcess] using hu
    exact hh.trans (add_le_add (window_mass_le N d t) le_rfl)

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.powerWindow_dyadic_exceedance_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms powerWindow_dyadic_exceedance_bounds
end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
