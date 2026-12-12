/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotLocalPairs
import RiemannResearch.Analysis.AdjacentIntervalEnergy

/-!
# Fixed shifts in the positive moving mean square

Source: the moving energy problem. The entire range of bounded additive
shifts is paid for by the proved coefficient energy. Constants here are
allowed to depend on the fixed cutoff H, never on T or the moving strike.
-/
noncomputable section
open Filter
namespace RiemannResearch.Analysis.AdjacentInterval

theorem kernel_abs (x : ℝ) : |kernel x| ≤ 2 := by
  have h (u : ℝ) : 0 ≤ tent u ∧ tent u ≤ 1 :=
    ⟨le_max_right _ _, max_le (sub_le_self _ (abs_nonneg _)) zero_le_one⟩
  unfold kernel
  obtain ⟨ha,hb⟩ := h x
  obtain ⟨hc,hd⟩ := h (x-1)
  obtain ⟨he,hf⟩ := h (x+1)
  rw [abs_le]
  constructor <;> linarith

def beyond (H : ℕ) (S : Finset ℕ) (q c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ ((S.erase i).filter (fun j => |q i - q j| < 2)).filter
    (fun j => i + H < j ∨ j + H < i), c i * c j * kernel (q i - q j)

private def closeCost (H : ℕ) (c : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j ≤ i + H ∧ i ≤ j + H then c i ^ 2 else 0

private theorem closeCost_le (H : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) :
    (∑ j ∈ S, closeCost H c i j) ≤ (2 * H + 1 : ℝ) * c i ^ 2 := by
  have h : S.filter (fun j => j ≤ i + H ∧ i ≤ j + H) ⊆ Finset.Icc (i-H) (i+H) := by
    intro j hj
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,h₁⟩
  have hc := Finset.card_le_card h
  rw [Nat.card_Icc] at hc
  have hb : (S.filter (fun j => j ≤ i+H ∧ i ≤ j+H)).card ≤ 2*H+1 := by omega
  unfold closeCost
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (sq_nonneg _)

theorem bounded_shifts (H : ℕ) (S : Finset ℕ) (q c : ℕ → ℝ) :
    |localPairs S q c - beyond H S q c| ≤
      2 * (2 * H + 1 : ℝ) * ∑ i ∈ S, c i ^ 2 := by
  let D := closeCost H c
  have h0 (i j : ℕ) : 0 ≤ D i j := by unfold D closeCost; split_ifs <;> positivity
  have h (i j : ℕ) :
      |c i * c j * kernel (q i - q j) -
        (if i + H < j ∨ j + H < i then c i * c j * kernel (q i - q j) else 0)| ≤
        D i j + D j i := by
    split_ifs with h
    · rw [sub_self, abs_zero]
      exact add_nonneg (h0 i j) (h0 j i)
    · unfold D closeCost
      rw [if_pos (by omega : j ≤ i + H ∧ i ≤ j + H),
        if_pos (by omega : i ≤ j + H ∧ j ≤ i + H), sub_zero, abs_mul, abs_mul]
      apply (mul_le_mul_of_nonneg_left (kernel_abs _) (by positivity)).trans
      linarith only [sq_nonneg (|c i| - |c j|),sq_abs (c i),sq_abs (c j)]
  have hd : (∑ i ∈ S, ∑ j ∈ S, D i j) ≤ (2 * H + 1 : ℝ) * ∑ i ∈ S, c i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => closeCost_le H S c i
  have ht : (∑ i ∈ S, ∑ j ∈ S, (D i j + D j i)) ≤
      2 * (2 * H + 1 : ℝ) * ∑ i ∈ S, c i ^ 2 := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := S) (t := S) (f := fun i j => D j i)]
    linarith only [hd]
  unfold localPairs beyond
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans ht)
  intro i _
  rw [Finset.sum_filter (s := (S.erase i).filter (fun j => |q i - q j| < 2)),
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun j _ => h i j)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
    (fun j _ _ => add_nonneg (h0 i j) (h0 j i))

end RiemannResearch.Analysis.AdjacentInterval

namespace RiemannResearch.Analysis.ConreyBaluyot
open AdjacentInterval ActualZeroOrdinate

def movingBeyond (H : ℕ) (T : ℝ) (k : ℕ) : ℝ :=
  beyond H (highIndices T k) (scaledLog T) (highCoeff T k)

theorem moving_bounded_shifts {B : ℝ} (hB : 0 < B) (H : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingLocalPairs T k - movingBeyond H T k| ≤
        (2 * (2 * H + 1 : ℝ) * (8 * Real.exp 2 + 8)) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [highCoeff_diagonal hB] with T h
  intro k hk hb
  exact (bounded_shifts H _ _ _).trans ((mul_le_mul_of_nonneg_left
    (h k hk hb) (by positivity : 0 ≤ 2 * (2 * H + 1 : ℝ))).trans_eq (mul_assoc _ _ _).symm)

/-- Open arithmetic input. Only ordered pairs of distance strictly above
H survive. All shifts are strictly less than 16 times the mollifier length. -/
def MovingBeyondUpper (B : ℝ) (H : ℕ) : Prop :=
  ∃ K U : ℝ, 0 ≤ K ∧ ∀ T : ℝ, U ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingBeyond H T k ≤ K * Real.exp (-2 * (k : ℝ))

theorem moving_local_iff_beyond {B : ℝ} (hB : 0 < B) (H : ℕ) :
    MovingLocalPairsUpper B ↔ MovingBeyondUpper B H := by
  let D := 2 * (2 * H + 1 : ℝ) * (8 * Real.exp 2 + 8)
  have hp : 0 ≤ D := by unfold D; positivity
  obtain ⟨V,hV⟩ := eventually_atTop.mp (moving_bounded_shifts hB H)
  constructor
  · rintro ⟨K,U,hK,hh⟩
    refine ⟨K+D,max U V,add_nonneg hK hp,?_⟩
    intro T ht hd k hk hb
    have h := (abs_le.mp (hV T ((le_max_right _ _).trans ht) k hk hb)).1
    unfold D
    linarith only [h,hh T ((le_max_left _ _).trans ht) hd k hk hb]
  · rintro ⟨K,U,hK,hh⟩
    refine ⟨K+D,max U V,add_nonneg hK hp,?_⟩
    intro T ht hd k hk hb
    have h := (abs_le.mp (hV T ((le_max_right _ _).trans ht) k hk hb)).2
    unfold D
    linarith only [h,hh T ((le_max_left _ _).trans ht) hd k hk hb]

theorem MovingBeyondUpper.energy {B : ℝ} (hB : 0 < B) {H : ℕ} (h : MovingBeyondUpper B H) :
    MovingEnergyUpper B :=
  ((moving_local_iff_beyond hB H).mpr h).energy hB

theorem moving_energy_three_sevenths_of_beyond {H : ℕ} (h : MovingBeyondUpper (3 / 7) H) :
    MovingEnergyUpper (3 / 7) := h.energy (by norm_num)

theorem moving_energy_75_14_of_beyond {H : ℕ} (h : MovingBeyondUpper (75 / 14) H) :
    MovingEnergyUpper (75 / 14) := h.energy (by norm_num)

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.moving_bounded_shifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_bounded_shifts

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.moving_local_iff_beyond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_local_iff_beyond

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.moving_energy_three_sevenths_of_beyond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_energy_three_sevenths_of_beyond

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.moving_energy_75_14_of_beyond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_energy_75_14_of_beyond

end RiemannResearch.Analysis.ConreyBaluyot
