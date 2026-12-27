import RiemannResearch.Analysis.PrimeShiftBoundarySlope
import RiemannResearch.Analysis.PrimeShiftTupleOccupancy
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftTupleDyadic
import RiemannResearch.Analysis.PrimeShiftTupleAbel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Stability under signed errors in the recovered counts

Source: user-provided comparison with the two-band recovery manuscript.
The transfer statement exposes its count error hypothesis. The width-two
application obtains its error from the actual reversible recovery theorem.
-/
noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

theorem bit_range (j : ℕ) : 0 ≤ bit j ∧ bit j ≤ 1 := by
  unfold bit
  split <;> norm_num

theorem square_bit_le (j : ℕ) : |square j - bit j| ≤ 2 * |boundedMass j - bit j| := by
  have he : square j - bit j = boundedMass j - bit j - leakage j := by
    unfold square leakage
    ring
  rw [he]
  have h := leak_le j
  have g := abs_sub_le (boundedMass j - bit j) 0 (leakage j)
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg h.1] at g
  exact g.trans (by linarith only [h.2])

theorem square_all_radii (rh : RiemannHypothesis) (R : ℝ) :
    Summable (fun j : ℕ => (square j - bit j) * R ^ j) := by
  apply Summable.of_norm_bounded ((all_radii rh R).norm.mul_left 2)
  intro j
  simp only [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (square_bit_le j) (abs_nonneg _)

theorem error_moment (rh : RiemannHypothesis) :
    Summable (slopeMoment (fun j => square j - bit j)) := by
  have hp := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  apply Summable.of_norm_bounded ((square_all_radii rh 2).norm.mul_right (Real.log 2))
  intro j
  have hj : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  simp only [slopeMoment,speed,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,
    abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ j),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (abs_nonneg _)) hp

theorem response_series {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    HasSum (fun j => a j * rate s j) ((abel a s - abel a (2*s)) / s) := by
  have h := ((damped_summable ha hs).hasSum.sub
    (damped_summable ha (show 0 < 2*s by positivity)).hasSum).div_const s
  have he : (fun j => a j * rate s j) =
      (fun j => (a j * radius s ^ j - a j * radius (2*s) ^ j) / s) := by
    funext j
    rw [rate,radius_double,← pow_mul,Nat.mul_comm 2 j,pow_mul]
    ring
  rw [he]
  exact h

theorem signed_transfer {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (h : Summable (slopeMoment (fun j => square j - a j))) :
    Tendsto (fun s => slope s - (abel a s - abel a (2*s)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' j, (square j - a j) * speed j)) := by
  apply (moment_limit h).congr'
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hp] with s hs
  have ht := (slope_series hs).sub (response_series ha hs)
  unfold responseSlope
  simpa only [sub_mul] using ht.tsum_eq

theorem occupancy_transfer (rh : RiemannHypothesis) :
    Tendsto (fun s => slope s - (abel bit s - abel bit (2*s)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' j, (square j - bit j) * speed j)) :=
  signed_transfer bit_range (error_moment rh)

def clip (x : ℝ) := min 1 (max 0 x)

def clipped (Q : ℕ → ℝ) (j : ℕ) := clip (Q j) ^ 2

theorem clip_range (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clipped_range (Q : ℕ → ℝ) (j : ℕ) : 0 ≤ clipped Q j ∧ clipped Q j ≤ 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (clip_range _).1 (clip_range _).2⟩

theorem clipped_error (Q : ℕ → ℝ) (j : ℕ) :
    |bit j - clipped Q j| ≤ 2 * |Q j - delta j| := by
  obtain ⟨ha,hb⟩ := clip_range (Q j)
  have h1 := le_abs_self (Q j - delta j)
  have h2 := neg_le_abs (Q j - delta j)
  have h3 := abs_nonneg (Q j - delta j)
  by_cases hd : 0 < delta j
  · have hl : (1 : ℝ) ≤ delta j := by exact_mod_cast (Nat.succ_le_of_lt hd)
    have hx : 1 - clip (Q j) ≤ |Q j - delta j| := by
      have hk : 1 - |Q j - delta j| ≤ clip (Q j) :=
        le_min (by linarith) (le_max_of_le_right (by linarith))
      linarith
    rw [bit,if_pos hd,clipped,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ ha hb))]
    nlinarith only [hx,sq_nonneg (1 - clip (Q j))]
  · have he := Nat.eq_zero_of_not_pos hd
    have hx : clip (Q j) ≤ |Q j - delta j| := by
      apply le_trans (min_le_right _ _)
      apply max_le h3
      simpa [he] using h1
    rw [bit,if_neg hd,clipped,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hx,h3,mul_nonneg ha (sub_nonneg.mpr hb)]

theorem clipped_transfer (rh : RiemannHypothesis) {Q : ℕ → ℝ}
    (hq : Summable (fun j => |Q j - delta j| * speed j)) :
    Tendsto (fun s => slope s - (abel (clipped Q) s - abel (clipped Q) (2*s)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' j, (square j - clipped Q j) * speed j)) := by
  have h : Summable (slopeMoment (fun j => bit j - clipped Q j)) := by
    apply Summable.of_norm_bounded (hq.mul_left 2)
    intro j
    rw [slopeMoment,Real.norm_eq_abs,abs_mul,abs_of_nonneg (speed_nonneg j),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (clipped_error Q j) (speed_nonneg j)
  apply signed_transfer (clipped_range Q)
  convert (error_moment rh).add h using 1
  funext j
  simp only [slopeMoment]
  ring

theorem index_growth (j : ℕ) : (j : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ j := by
  have h : 1 + (j : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [ih,Nat.cast_nonneg (α := ℝ) j]
  linarith only [h]

/-- Includes the O(X⁻³) paper estimate on X = 2^j and permits O(X⁻¹). -/
theorem geometric_transfer (rh : RiemannHypothesis) {Q : ℕ → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (hq : ∀ᶠ j : ℕ in atTop, |Q j - delta j| ≤ A * (1 / 2 : ℝ) ^ j) :
    Tendsto (fun s => slope s - (abel (clipped Q) s - abel (clipped Q) (2*s)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' j, (square j - clipped Q j) * speed j)) := by
  apply clipped_transfer rh
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 : ℝ) / 4 < 1)
  apply Summable.of_norm_bounded_eventually (hg.mul_left (A * 2 * Real.log 2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hq] with j hj
  have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (speed_nonneg _))]
  refine (mul_le_mul hj (mul_le_mul_of_nonneg_right (index_growth j) hl)
    (speed_nonneg j) (by positivity)).trans ?_
  rw [show (3 / 4 : ℝ) = (1 / 2) * (3 / 2) by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem mass_transfer (rh : RiemannHypothesis) :
    Tendsto (fun s => slope s - (abel (clipped mass) s - abel (clipped mass) (2*s)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' j, (square j - clipped mass j) * speed j)) := by
  apply geometric_transfer rh (by norm_num : (0 : ℝ) ≤ 1/4)
  filter_upwards [dyadic_mass rh] with j h
  refine h.1.trans ?_
  rw [div_pow,one_pow]
  exact le_of_eq (by field_simp)

/-- The error power series converges absolutely at every complex argument. -/
theorem entire_error (rh : RiemannHypothesis) (z : ℂ) :
    Summable (fun j : ℕ => ((square j - bit j : ℝ) : ℂ) * z ^ j) := by
  apply Summable.of_norm_bounded (square_all_radii rh ‖z‖).norm
  intro j
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm, le_refl]

theorem square_summable_iff (rh : RiemannHypothesis) :
    Summable square ↔ ¬ ∀ N : ℕ, ∃ p > N, Twin p := by
  rw [← divergence_iff rh, ← energy_iff rh, abel_iff square_range, not_not]

/-- Convergence on the whole complex plane is already equivalent to convergence
at 1 for these coefficients. This does not assert that either occurs. -/
theorem entire_series_iff (rh : RiemannHypothesis) :
    (∀ z : ℂ, Summable (fun j : ℕ => (square j : ℂ) * z ^ j)) ↔
      ¬ ∀ N : ℕ, ∃ p > N, Twin p := by
  constructor
  · intro h
    apply (square_summable_iff rh).mp
    apply Summable.of_nonneg_of_le (fun j => (square_range j).1) _ (h 1).norm
    intro j
    simp only [one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (square_range j).1,le_refl]
  · intro hf z
    apply Summable.of_norm_bounded_eventually (entire_error rh z).norm
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [finite_delta hf] with j hj
    simp [bit,hj]

/-- Finiteness alone would give positive samples on the entire nonnegative
real axis, including at every positive ordinate. -/
theorem finite_positive_samples (rh : RiemannHypothesis)
    (hf : ¬ ∀ N : ℕ, ∃ p > N, Twin p) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ => square j * x ^ j) ∧
      1 / 4 ≤ ∑' j : ℕ, square j * x ^ j := by
  have h : Summable (fun j : ℕ => square j * x ^ j) := by
    apply Summable.of_norm_bounded_eventually (square_all_radii rh x).norm
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [finite_delta hf] with j hj
    simp [bit,hj]
  refine ⟨h,le_trans ?_ (h.le_tsum 0
    (fun j _ => mul_nonneg (square_range j).1 (pow_nonneg hx j)))⟩
  norm_num [square,boundedMass,gain]

end RiemannResearch.Analysis.PrimeShift.Reversible
