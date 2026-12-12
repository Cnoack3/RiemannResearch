/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TorusGramProfile
import RiemannResearch.Analysis.TorusGramIdentity
import RiemannResearch.Analysis.FMZSplitFrequencyTails
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A logarithmic moment in the actual frequency of a pair

A fixed profile only pays for the angular speed along the orbit. This can
be small for arbitrarily large lattice labels. One logarithm at derivative
order one suffices for the squared-error criterion, in every dimension.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.OrbitGram
open GeneralFrequencyFMZ ActualZeroOrdinate FMZQuantitativeEndpoint PrimeTorusHaar

variable {d : ℕ} {ι : Type*}

def speedCost (v : ℝ) : ℝ := (1 + |v|) * (1 + Real.log (1 + |v|))

theorem one_le_speedCost (v : ℝ) : 1 ≤ speedCost v :=
  one_le_mul_of_one_le_of_one_le (by simp) (le_add_of_nonneg_right (Real.log_nonneg (by simp)))

/-- Split at the square root of log T. Above this threshold the cap
absorbs one logarithm and the other is bounded by twice the log of the speed. -/
theorem eventually_horizontal_speed :
    ∀ᶠ T : ℝ in atTop, ∀ v : ℝ,
      horizontalLogRate T * (min |v| (Real.log T / (16 * Real.log (Real.log T)))) ^ 2 ≤
        2 * speedCost v := by
  have hh := (isLittleO_log_rpow_rpow_atTop (2:ℝ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  filter_upwards [hh.eventually (ge_mem_nhds zero_lt_one),
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0]
    with T ht hL hq v
  let L := Real.log T
  let q := Real.log L
  let m := min |v| (L / (16*q))
  let z := 1 + |v|
  change 0 < L at hL
  change 0 < q at hq
  change q^(2:ℝ) / L^((1:ℝ)/2) ≤ 1 at ht
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, div_le_iff₀ (Real.sqrt_pos.mpr hL),
    one_mul] at ht
  have hz : 1 ≤ z := by unfold z; simp
  have hlog := Real.log_nonneg hz
  have hm : 0 ≤ m := le_min (abs_nonneg _) (by positivity)
  have hmz : m ≤ z :=
    (min_le_left |v| (L / (16*q))).trans (by unfold z; linarith)
  have hbound : q^2 * m ≤ 2 * (1 + Real.log z) * L := by
    rcases le_total m (Real.sqrt L) with h | h
    · have hs := mul_le_mul ht h hm (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hL.le] at hs
      nlinarith only [hs, hL, mul_nonneg hlog hL.le]
    · have hqz : q ≤ 2 * Real.log z := by
        have hZ : 0 < z := zero_lt_one.trans_le hz
        have hl : L ≤ z^2 := (Real.sqrt_le_iff.mp (h.trans hmz)).2
        have hl' := Real.log_le_log hL hl
        rw [Real.log_pow, Nat.cast_ofNat] at hl'
        exact hl'
      have hc := (le_div_iff₀ (show 0 < 16*q by positivity)).mp
        (show m ≤ L / (16*q) from min_le_right ..)
      have hqm : q * m ≤ L := by nlinarith only [hc, mul_nonneg hq.le hm]
      rw [sq, mul_assoc]
      exact mul_le_mul (by linarith only [hqz]) hqm (mul_nonneg hq.le hm) (by positivity)
  change q^2 / L * m^2 ≤ 2 * (z * (1 + Real.log z))
  calc
    _ = (q^2 * m / L) * m := by ring
    _ ≤ (2 * (1 + Real.log z)) * z :=
      mul_le_mul ((div_le_iff₀ hL).mpr hbound) hmz hm (by positivity)
    _ = _ := by ring

/-- For arbitrary real frequencies a squared logarithmic moment suffices.
Zero frequencies are removed exactly, even when repeated infinitely often. -/
theorem speed_square_error_iff (v b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (he : Summable fun i => b i * (speedCost (v i)) ^ 2) :
    Tendsto (fun T : ℝ => ∑' i, b i * ‖signedMode T (v i)‖ ^ 2) atTop (𝓝 0) ↔
      Tendsto (fun X : ℝ => X^2 * nearZeroMass v b X) atTop (𝓝 0) := by
  obtain ⟨B, A, K, hB, hA, hK, hsplit⟩ := eventually_signedMode_split_frequency
  let C := 1 + B + 2*K
  have hC : 1 ≤ C := by unfold C; linarith
  let w := fun i => C * speedCost (v i)
  have hw (i) : 1 ≤ w i := one_le_mul_of_one_le_of_one_le hC (one_le_speedCost _)
  have hw' : Summable fun i => b i * (w i) ^ 2 := by
    apply (he.mul_left (C^2)).congr
    intro i
    unfold w; ring
  refine square_error_iff_of_window v w b hw hb hw' hA ?_
  filter_upwards [hsplit, eventually_horizontal_speed] with T hT h i
  have hx := mul_le_mul_of_nonneg_left (h (v i)) hK
  rw [← mul_assoc] at hx
  have hB' := mul_le_mul_of_nonneg_left (one_le_speedCost (v i)) hB
  rw [mul_one] at hB'
  have h0 := one_le_speedCost (v i)
  specialize hT (v i)
  dsimp only at hT
  unfold w C
  linarith only [hx, hT, hB', h0, min_le_right ‖signedMode T (v i)‖ B]

/-- No ambient lattice weight, global Diophantine condition, or fixed translate.
The only regularity input is a second moment of the actual difference speeds
with one logarithm on each speed. -/
theorem orbit_speed_profile_iff (α : Fin d → ℝ) (k : ι → Mode d) (a : ι → ℂ)
    (ha : Summable fun p : ι × ι =>
      pairWeight a p * (speedCost (gap α k p.1 p.2)) ^ 2)
    (x : ℝ → Torus (Fin d)) :
    Tendsto (fun T : ℝ => ∑' p : ι × ι, ‖residual α k a (x T) T p.1 p.2‖ ^ 2)
        atTop (𝓝 0) ↔
      Tendsto (fun X : ℝ => X^2 * nearZeroMass
        (fun p : ι × ι => gap α k p.1 p.2) (pairWeight a) X) atTop (𝓝 0) := by
  have h := speed_square_error_iff (fun p : ι × ι => gap α k p.1 p.2) (pairWeight a)
    (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ha
  refine Iff.trans (tendsto_congr' ?_) h
  filter_upwards [eventually_count_pos] with T hn
  exact tsum_congr (residual_entry_sq α k a (x T) hn)

/-- If all active difference speeds stay bounded, plain ℓ² suffices for
the criterion. No bound on the sizes of the integer labels is used. -/
theorem bounded_speed_profile_iff (α : Fin d → ℝ) (k : ι → Mode d) (a : ι → ℂ)
    (ha : Summable fun i => ‖a i‖ ^ 2) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ i j, a i ≠ 0 → a j ≠ 0 → |gap α k i j| ≤ M)
    (x : ℝ → Torus (Fin d)) :
    Tendsto (fun T : ℝ => ∑' p : ι × ι, ‖residual α k a (x T) T p.1 p.2‖ ^ 2)
        atTop (𝓝 0) ↔
      Tendsto (fun X : ℝ => X^2 * nearZeroMass
        (fun p : ι × ι => gap α k p.1 p.2) (pairWeight a) X) atTop (𝓝 0) := by
  apply orbit_speed_profile_iff
  have hp : Summable (pairWeight a) :=
    ha.mul_of_nonneg ha (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  apply Summable.of_nonneg_of_le _ _ (hp.mul_right ((speedCost M) ^ 2))
  · intro p; unfold pairWeight; positivity
  intro p
  by_cases hi : a p.1 = 0
  · simp [pairWeight, hi]
  by_cases hj : a p.2 = 0
  · simp [pairWeight, hj]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (one_le_speedCost _)) ?_ 2) (by unfold pairWeight; positivity)
  have hz : 1 + |gap α k p.1 p.2| ≤ 1 + M := add_le_add le_rfl (hg _ _ hi hj)
  have hn := Real.log_nonneg (by simp : (1:ℝ) ≤ 1 + |gap α k p.1 p.2|)
  unfold speedCost
  rw [abs_of_nonneg hM]
  exact mul_le_mul hz (add_le_add le_rfl (Real.log_le_log (by positivity) hz))
    (by positivity) (by positivity)

/-- info: 'RiemannResearch.Analysis.OrbitGram.orbit_speed_profile_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orbit_speed_profile_iff

end RiemannResearch.Analysis.OrbitGram
