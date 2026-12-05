import RiemannResearch.Analysis.PurePrimePowerCollision
import RiemannResearch.Analysis.SixLineZeroWindow
import RiemannResearch.Analysis.SixLineCountIncrement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Unconditional collision recovery with the prime two

The six-line detector bounds every actual interior gap and gives a logarithmic
lower bound for the count in each eight-unit window from height 64. Its inputs
are the real part of the completed logarithmic derivative and the checked
first-ordinate bracket. The earlier proof used Corollary 1 of Brent, Platt and
Trudgian, *The mean square of the error term in the prime number theorem*, and
fifteen tabulated ordinates. The proofs below are independent of both inputs.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PurePrimePowerCollision

open ActualZeroOrdinate PrimeOrbitCosine TwoPrimeCompactCollision

/-- The quantitative lower bound is unconditional in the upper-inclusive convention. -/
theorem eight_unit_count_increment {t : ℝ} (ht : 64 ≤ t) :
    (11/600 : ℝ) * Real.log t ≤ (Ncount 0 (t+8) : ℝ) - (Ncount 0 t : ℝ) := by
  have he := Ncount_add (a:=0) (b:=t) (c:=t+8) (by linarith) (by linarith)
  rw [he,Nat.cast_add]
  linarith only [SixLineGap.window_count_lower ht]

/-- The six-line zero detector applies to every genuine consecutive gap. -/
theorem actual_gap_le_eight (T : ℝ) {j : ℕ} (hj : j + 1 < Ncount 0 T) : cutoffGap T j ≤ 8 :=
  (SixLineGap.cutoffGap_lt_eight T hj).le

/-- Eight lies strictly before the first positive period of the phase at two. -/
theorem two_nonresonant_of_small_gap {d : ℝ} (hd : 0 < d) (hu : d ≤ 8) :
    unitPhase 2 d ≠ 1 := by
  intro hz
  obtain ⟨k,hk⟩ := (phase_eq_one_iff 2 d).mp hz
  norm_num only [Nat.cast_ofNat] at hk
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < (k : ℝ) := by
    by_contra! h
    have hneg := mul_nonpos_of_nonpos_of_nonneg h (by positivity : 0 ≤ 2 * Real.pi)
    linarith [mul_pos hl hd]
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by
    have hki : (0:ℤ) < k := by exact_mod_cast hp
    exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have hper := mul_le_mul_of_nonneg_right hk1 (by positivity : 0 ≤ 2 * Real.pi)
  have hx := mul_le_mul_of_nonneg_left hu hl.le
  linarith [Real.log_two_lt_d9, Real.pi_gt_three]

private theorem firstPrimes_one : firstPrimes 1 = {2} := by
  simp [firstPrimes, Finset.range_one, Nat.nth_prime_zero_eq_two]

theorem two_extraResonances_zero (T : ℝ) : extraResonances T 1 = 0 := by
  unfold extraResonances
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hz : cutoffGap T j = 0
  · simp [hz]
  · have hidx := Finset.mem_range.mp hj
    have hn := two_nonresonant_of_small_gap
      (lt_of_le_of_ne (cutoffGap_nonneg T j) (Ne.symm hz)) (actual_gap_le_eight T (by omega))
    simp [hz,resonantPrimes,firstPrimes_one,hn]

/-- The prime-two chord has a uniform linear lower bound on the entire observed gap range. -/
theorem two_chord_ge_twentieth {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 8) :
    d / 20 ≤ ‖unitPhase 2 d - 1‖ := by
  let x := Real.log 2 * d / 2
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hcap : x ≤ 4 * Real.log 2 := by
    dsimp [x]; linarith [mul_le_mul_of_nonneg_left hu hlog]
  have hreflect : x/8 ≤ Real.pi - x := by
    linarith [Real.log_two_lt_d9, Real.pi_gt_d4]
  have hsin : 2 / Real.pi * (x/8) ≤ Real.sin x := by
    by_cases hm : x ≤ Real.pi/2
    · exact (mul_le_mul_of_nonneg_left (by linarith : x/8 ≤ x) (by positivity)).trans
        (Real.mul_le_sin hx hm)
    · have h := Real.mul_le_sin (by linarith : 0 ≤ Real.pi-x)
          (by linarith : Real.pi-x ≤ Real.pi/2)
      rw [Real.sin_pi_sub] at h
      exact (mul_le_mul_of_nonneg_left hreflect (by positivity)).trans h
  have hcoef : (1/20:ℝ) ≤ Real.log 2 / (4*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [Real.log_two_gt_d9,Real.pi_lt_d4]
  have hphase : unitPhase 2 d = Complex.exp (Complex.I * ((Real.log 2 * d : ℝ) : ℂ)) := by
    simp only [unitPhase, PrimePhaseTorus.fourier_primePhase, Int.cast_one, one_mul, Nat.cast_ofNat]
  rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change d/20 ≤ 2 * |Real.sin x|
  calc
    d/20 = (1/20) * d := by ring
    _ ≤ (Real.log 2 / (4*Real.pi)) * d := mul_le_mul_of_nonneg_right hcoef hd
    _ = 2 * (2 / Real.pi * (x/8)) := by dsimp [x]; ring
    _ ≤ 2 * |Real.sin x| := mul_le_mul_of_nonneg_left (hsin.trans (le_abs_self _)) (by norm_num)

/-- With one prime the only remaining denominators are positive physical gaps. -/
theorem prime_two_reciprocal_gap_bound (T : ℝ) {M : ℕ} (hM : 0 < M) :
    averageScore T 1 M - (zeroInteriorGapCount T : ℝ) ≤
      (∑ j ∈ (edges T).filter (fun i => cutoffGap T i ≠ 0), 1600 / (cutoffGap T j)^2) /
        (M : ℝ)^2 := by
  have hcost : inverseChordCost T 1 ≤
      ∑ j ∈ (edges T).filter (fun i => cutoffGap T i ≠ 0), 1600 / (cutoffGap T j)^2 := by
    simp only [inverseChordCost, nonresonantPairs, Finset.sum_filter, pairs, Finset.sum_product,
      firstPrimes_one, Finset.sum_singleton, phaseChord]
    apply Finset.sum_le_sum
    intro j hj
    change (if unitPhase 2 (cutoffGap T j) ≠ 1 then
        4 / ‖unitPhase 2 (cutoffGap T j) - 1‖^2 else 0) ≤
      (if cutoffGap T j ≠ 0 then 1600 / (cutoffGap T j)^2 else 0)
    have hi := Finset.mem_range.mp hj
    have hgap := actual_gap_le_eight T (j := j) (by omega)
    by_cases hz : cutoffGap T j = 0
    · have he : unitPhase 2 (cutoffGap T j) = 1 :=
        (phase_eq_one_iff 2 _).mpr ⟨0, by simp [hz]⟩
      rw [if_neg (fun h => h he), if_neg (fun h => h hz)]
    · have hd := lt_of_le_of_ne (cutoffGap_nonneg T j) (Ne.symm hz)
      have hn := two_nonresonant_of_small_gap hd hgap
      rw [if_pos hn, if_pos hz]
      have hc : 0 < ‖unitPhase 2 (cutoffGap T j) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
      rw [div_le_div_iff₀ (sq_pos_of_pos hc) (sq_pos_of_pos hd)]
      have hlin := two_chord_ge_twentieth hd.le hgap
      have hs : (cutoffGap T j)^2 ≤ (20 * ‖unitPhase 2 (cutoffGap T j)-1‖)^2 := by
        gcongr
        linarith
      nlinarith only [hs]
  have h := score_remainder_cost T 1 hM
  rw [resonanceMass_eq T (by decide : 0 < 1), two_extraResonances_zero,
    Nat.cast_zero, zero_div, add_zero, Nat.cast_one, div_one] at h
  exact h.trans (div_le_div_of_nonneg_right hcost (sq_nonneg _))

/-- At each fixed height the width limit recovers every tie at the prime two. -/
theorem prime_two_limit (T : ℝ) :
    Tendsto (fun m : ℕ => averageScore T 1 (m+1)) atTop (𝓝 (zeroInteriorGapCount T : ℝ)) := by
  simpa only [resonanceMass_eq T (by decide : 0 < 1), two_extraResonances_zero,
    Nat.cast_zero, zero_div, add_zero] using tendsto_averageScore T 1

theorem cofinal_prime_two_iff_global :
    (∃ᶠ T : ℝ in atTop, ∃ M : ℕ, 0 < M ∧ averageScore T 1 M < 1) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← cofinal_pure_prime_iff_global]
  apply Filter.frequently_congr
  filter_upwards with T
  rw [exists_strict_width_iff T (by decide : 0 < 1), exists_strict_iff_no_ties,
    two_extraResonances_zero]
  simp

/--
info: 'RiemannResearch.Analysis.PurePrimePowerCollision.eight_unit_count_increment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eight_unit_count_increment

/--
info: 'RiemannResearch.Analysis.PurePrimePowerCollision.actual_gap_le_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms actual_gap_le_eight

/--
info: 'RiemannResearch.Analysis.PurePrimePowerCollision.prime_two_limit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_two_limit

/--
info: 'RiemannResearch.Analysis.PurePrimePowerCollision.prime_two_reciprocal_gap_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_two_reciprocal_gap_bound

/--
info: 'RiemannResearch.Analysis.PurePrimePowerCollision.cofinal_prime_two_iff_global' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_prime_two_iff_global

end RiemannResearch.Analysis.PurePrimePowerCollision
