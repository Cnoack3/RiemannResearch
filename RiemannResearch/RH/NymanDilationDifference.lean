import RiemannResearch.RH.NymanProjectionTrialCost
import RiemannResearch.RH.NymanPrimeDenominatorTrials

/-! # Approximation of the unit vector minus a dilated copy
The optimizer residual tests the dilation difference at the critical normalization.
-/
noncomputable section
open MeasureTheory Set
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman

/-- Integrating the cutoff dilation over the unit interval scales by its width. -/
theorem unit_dilation_pair {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (x : Hilbert) :
    inner ℂ unitVector (dilation b hb x) = (b:ℂ) * inner ℂ unitVector x := by
  let z : RightParameter := ⟨1/2, by norm_num⟩
  have hs : (1/2:ℝ) < (1:ℂ).re := by norm_num
  have ek : evaluationKernel 1 hs = unitVector := by
    apply Lp.ext
    have h : ⇑(evaluationKernel 1 hs) =ᵐ[intervalMeasure]
        fun t : ℝ => starRingEnd ℂ ((t : ℂ)^(1-1:ℂ)) := MemLp.coeFn_toLp _
    filter_upwards [h, unitVector_ae] with t ht hu
    simp [ht, hu]
  have id (y : Hilbert) : inner ℂ unitVector y = laplaceTransform (logImage y) z.val := by
    rw [logImage_laplace, show z.val + 1/2 = 1 by change (1/2:ℂ)+1/2=1; norm_num,
      intervalMellin_eq_inner _ hs, ek]
  have expHalf : Real.exp (Real.log b / 2) = Real.sqrt b := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb.1]
    congr 1
    ring
  have phase : Complex.exp (-(z.val * ↑(-Real.log b))) = (Real.sqrt b : ℂ) := by
    rw [← expHalf, Complex.ofReal_exp]
    congr 1
    change -((1/2:ℂ) * ↑(-Real.log b)) = _
    push_cast
    ring
  rw [id, id, log_dilation, ← inner_evaluationVector, inner_smul_right,
    inner_evaluationVector, laplace_shift, phase, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hb.1.le]

/-- At or below the isometric normalization a complex dilation difference
bounds the cube of the distance to the continuous Nyman space. -/
theorem dilation_difference_cubic {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (c : ℂ)
    (hcrit : ‖c‖ * Real.sqrt b ≤ 1) {x : Hilbert} (hx : x ∈ closedSpace) :
    ‖1 - c * (b : ℂ)‖^2 * ‖unitVector - closedSpace.starProjection unitVector‖^3 ≤
      2 * ‖unitVector - c • dilation b hb unitVector - x‖ := by
  let v := closedSpace.starProjection unitVector
  let r := unitVector - v
  let T := dilation b hb
  let e := unitVector - c • T unitVector - x
  have hv : v ∈ closedSpace := closedSpace.starProjection_apply_mem _
  have orth (y : Hilbert) (hy : y ∈ closedSpace) : inner ℂ r y = 0 :=
    closedSpace.starProjection_inner_eq_zero unitVector y hy
  have hr : inner ℂ unitVector r = (‖r‖ : ℂ)^2 := by
    have hu : unitVector = r + v := by dsimp [r]; abel
    calc
      _ = inner ℂ (r+v) r := congrArg (fun y => inner ℂ y r) hu
      _ = _ := by rw [inner_add_left, inner_eq_zero_symm.mp (orth v hv), add_zero,
                        inner_self_eq_norm_sq_to_K]
                  rfl
  have hit : inner ℂ r e = inner ℂ r (r - c • T r) := by
    have eq : e = (r - c • T r) + (v - c • T v - x) := by
      dsimp [e,r]
      rw [map_sub, smul_sub]
      abel
    rw [eq, inner_add_right, orth _ (closedSpace.sub_mem
      (closedSpace.sub_mem hv (closedSpace.smul_mem _ (dilation_mem hb hv))) hx), add_zero]
  have hn : ‖c • T r‖ ≤ ‖r‖ := by
    rw [norm_smul, norm_dilation, ← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right hcrit (norm_nonneg r)
  have henergy : ‖r - c • T r‖^2 ≤ 2 * (‖r‖ * ‖e‖) := by
    have hh := re_inner_le_norm (𝕜 := ℂ) r e
    rw [hit, inner_sub_right, map_sub, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hh
    rw [@norm_sub_sq ℂ]
    linarith only [hh, pow_le_pow_left₀ (norm_nonneg _) hn 2]
  have low := norm_inner_le_norm (𝕜 := ℂ) unitVector (r - c • T r)
  rw [inner_sub_right, inner_smul_right, unit_dilation_pair, hr,
    show (↑‖r‖:ℂ)^2 - c*((b:ℂ)*(↑‖r‖:ℂ)^2) = (1-c*b)*(↑‖r‖:ℂ)^2 by ring,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    unitVector_norm, one_mul] at low
  change _ * ‖r‖^3 ≤ 2 * ‖e‖
  by_cases hzero : ‖r‖ = 0
  · simp [hzero]
  apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))).mp
  nlinarith only [henergy, pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sq_nonneg _)) low 2]

/-- A bound on the actual capacity deficit in terms of the squared error
of a witness for the two-step target. -/
theorem dilation_difference_capacity {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (c : ℂ)
    (hcrit : ‖c‖ * Real.sqrt b ≤ 1) {x : Hilbert} (hx : x ∈ closedSpace) :
    ‖1 - c * (b : ℂ)‖^4 * (1-productSq)^3 ≤
      4 * ‖unitVector - c • dilation b hb unitVector - x‖^2 := by
  let v := closedSpace.starProjection unitVector
  have he := trial_excess_identity (closedSpace.starProjection_apply_mem unitVector)
  change ‖unitVector - v‖^2 = 1-productSq + ‖v-v‖^2 at he
  simp only [sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at he
  have h := dilation_difference_cubic hb c hcrit hx
  change ‖_‖^2 * ‖unitVector-v‖^3 ≤ _ at h
  rw [← he]
  nlinarith only [pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 3)) h 2]

/-- The two-step target tests RH even when each trial uses distinct primes
from a prescribed unbounded set, above a prescribed denominator cutoff. -/
theorem dilation_difference_prime_iff {P : Set ℕ}
    (hP : ∀ n : ℕ, ∃ p ∈ P, p.Prime ∧ n < p) (B : ℕ)
    {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (c : ℂ)
    (hcrit : ‖c‖ * Real.sqrt b ≤ 1) (hne : 1 - c * (b : ℂ) ≠ 0) :
    unitVector - c • dilation b hb unitVector ∈ closure {x | PrimeTrial P B x} ↔
      RiemannHypothesis := by
  rw [primeTrial_closure_eq_closedSpace hP B, ← productSq_eq_one_iff_rh]
  constructor
  · intro hx
    have h := dilation_difference_capacity hb c hcrit hx
    simp only [sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at h
    have hz := nonpos_of_mul_nonpos_right h (pow_pos (norm_pos_iff.mpr hne) 4)
    have he := trial_excess_identity (closedSpace.starProjection_apply_mem unitVector)
    change ‖unitVector - closedSpace.starProjection unitVector‖^2 = _ + ‖closedSpace.starProjection unitVector - closedSpace.starProjection unitVector‖^2 at he
    simp only [sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at he
    by_contra hn
    have hd0 : 0 ≤ 1-productSq := by rw [← he]; exact sq_nonneg _
    have hd : 0 < 1-productSq := lt_of_le_of_ne hd0 (fun h => hn (by linarith))
    exact (not_lt_of_ge hz) (pow_pos hd 3)
  · intro h
    have he := trial_excess_identity (closedSpace.starProjection_apply_mem unitVector)
    rw [h] at he
    change ‖unitVector - closedSpace.starProjection unitVector‖^2 = _ + ‖closedSpace.starProjection unitVector - closedSpace.starProjection unitVector‖^2 at he
    simp only [sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at he
    have eq : unitVector = closedSpace.starProjection unitVector := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      nlinarith only [he, norm_nonneg (unitVector - closedSpace.starProjection unitVector)]
    have hu := closedSpace.starProjection_apply_mem unitVector
    rw [← eq] at hu
    exact closedSpace.sub_mem hu (closedSpace.smul_mem c (dilation_mem hb hu))

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.dilation_difference_prime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dilation_difference_prime_iff

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.unit_dilation_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unit_dilation_pair

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.dilation_difference_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dilation_difference_cubic

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.dilation_difference_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dilation_difference_capacity

end RiemannResearch.RH.Burnol.Volterra.NymanRange
