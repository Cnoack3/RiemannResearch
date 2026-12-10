import RiemannResearch.Analysis.ActualSelbergCriticalExponentialMoment
import RiemannResearch.Analysis.ActualZeroCountUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Unconditional adaptive exponential moment of the horizontal zero marks

The proved Ingham tangent estimate allows a squared logarithm in the
normalized fixed-tilt exponential moment. Reducing the tilt by a factor
1 + log log T absorbs that loss and leaves an O(T log T) total mass.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open ActualZeroOrdinate ActualMontgomeryExceptionalPairs

def horizontalLoss (T : ℝ) : ℝ := 1 + Real.log (Real.log T)
def effectiveHeight (T : ℝ) : ℝ := Real.log T / horizontalLoss T

private theorem exp_scaled_le (x g : ℝ) (hg : 2 ≤ g) :
    Real.exp (x / g) ≤ Real.exp 4 + Real.exp (-(2 * g)) * Real.exp x := by
  have hg0 : 0 < g := by linarith
  by_cases hh : x ≤ 4 * g
  · exact (Real.exp_le_exp.mpr ((div_le_iff₀ hg0).2 hh)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hx : 0 ≤ x := by linarith
    have hhalf : x / g ≤ x / 2 := div_le_div_of_nonneg_left hx (by norm_num) hg
    have hrem : x / g ≤ -(2 * g) + x := by linarith
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr hrem).trans (le_add_of_nonneg_left (Real.exp_nonneg _))

theorem effectiveHeight_tendsto_atTop : Tendsto effectiveHeight atTop atTop := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ)<1)).tendsto_div_nhds_zero
  have hc := (isLittleO_log_rpow_rpow_atTop (0 : ℝ) (by norm_num : (0 : ℝ)<1)).tendsto_div_nhds_zero
  have h0 : Tendsto (fun T : ℝ => horizontalLoss T / Real.log T) atTop (𝓝 0) := by
    simpa only [horizontalLoss, Function.comp_def, Real.rpow_one, Real.rpow_zero, add_div, zero_add]
      using (hc.add hlog).comp Real.tendsto_log_atTop
  have hp : ∀ᶠ T : ℝ in atTop, 0 < horizontalLoss T / Real.log T := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hL
    exact div_pos (by dsimp [horizontalLoss]; linarith [Real.log_nonneg hL])
      (zero_lt_one.trans_le hL)
  change Tendsto (fun T : ℝ => Real.log T / horizontalLoss T) atTop atTop
  simpa only [Function.comp_def, inv_div] using (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h0, hp⟩))

theorem eventually_adaptive_exp_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, Real.exp ((effectiveHeight T / 8) * copyDisplacement T i)) ≤
        C * T * Real.log T := by
  have hd : UniformLogLossDensity (4 / 3) (1 + (2 : ℝ)) := by
    norm_num
    exact ingham_tangent_density_log_loss
  obtain ⟨K, hK, he⟩ := exponential_moment_of_logLoss hd (b:=1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A, hA, hcnt⟩ := exists_count_le_height_log
  let B := Real.exp 4 + K
  have hB : 0 < B := add_pos_of_pos_of_nonneg (Real.exp_pos _) hK
  refine ⟨B * A, mul_pos hB hA, ?_⟩
  filter_upwards [he, eventually_ge_atTop (9 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T hraw hT hlog
  let L := Real.log T
  let g := horizontalLoss T
  let N : ℝ := Ncount 0 T
  have hL : 0 < L := Real.log_pos (by linarith)
  have hg : 2 ≤ g := by dsimp only [g, horizontalLoss]; change 1 ≤ Real.log (Real.log T) at hlog; linarith
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let x := fun i : Copies T => (1 / 8) * mark T i
  have he' : (∑ i : Copies T, Real.exp (x i)) ≤ N * (K * L ^ 2) := by
    by_cases hzero : Ncount 0 T = 0
    · haveI : IsEmpty (Copies T) := Fintype.card_eq_zero_iff.mp ((card_copies T).trans hzero)
      simp [N, hzero]
    · have hn0 : 0 < N := by dsimp only [N]; exact_mod_cast Nat.pos_of_ne_zero hzero
      rw [← Finset.mul_sum, Real.rpow_two] at hraw
      have hh := mul_le_mul_of_nonneg_left hraw hn0.le
      change N * (N⁻¹ * (∑ i, Real.exp (x i))) ≤ _ at hh
      rwa [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at hh
  have hsmall : Real.exp (-(2 * g)) * L ^ 2 ≤ 1 := by
    calc
      _ ≤ Real.exp (-(2 * Real.log L)) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply Real.exp_le_exp.mpr
        change - (2 * (1 + Real.log L)) ≤ _; linarith
      _ = 1 := by
        rw [show - (2 * Real.log L)=-(Real.log L + Real.log L) by ring, Real.exp_neg,
          Real.exp_add, Real.exp_log hL, sq, inv_mul_cancel₀ (mul_ne_zero hL.ne' hL.ne')]
  have hx (i : Copies T) : effectiveHeight T / 8 * copyDisplacement T i = x i / g := by
    dsimp only [x, g, effectiveHeight, mark]; ring
  simp only [hx]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Copies T))) =>
    exp_scaled_le (x i) g hg)
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul]
  change N * Real.exp 4 + _ ≤ _
  have h1 := mul_le_mul_of_nonneg_left he' (Real.exp_nonneg (-(2 * g)))
  have h2 := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hN hK)
  have h3 : N ≤ A * T * L := hcnt T hT
  calc
    _ ≤ N * B := by dsimp only [B]; nlinarith only [h1, h2]
    _ ≤ (A * T * L) * B := mul_le_mul_of_nonneg_right h3 hB.le
    _ = _ := by dsimp only [L]; ring

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
