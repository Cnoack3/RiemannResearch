import RiemannResearch.Analysis.DyadicPrimeAxisLaw
import RiemannResearch.Analysis.MangoldtSquareAsymptotic

/-!
# Sharpness of the aggregate cutoff for the pointwise error bound

An imaginary perturbation saturates the squared error with zero cross term.
This is a statement about the information in the error estimate. The
constructed perturbation is an auxiliary array of numbers.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open ActualZeroOrdinate

private theorem prime_log_fourth_lower :
    ∀ᶠ X : ℝ in atTop, X * (Real.log X)^3 / 32 ≤ ∑ p ∈ primeAxes X, (Real.log p)^4 := by
  have hθ := MangoldtSquareAsymptotic.theta_ratio_tendsto.eventually
    (eventually_gt_nhds (by norm_num : (1/2:ℝ) < 1))
  filter_upwards [hθ,Real.tendsto_sqrt_atTop.eventually_ge_atTop (4*Real.log 4),
    eventually_gt_atTop (1:ℝ)] with X hx hroot hX
  let Y := Real.sqrt X
  let V := Real.log X
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < Y := Real.sqrt_pos.mpr hx0
  have hyX : Y ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX.le)
  have hV : 0 ≤ V := Real.log_nonneg hX.le
  have hsmall : Chebyshev.theta Y ≤ X/4 := by
    have hb := Chebyshev.theta_le_log4_mul_x hy0.le
    have hm := mul_le_mul_of_nonneg_right hroot hy0.le
    have hsq : Y^2 = X := Real.sq_sqrt hx0.le
    change 4*Real.log 4 ≤ Y at hroot
    change 4*Real.log 4*Y ≤ Y*Y at hm
    nlinarith only [hb,hm,hsq]
  have hbig := (le_div_iff₀ hx0).mp hx.le
  have hgap : X/4 ≤ Chebyshev.theta X - Chebyshev.theta Y := by linarith
  have hsub : primeAxes Y ⊆ primeAxes X := by
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,
      (mem_Ioc.mp hi).2.trans (Nat.floor_mono hyX)⟩,hp'⟩
  let D := primeAxes X \ primeAxes Y
  have hsum : ∑ p ∈ D, Real.log p = Chebyshev.theta X - Chebyshev.theta Y := by
    apply eq_sub_of_add_eq
    exact sum_sdiff hsub
  have hlog : 2 * Real.log Y = V := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using congrArg Real.log (Real.sq_sqrt hx0.le)
  have hterm (p : ℕ) (hp : p ∈ D) : (V/2)^3 * Real.log p ≤ (Real.log p)^4 := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp h₁
    have hy : Y < (p:ℝ) := by
      by_contra! h
      exact h₂ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,Nat.le_floor h⟩,hp'⟩)
    have hp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have hv : V/2 ≤ Real.log p := by linarith [Real.log_le_log hy0 hy.le]
    calc
      _ ≤ (Real.log p)^3 * Real.log p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ V/2) hv 3) hp0
      _ = _ := by ring
  calc
    _ = (V/2)^3*(X/4) := by dsimp [V]; ring
    _ ≤ (V/2)^3*(∑ p ∈ D, Real.log p) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hgap (by positivity)
    _ ≤ ∑ p ∈ D, (Real.log p)^4 := by rw [mul_sum]; exact sum_le_sum hterm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => by positivity)

/-- Taking the allowed error perpendicular to the real amplitude exposes its
full energy. A general implication from the envelope alone must control
`aggregateCutoffError` even if every signed cross term vanishes. -/
theorem prime_axis_envelope_obstruction :
    ∀ᶠ X : ℝ in atTop, ∀ T : ℝ, aggregateCutoffError T X / 32 ≤
      (∑ p ∈ primeAxes X, (‖(-(axisMain p:ℂ)) +
        ((horizontalLogRate T*(Real.log p)^2:ℝ):ℂ) * Complex.I‖^2 - axisMain p^2)) /
          (Real.log X)^2 := by
  filter_upwards [prime_log_fourth_lower,eventually_gt_atTop (1:ℝ)] with X hx hX T
  have he (a b : ℝ) : ‖(-(a:ℂ)) + (b:ℂ)*Complex.I‖^2 - a^2 = b^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im]
    ring
  simp_rw [he]
  have hsum : (∑ p ∈ primeAxes X, (horizontalLogRate T*(Real.log p)^2)^2) =
      (horizontalLogRate T)^2 * (∑ p ∈ primeAxes X, (Real.log p)^4) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsum,le_div_iff₀ (sq_pos_of_pos (Real.log_pos hX))]
  unfold aggregateCutoffError
  calc
    _ = (horizontalLogRate T)^2 * (X*(Real.log X)^3/32) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (sq_nonneg _)

end RiemannResearch.Analysis.DyadicSignedPairRemainder
