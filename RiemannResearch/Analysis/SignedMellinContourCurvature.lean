import RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact horizontal quadratic energy from the signed prime data
At a fixed regular height the second-order germ of the signed Mellin discrepancy
recovers the quadratic sum of all horizontal displacements with multiplicity.
Source: the supplied Tracy–Widom / Mellin rigidity agenda, priority 3.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
open ActualZeroOrdinate

private theorem normalized_sinh_tendsto (d : ℝ) :
    Tendsto (fun u : ℝ => u⁻¹ * Real.sinh (u * (d / 2))) (𝓝[≠] 0) (𝓝 (d / 2)) := by
  have h : HasDerivAt (fun u : ℝ => Real.sinh (u * (d / 2))) (d / 2) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (0 * (d / 2))).comp 0
      ((hasDerivAt_id (0 : ℝ)).mul_const (d / 2))
  simpa using h.tendsto_slope_zero

private theorem normalized_cosh_eq (u d : ℝ) :
    (Real.cosh (u * d) - 1) / u ^ 2 = 2 * (u⁻¹ * Real.sinh (u * (d / 2))) ^ 2 := by
  have ht : Real.cosh (u * d) - 1 = 2 * Real.sinh (u * (d / 2)) ^ 2 := by
    rw [show u * d = 2 * (u * (d / 2)) by ring, Real.cosh_two_mul]
    linarith only [Real.cosh_sq_sub_sinh_sq (u * (d / 2))]
  rw [ht, div_eq_mul_inv, ← inv_pow]
  ring

/-- The scalar quadratic limit used by both prefix curvature and fixed-ordinate strips. -/
theorem tendsto_normalized_cosh_sub_one (d : ℝ) :
    Tendsto (fun u : ℝ => (Real.cosh (u*d)-1)/u^2) (𝓝[≠] 0) (𝓝 (d^2/2)) := by
  simp_rw [normalized_cosh_eq]
  convert ((normalized_sinh_tendsto d).pow 2).const_mul 2 using 1 <;> ring

/-- The normalized germ of the full contour residual gives exactly the
quadratic horizontal energy of every actual occurrence through T. -/
theorem tendsto_contourResidual_curvature {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hb : cutoff A = ∅) (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    Tendsto (fun u : ℝ => 2 * contourResidual A T u / u ^ 2) (𝓝[≠] 0) (𝓝 (horizontalEnergy T)) := by
  classical
  have hterm (ρ : ℂ) :
      Tendsto (fun u : ℝ => (zeroMult ρ : ℝ) * 2 * Real.cos (u * ρ.im) *
        ((Real.cosh (u * (ρ.re - 1 / 2)) - 1) / u ^ 2))
        (𝓝[≠] 0) (𝓝 ((zeroMult ρ : ℝ) * (ρ.re - 1 / 2) ^ 2)) := by
    have hc : Tendsto (fun u : ℝ => Real.cos (u * ρ.im)) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuous_cos.continuousAt.comp (continuousAt_id.mul_const ρ.im)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    simp only [normalized_cosh_eq]
    convert ((hc.const_mul ((zeroMult ρ : ℝ) * 2)).mul
      (((normalized_sinh_tendsto (ρ.re - 1 / 2)).pow 2).const_mul 2)) using 2 <;> ring
  have hsum := tendsto_finsetSum (cutoff T) (fun ρ _ => hterm ρ)
  unfold horizontalEnergy realSum
  convert hsum using 1
  funext u
  rw [contourResidual_eq hA hAT hb hreg, realSum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ρ _
  ring


/-- Scaled error of retaining only n ≤ X on the right edge. The inverse
prefix and the other three contour sides stay exact. -/
def scaledPrimeTail (A T : ℝ) (X : ℕ) : ℝ :=
  T ^ 2 * ((T - A) / (2 * Real.pi) * ((1 + Real.log X) / X) * Real.exp (3 * T⁻¹ / 2))

def truncatedReciprocalScore (A T : ℝ) (X : ℕ) : ℝ :=
  T ^ 2 * (truncatedPrimeRectangle X A T T⁻¹ - decodedPhaseSum A T T⁻¹).re

theorem abs_scaled_sub_truncated_le {A T : ℝ} (hAT : A ≤ T) {X : ℕ} (hX : 2 ≤ X) :
    |T ^ 2 * contourResidual A T T⁻¹ - truncatedReciprocalScore A T X| ≤ scaledPrimeTail A T X := by
  rw [truncatedReciprocalScore, scaledPrimeTail, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg T)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg T)
  have he : contourResidual A T T⁻¹ -
      (truncatedPrimeRectangle X A T T⁻¹ - decodedPhaseSum A T T⁻¹).re =
      (primeRectangleAmplitude A T T⁻¹ - truncatedPrimeRectangle X A T T⁻¹).re := by
    simp only [contourResidual, Complex.sub_re]
    ring
  rw [he]
  exact (Complex.abs_re_le_norm _).trans (norm_primeRectangle_sub_truncated_le hAT hX T⁻¹)

theorem scaledPrimeTail_tendsto (A T : ℝ) : Tendsto (scaledPrimeTail A T) atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ) / X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun X : ℕ => (1 : ℝ) / X) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  let C := T ^ 2 * ((T - A) / (2 * Real.pi)) * Real.exp (3 * T⁻¹ / 2)
  convert (hinv.add hlog).const_mul C using 1
  · funext X
    dsimp [scaledPrimeTail, C]
    ring
  · simp

/-- A strict threshold passes exactly when a finite right-edge enclosure
certifies it. X is chosen after T and the target threshold. -/
theorem scaled_residual_lt_iff_truncated {A T : ℝ} (hAT : A ≤ T) (b : ℝ) :
    T ^ 2 * contourResidual A T T⁻¹ < b ↔
      ∃ X : ℕ, 2 ≤ X ∧ truncatedReciprocalScore A T X + scaledPrimeTail A T X < b := by
  constructor
  · intro h
    have hsmall := ((scaledPrimeTail_tendsto A T).const_mul 2).eventually_lt_const
      (show 2 * 0 < b - T ^ 2 * contourResidual A T T⁻¹ by linarith)
    obtain ⟨X, hX, hx⟩ := ((eventually_ge_atTop (2 : ℕ)).and hsmall).exists
    have hp := (abs_le.mp (abs_scaled_sub_truncated_le hAT hX)).1
    exact ⟨X, hX, by linarith⟩
  · rintro ⟨X, hX, hx⟩
    have hp := (abs_le.mp (abs_scaled_sub_truncated_le hAT hX)).2
    linarith

/-- Cofinal certificates using finite von Mangoldt sums on the right edge
are equivalent to RH. The two horizontal sides, left side and unmarked
right-continuous prefix still appear in each certificate. -/
theorem cofinal_truncated_reciprocal_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧ ∃ X : ℕ, 2 ≤ X ∧
        truncatedReciprocalScore A T X + scaledPrimeTail A T X < ε) ↔ RiemannHypothesis := by
  rw [← cofinal_reciprocal_residual_iff_RH hA hb]
  constructor
  · intro h ε hε B
    obtain ⟨T, hB, hAT, hg, hX⟩ := h ε hε B
    exact ⟨T, hB, hAT, hg, (scaled_residual_lt_iff_truncated hAT ε).mpr hX⟩
  · intro h ε hε B
    obtain ⟨T, hB, hAT, hg, hr⟩ := h ε hε B
    exact ⟨T, hB, hAT, hg, (scaled_residual_lt_iff_truncated hAT ε).mp hr⟩


/-- The explicit fourth-power right-edge cutoff incurs a vanishing error
after the T² rescaling. -/
theorem scaledPrimeTail_fourthPower_le {A T : ℝ} (hA : 0 ≤ A) (hAT : A ≤ T)
    (hT : 2 ≤ T) :
    scaledPrimeTail A T ⌈T ^ 4⌉₊ ≤
      Real.exp (3 / 2) / (2 * Real.pi) * ((1 + Real.log 2 + 4 * Real.log T) / T) := by
  let X : ℕ := ⌈T ^ 4⌉₊
  have ht : 0 < T := by linarith
  have ht1 : 1 ≤ T := by linarith
  have h4 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ ht1
  have hx : T ^ 4 ≤ (X : ℝ) := Nat.le_ceil _
  have hx0 : 0 < (X : ℝ) := (pow_pos ht _).trans_le hx
  have hxhi : (X : ℝ) ≤ 2 * T ^ 4 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ T ^ 4)).le.trans (by linarith)
  have hlog : Real.log (X : ℝ) ≤ Real.log 2 + 4 * Real.log T := by
    calc
      _ ≤ Real.log (2 * T ^ 4) := Real.log_le_log hx0 hxhi
      _ = _ := by rw [Real.log_mul (by norm_num) (pow_ne_zero _ ht.ne'), Real.log_pow]; norm_num
  have hbase : 0 ≤ 1 + Real.log 2 + 4 * Real.log T := by
    linarith [Real.log_nonneg ht1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hfrac : (1 + Real.log X) / X ≤ (1 + Real.log 2 + 4 * Real.log T) / T ^ 4 := by
    exact (div_le_div_of_nonneg_right (by linarith) hx0.le).trans
      (div_le_div_of_nonneg_left hbase (pow_pos ht _) hx)
  have he : Real.exp (3 * T⁻¹ / 2) ≤ Real.exp (3 / 2) := by
    apply Real.exp_le_exp.mpr
    have hi : T⁻¹ ≤ 1 := by simpa [one_div] using (div_le_one ht).mpr ht1
    linarith
  have hcoef : (T - A) / (2 * Real.pi) ≤ T / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hcutlog : 0 ≤ (1 + Real.log (X : ℝ)) / X :=
    div_nonneg (by linarith [Real.log_nonneg (h4.trans hx)]) hx0.le
  have hcoef0 : 0 ≤ T / (2 * Real.pi) := by positivity
  change T ^ 2 * (((T - A) / (2 * Real.pi)) * ((1 + Real.log X) / X) * Real.exp (3 * T⁻¹ / 2)) ≤ _
  calc
    _ ≤ T ^ 2 * ((T / (2 * Real.pi)) * ((1 + Real.log 2 + 4 * Real.log T) / T ^ 4) *
        Real.exp (3 / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg T)
      exact mul_le_mul (mul_le_mul hcoef hfrac hcutlog hcoef0) he (Real.exp_pos _).le
        (mul_nonneg hcoef0 (div_nonneg hbase (pow_nonneg ht.le _)))
    _ = _ := by field_simp [ht.ne', Real.pi_ne_zero]

theorem scaledPrimeTail_fourthPower_tendsto {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun T : ℝ => scaledPrimeTail A T ⌈T ^ 4⌉₊) atTop (𝓝 0) := by
  have hi : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hu : Tendsto (fun T : ℝ =>
      Real.exp (3 / 2) / (2 * Real.pi) * ((1 + Real.log 2 + 4 * Real.log T) / T)) atTop (𝓝 0) := by
    convert (((hi.const_mul (1 + Real.log 2)).add (hl.const_mul 4)).const_mul
      (Real.exp (3 / 2) / (2 * Real.pi))) using 1
    · funext T
      dsimp
      ring
    · simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (max A 2)] with T hT
    have hAT := (le_max_left A 2).trans hT
    have ht := (le_max_right A 2).trans hT
    have hfour : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ (by linarith)
    have hlog := Real.log_nonneg (hfour.trans (Nat.le_ceil _))
    dsimp [scaledPrimeTail]
    positivity
  · filter_upwards [eventually_ge_atTop (max A 2)] with T hT
    exact scaledPrimeTail_fourthPower_le hA ((le_max_left A 2).trans hT)
      ((le_max_right A 2).trans hT)


/-- The truncation index may be prescribed as ceil(T⁴) uniformly over
cofinal heights, while the other sides and prefix remain exact. -/
theorem cofinal_fourthPower_reciprocal_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧ 2 ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧
      truncatedReciprocalScore A T ⌈T ^ 4⌉₊ + scaledPrimeTail A T ⌈T ^ 4⌉₊ < ε) ↔
        RiemannHypothesis := by
  rw [← cofinal_reciprocal_residual_iff_RH hA hb]
  have hindex {T : ℝ} (ht : 2 ≤ T) : 2 ≤ ⌈T ^ 4⌉₊ := by
    have hx : (2 : ℝ) ≤ (⌈T ^ 4⌉₊ : ℝ) :=
      calc
        (2 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ T ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
        _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hx
  constructor
  · intro h ε hε B
    obtain ⟨T, hB, hAT, ht, hg, hsmall⟩ := h ε hε B
    exact ⟨T, hB, hAT, hg, (scaled_residual_lt_iff_truncated hAT ε).mpr ⟨_, hindex ht, hsmall⟩⟩
  · intro h ε hε B
    obtain ⟨H, hH⟩ := eventually_atTop.mp
      ((scaledPrimeTail_fourthPower_tendsto hA.le).eventually_lt_const (by linarith : 0 < ε / 4))
    obtain ⟨T, hT, hAT, hg, hs⟩ := h (ε / 2) (by linarith) (max (max B 2) H)
    have ht := (le_max_right B 2).trans ((le_max_left (max B 2) H).trans hT)
    have hp := (abs_le.mp (abs_scaled_sub_truncated_le hAT (hindex ht))).1
    have he := hH T ((le_max_right (max B 2) H).trans hT)
    exact ⟨T, (le_max_left B 2).trans ((le_max_left (max B 2) H).trans hT),
      hAT, ht, hg, by linarith⟩

#print axioms cofinal_fourthPower_reciprocal_iff_RH

#print axioms cofinal_truncated_reciprocal_iff_RH

#print axioms tendsto_contourResidual_curvature
end RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
