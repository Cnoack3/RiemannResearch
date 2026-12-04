import RiemannResearch.Analysis.OscillatoryPrimeRectangleTail
import RiemannResearch.Analysis.SignedMellinContourCurvature
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribed reciprocal-height Mellin cutoffs

The right edge is truncated through the inclusive integer cutoff. Subtracting
the two scores preserves the exact signed tail and cancels the inverse prefix.
The cofinal test inherits the regular-height and analytic-multiplicity
conventions of the full signed Mellin detector.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
open ActualZeroOrdinate

def oscillatoryTailFactor : ℝ := 2 * Real.exp (3 / 4) / Real.pi

def chebyshevTailFactor : ℝ := 4 * (Real.log 4 + 4) * Real.exp (3 / 4) / Real.pi

private theorem oscillatoryTailFactor_nonneg : 0 ≤ oscillatoryTailFactor := by
  unfold oscillatoryTailFactor
  positivity

private theorem chebyshevTailFactor_nonneg : 0 ≤ chebyshevTailFactor := by
  have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  unfold chebyshevTailFactor
  positivity

/-- The prefix cancels exactly. The right-hand rectangle difference is
the signed series of `primeRectangle_sub_truncated`. -/
theorem scaled_sub_truncated_eq_rectangle (A T : ℝ) (X : ℕ) :
    T ^ 2 * contourResidual A T T⁻¹ - truncatedReciprocalScore A T X =
      T ^ 2 * (primeRectangleAmplitude A T T⁻¹ - truncatedPrimeRectangle X A T T⁻¹).re := by
  simp only [contourResidual, truncatedReciprocalScore, Complex.sub_re]
  ring

/-- After the T² scaling, both explicit radii enclose the same error. -/
theorem abs_scaled_sub_truncated_oscillatory_le {A T : ℝ} (hAT : A ≤ T) (hT : 2 ≤ T)
    {X : ℕ} (hX : 2 ≤ X) :
    |T ^ 2 * contourResidual A T T⁻¹ - truncatedReciprocalScore A T X| ≤
      min (oscillatoryTailFactor * T ^ 2 / X)
        (chebyshevTailFactor * T ^ 2 / ((X : ℝ) * Real.log X)) := by
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  let a : ℝ := 4 / (X : ℝ)
  let b : ℝ := 8 * (Real.log 4 + 4) / ((X : ℝ) * Real.log X)
  let p := Real.exp (3 / 4) / (2 * Real.pi)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hrect := norm_primeRectangle_reciprocal_tail_le hAT hT hX
  rw [scaled_sub_truncated_eq_rectangle, abs_mul, abs_of_nonneg (sq_nonneg T)]
  have hle : |(primeRectangleAmplitude A T T⁻¹ - truncatedPrimeRectangle X A T T⁻¹).re| ≤
      p * min a b := (Complex.abs_re_le_norm _).trans hrect
  apply le_min
  · calc
      _ ≤ T ^ 2 * (p * a) := mul_le_mul_of_nonneg_left
        (hle.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)) (sq_nonneg _)
      _ = _ := by
        dsimp [a, p, oscillatoryTailFactor]
        field_simp [hx0.ne', Real.pi_ne_zero]
        ring
  · calc
      _ ≤ T ^ 2 * (p * b) := mul_le_mul_of_nonneg_left
        (hle.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)) (sq_nonneg _)
      _ = _ := by
        dsimp [b, p, chebyshevTailFactor]
        field_simp [hx0.ne', hl.ne', Real.pi_ne_zero]
        ring

/-- Stopping immediately before X omits n = X. -/
theorem abs_scaled_sub_truncated_before_le {A T : ℝ} (hAT : A ≤ T) (hT : 2 ≤ T)
    {X : ℕ} (hX : 3 ≤ X) :
    |T ^ 2 * contourResidual A T T⁻¹ - truncatedReciprocalScore A T (X - 1)| ≤
      oscillatoryTailFactor * T ^ 2 / ((X : ℝ) - 1) := by
  have h := abs_scaled_sub_truncated_oscillatory_le hAT hT (show 2 ≤ X - 1 by omega)
  simpa only [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one] using h.trans (min_le_left _ _)

private theorem scaled_div_le {c t d s : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hs : 0 < s)
    (h : t * s ≤ d) : c * t / d ≤ c / s :=
  (div_le_div_iff₀ hd hs).2 (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hc)

/-- The elementary radius at the prescribed ceiling plus one. -/
theorem reciprocal_error_nearlyQuadratic_le {A T : ℝ} (hAT : A ≤ T) (hT : 2 ≤ T) :
    |T ^ 2 * contourResidual A T T⁻¹ - truncatedReciprocalScore A T (⌈T ^ 2 * Real.log T⌉₊ + 1)| ≤
      oscillatoryTailFactor / Real.log T := by
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hy := mul_pos (pow_pos ht 2) hl
  let X : ℕ := ⌈T ^ 2 * Real.log T⌉₊ + 1
  have hX : 2 ≤ X := by
    have h := Nat.ceil_pos.mpr hy
    dsimp [X]
    omega
  have hx : T ^ 2 * Real.log T ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact ((abs_scaled_sub_truncated_oscillatory_le hAT hT hX).trans (min_le_left _ _)).trans
    (scaled_div_le oscillatoryTailFactor_nonneg (hy.trans_le hx) hl hx)

/-- At ceil(T²) the Chebyshev enclosure decays as 1/(2 log T). -/
theorem reciprocal_error_quadratic_le {A T : ℝ} (hAT : A ≤ T) (hT : 2 ≤ T) :
    |T ^ 2 * contourResidual A T T⁻¹ - truncatedReciprocalScore A T ⌈T ^ 2⌉₊| ≤
      chebyshevTailFactor / (2 * Real.log T) := by
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hs := pow_pos ht 2
  let X := ⌈T ^ 2⌉₊
  have hx : T ^ 2 ≤ (X : ℝ) := Nat.le_ceil _
  have htX : T ≤ (X : ℝ) := (by nlinarith [sq_nonneg (T - 1)] : T ≤ T ^ 2).trans hx
  have hX : 2 ≤ X := by exact_mod_cast hT.trans htX
  have hlog : 2 * Real.log T ≤ Real.log X := by
    simpa [Real.log_pow] using Real.log_le_log hs hx
  have hp : 0 < 2 * Real.log T := by positivity
  have hden := mul_le_mul hx hlog hp.le (hs.trans_le hx).le
  exact ((abs_scaled_sub_truncated_oscillatory_le hAT hT hX).trans (min_le_right _ _)).trans
    (scaled_div_le chebyshevTailFactor_nonneg ((mul_pos hs hp).trans_le hden) hp hden)

/-- A logarithmically subquadratic cutoff with a vanishing explicit radius. -/
theorem reciprocal_error_subquadratic_le {A T : ℝ} (hAT : A ≤ T) (hT : 2 ≤ T) :
    |T ^ 2 * contourResidual A T T⁻¹ -
      truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊| ≤
        chebyshevTailFactor / Real.sqrt (Real.log T) := by
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  let s := Real.sqrt (Real.log T)
  have hs : 0 < s := Real.sqrt_pos.2 hl
  have hs2 : s ^ 2 = Real.log T := Real.sq_sqrt hl.le
  have hsT : s ≤ T := (Real.sqrt_le_iff).2
    ⟨ht.le, by nlinarith [Real.log_le_sub_one_of_pos ht, sq_nonneg (T - 1)]⟩
  let X := ⌈T ^ 2 / s⌉₊
  have hx : T ^ 2 / s ≤ (X : ℝ) := Nat.le_ceil _
  have htX : T ≤ (X : ℝ) :=
    ((le_div_iff₀ hs).2 (by nlinarith [mul_le_mul_of_nonneg_left hsT ht.le])).trans hx
  have hX : 2 ≤ X := by exact_mod_cast hT.trans htX
  have hden : T ^ 2 * s ≤ (X : ℝ) * Real.log X := calc
    _ = T ^ 2 / s * s ^ 2 := by field_simp [hs.ne']
    _ ≤ _ := by
      rw [hs2]
      exact mul_le_mul hx (Real.log_le_log ht htX) hl.le (ht.trans_le htX).le
  exact ((abs_scaled_sub_truncated_oscillatory_le hAT hT hX).trans (min_le_right _ _)).trans
    (scaled_div_le chebyshevTailFactor_nonneg ((mul_pos (pow_pos ht 2) hs).trans_le hden) hs hden)

/-- The first argument fixes the empty lower cutoff. Every upper height in
the certificate is regular and the bound is absolute after scaling by T². -/
def CofinalReciprocalCertificate (A : ℝ) (X : ℝ → ℕ) (radius : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧ 2 ≤ T ∧
    (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧
    truncatedReciprocalScore A T (X T) + radius T < ε

/-- A uniform eventual radius tending to zero transfers the full residual
criterion to any prescribed inclusive right-edge cutoff. -/
theorem cofinal_prescribed_reciprocal_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (X : ℝ → ℕ) (radius : ℝ → ℝ)
    (herr : ∀ᶠ T : ℝ in atTop, A ≤ T →
      |T ^ 2 * contourResidual A T T⁻¹ - truncatedReciprocalScore A T (X T)| ≤ radius T)
    (hr : Tendsto radius atTop (𝓝 0)) :
    CofinalReciprocalCertificate A X radius ↔ RiemannHypothesis := by
  rw [← cofinal_reciprocal_residual_iff_RH hA hb]
  obtain ⟨H, hH⟩ := eventually_atTop.mp herr
  constructor
  · intro h ε hε B
    obtain ⟨T, hB, hAT, _, hg, hs⟩ := h ε hε (max B H)
    have he := (abs_le.mp (hH T ((le_max_right B H).trans hB) hAT)).2
    exact ⟨T, (le_max_left B H).trans hB, hAT, hg, by linarith⟩
  · intro h ε hε B
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((hr.eventually_lt_const
      (show (0 : ℝ) < ε / 4 by linarith)).and (eventually_ge_atTop (2 : ℝ)))
    obtain ⟨T, hT, hAT, hg, hs⟩ := h (ε / 2) (by linarith) (max B (max H K))
    have hHK := (le_max_right B (max H K)).trans hT
    have he := (abs_le.mp (hH T ((le_max_left H K).trans hHK) hAT)).1
    obtain ⟨hrT, ht⟩ := hK T ((le_max_right H K).trans hHK)
    exact ⟨T, (le_max_left B (max H K)).trans hT, hAT, ht, hg, by linarith⟩

/-- Any eventual cutoff with T² / (X log X) tending to zero has an explicit
Chebyshev radius for the full cofinal criterion. -/
theorem cofinal_chebyshev_reciprocal_iff_RH_of_growth {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (X : ℝ → ℕ) (hX : ∀ᶠ T : ℝ in atTop, 2 ≤ X T)
    (hgrowth : Tendsto (fun T : ℝ => T ^ 2 / ((X T : ℝ) * Real.log (X T))) atTop (𝓝 0)) :
    CofinalReciprocalCertificate A X
      (fun T => chebyshevTailFactor * T ^ 2 / ((X T : ℝ) * Real.log (X T))) ↔
      RiemannHypothesis := by
  apply cofinal_prescribed_reciprocal_iff_RH hA hb
  · filter_upwards [eventually_ge_atTop (2 : ℝ), hX] with T ht hx hAT
    exact (abs_scaled_sub_truncated_oscillatory_le hAT ht hx).trans (min_le_right _ _)
  · simpa only [mul_div_assoc, mul_zero] using hgrowth.const_mul chebyshevTailFactor

/-- The nearly quadratic prescribed cutoff with its elementary radius. -/
theorem cofinal_nearlyQuadratic_reciprocal_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    CofinalReciprocalCertificate A (fun T => ⌈T ^ 2 * Real.log T⌉₊ + 1)
      (fun T => oscillatoryTailFactor / Real.log T) ↔ RiemannHypothesis := by
  apply cofinal_prescribed_reciprocal_iff_RH hA hb
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT hAT
    exact reciprocal_error_nearlyQuadratic_le hAT hT
  · exact (tendsto_const_nhds (x := oscillatoryTailFactor)).div_atTop Real.tendsto_log_atTop

/-- Chebyshev's unconditional bound supplies the radius for ceil(T²). -/
theorem cofinal_quadratic_reciprocal_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    CofinalReciprocalCertificate A (fun T => ⌈T ^ 2⌉₊)
      (fun T => chebyshevTailFactor / (2 * Real.log T)) ↔ RiemannHypothesis := by
  apply cofinal_prescribed_reciprocal_iff_RH hA hb
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT hAT
    exact reciprocal_error_quadratic_le hAT hT
  · simpa only [div_div] using
      (tendsto_const_nhds (x := chebyshevTailFactor / 2)).div_atTop Real.tendsto_log_atTop

theorem cofinal_subquadratic_reciprocal_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    CofinalReciprocalCertificate A (fun T => ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊)
      (fun T => chebyshevTailFactor / Real.sqrt (Real.log T)) ↔ RiemannHypothesis := by
  apply cofinal_prescribed_reciprocal_iff_RH hA hb
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT hAT
    exact reciprocal_error_subquadratic_le hAT hT
  · exact (tendsto_const_nhds (x := chebyshevTailFactor)).div_atTop
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)

/-- The ceiling still gives o(T²) indices in the last criterion. -/
theorem subquadraticCutoff_div_sq_tendsto :
    Tendsto (fun T : ℝ => (⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ : ℝ) / T ^ 2) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun T : ℝ => 1 / Real.sqrt (Real.log T)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hi : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
  have h₂ : Tendsto (fun T : ℝ => 1 / T ^ 2) atTop (𝓝 0) := by
    simpa only [div_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hi.pow 2
  have hu := h₁.add h₂
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    have ht : 0 < T := by linarith
    have hs := Real.sqrt_pos.2 (Real.log_pos (show 1 < T by linarith))
    have he := (Nat.ceil_lt_add_one (div_nonneg (sq_nonneg T) hs.le)).le
    refine (div_le_div_of_nonneg_right he (sq_nonneg T)).trans (le_of_eq ?_)
    change (T ^ 2 / Real.sqrt (Real.log T) + 1) / T ^ 2 =
      1 / Real.sqrt (Real.log T) + 1 / T ^ 2
    rw [add_div, div_right_comm (T ^ 2) (Real.sqrt _) (T ^ 2), div_self (pow_ne_zero _ ht.ne')]

#print axioms cofinal_nearlyQuadratic_reciprocal_iff_RH
#print axioms cofinal_quadratic_reciprocal_iff_RH
#print axioms cofinal_subquadratic_reciprocal_iff_RH

end RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
