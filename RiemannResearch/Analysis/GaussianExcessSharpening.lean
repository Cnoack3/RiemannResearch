/-
Adapted from Cnoack3/RiemannResearch at commit 5ad905ecfaded18dc1b3e190e1311f6acfa9db67.
Copyright (c) 2026 Christian Noack. Released under the Apache License, Version 2.0.
The reconstruction and integration proofs are modified to use the spare Taylor order.
Source modules: Analysis/MontgomeryReconstructedGapTests, GaussianGapReconstruction,
GaussianAbsoluteCollision, GaussianDistinctRootCollision and GaussianDistinctRootPrecision.
-/
import RiemannResearch.Analysis.GaussianDistinctRootPrecision

/-!
# Tighter error at the original calibrated Gaussian precision

The Taylor remainder uses order 2(J+1), whereas the ceiling which defines
J already meets the original logarithmic budget at order 2J. The two spare
powers give a factor of four without changing any observed statistic.
-/

noncomputable section
open MeasureTheory Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ActualZeroCollisionCertificate OrdinateCollisionCertificate MontgomeryPositiveGap

private theorem spare_taylor_budget (T u b : ℝ) :
    Real.log ((Ncount 0 T : ℝ) + 1) + |u| + 1 + (b + 2 * Real.log 2) ≤
    ((2 * (gapReconstructionOrder T u b + 1) : ℕ) : ℝ) * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < 2 * Real.log 2 := by positivity
  have h := (div_le_iff₀ hd).mp (Nat.le_ceil
    ((Real.log ((Ncount 0 T : ℝ) + 1) + |u| + 1 + b) / (2 * Real.log 2)))
  change _ ≤ (gapReconstructionOrder T u b : ℝ) * (2 * Real.log 2) at h
  push_cast
  linarith only [h]

/-- A comparison radius 4(|u|+1) makes the unchanged Taylor reconstruction
error decrease with the number of zero occurrences. -/
theorem ordinateSum_fourfold_radius_error (T u b : ℝ) :
    ‖ordinateSum T u - reconstructedOrdinateSum T u (gapReconstructionOrder T u b)‖ ≤
      Real.exp (-(2*b)) / (16 * ((Ncount 0 T : ℝ) + 1)) := by
  let N : ℝ := Ncount 0 T
  let J := gapReconstructionOrder T u b
  let n := 2 * (J + 1)
  let w := |u| + 1
  let v := 4*w
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN1 : 0 < N+1 := by linarith
  have hw : 0 < w := by dsimp [w]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have huv : |u| ≤ v := by dsimp [v,w]; linarith [abs_nonneg u]
  have hratio : |u| / v ≤ 1 / 4 := by
    apply (div_le_iff₀ hv).mpr
    dsimp [v,w]
    linarith
  have he : Real.cosh (v/2) - 1 ≤ Real.exp (2*w) := by
    have hn : Real.exp (-(2*w)) ≤ Real.exp (2*w) := Real.exp_le_exp.mpr (by linarith)
    rw [show v/2 = 2*w by dsimp [v]; ring, Real.cosh_eq]
    linarith
  have hsum : badWeightedSum T 0 (fun t => Real.cosh (v*t)-1) ≤
      (N+1)*Real.exp (2*w) := by
    apply (badCoshSum_le_count T 0 v hv.le).trans
    change N * _ ≤ _
    calc
      _ ≤ N * Real.exp (2*w) := mul_le_mul_of_nonneg_left he hN
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hquarter : (1 / 4 : ℝ)^n = Real.exp (-(2 * (n : ℝ)) * Real.log 2) := by
    rw [show -(2 * (n:ℝ)) * Real.log 2 = -((n:ℝ)*(Real.log 2+Real.log 2)) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
    simp only [one_div, inv_pow]
  have hn := spare_taylor_budget T u b
  change Real.log (N+1) + |u| + 1 + (b+2*Real.log 2) ≤ (n:ℝ)*Real.log 2 at hn
  rw [ordinate_sub_reconstructed]
  calc
    _ ≤ (|u|/v)^n * badWeightedSum T 0 (fun t => Real.cosh (v*t)-1) :=
      horizontalTaylorError_le_coshSum T u v J hv huv
    _ ≤ (|u|/v)^n * ((N+1)*Real.exp (2*w)) :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg (div_nonneg (abs_nonneg u) hv.le) _)
    _ ≤ (1/4:ℝ)^n * ((N+1)*Real.exp (2*w)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (abs_nonneg u) hv.le) hratio n)
        (by positivity)
    _ = Real.exp (-(2*(n:ℝ))*Real.log 2 + Real.log (N+1) + 2*w) := by
      rw [Real.exp_add (-(2*(n:ℝ))*Real.log 2 + Real.log (N+1)) (2*w),
          Real.exp_add (-(2*(n:ℝ))*Real.log 2) (Real.log (N+1)), Real.exp_log hN1, hquarter]
      ring
    _ ≤ Real.exp (-(2*b) - (4*Real.log 2 + Real.log (N+1))) := by
      apply Real.exp_le_exp.mpr
      dsimp [w]
      linarith only [hn]
    _ = _ := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hN1,
          show 4*Real.log 2 = (Real.log 2+Real.log 2)+(Real.log 2+Real.log 2) by ring,
          Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
      change _ = Real.exp (-(2*b)) / (16*(N+1))
      ring

/-- Unnormalized squared power, uniformly at every physical frequency. -/
theorem unnormalizedGapPower_fourfold_radius_error (T u b : ℝ) (hb : 0 ≤ b) :
    |‖ordinateSum T u‖^2 - ‖reconstructedOrdinateSum T u (gapReconstructionOrder T u b)‖^2|
      ≤ Real.exp (-(2*b)) / 8 := by
  let N : ℝ := Ncount 0 T
  let x := ‖ordinateSum T u‖
  let y := ‖reconstructedOrdinateSum T u (gapReconstructionOrder T u b)‖
  let e := Real.exp (-(2*b))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have he : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden : 0 < 16*(N+1) := by positivity
  have hd : |x-y| ≤ e / (16*(N+1)) :=
    (abs_norm_sub_norm_le _ _).trans (ordinateSum_fourfold_radius_error T u b)
  have he1 : e / (16*(N+1)) ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hx : x ≤ N := norm_ordinateSum_le_count T u
  have hxy : 0 ≤ x+y := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs : x+y ≤ 2*(N+1) := by linarith only [(abs_le.mp hd).1, hx, he1]
  change |x^2-y^2| ≤ e/8
  rw [sq_sub_sq, abs_mul, abs_of_nonneg hxy]
  calc
    _ ≤ 2*(N+1)*(e/(16*(N+1))) :=
      mul_le_mul hs hd (abs_nonneg _) (by positivity)
    _ = e/8 := by field_simp [show N+1 ≠ 0 by linarith]; ring

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.ordinateSum_fourfold_radius_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ordinateSum_fourfold_radius_error
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.unnormalizedGapPower_fourfold_radius_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unnormalizedGapPower_fourfold_radius_error

private theorem spare_cosine_gap_test (T L b C : ℝ) (hb : 0 ≤ b)
    (hpoint : ∀ u, |fullGapSpectrum T u - reconstructedGapSpectrum T u b| ≤ C)
    {w : ℝ → ℝ} (hw : Integrable w) :
    |(∑ p : Copies T, ∑ q : Copies T,
        cosineGapProbe w (L * (copyOrdinate T p - copyOrdinate T q))) / (Ncount 0 T : ℝ) -
      ∫ h : ℝ, reconstructedGapSpectrum T (2 * Real.pi * h * L) b * w h| ≤
        C * ∫ h : ℝ, |w h| := by
  let A := fun h : ℝ => fullGapSpectrum T (2 * Real.pi * h * L)
  let R := fun h : ℝ => reconstructedGapSpectrum T (2 * Real.pi * h * L) b
  obtain ⟨hIA, hpair⟩ := fullGapSpectrum_cosine_pairing T L hw
  obtain ⟨hIR, _⟩ := reconstructed_cosine_gap_test T L b hb hw
  have hID : Integrable (fun h => (A h - R h) * w h) := by
    apply (hIA.sub hIR).congr (Eventually.of_forall fun h => ?_)
    change A h * w h - R h * w h = (A h - R h) * w h
    ring
  rw [← hpair, ← integral_sub hIA hIR]
  change |∫ h : ℝ, A h * w h - R h * w h| ≤ _
  simp_rw [← sub_mul]
  calc
    _ ≤ ∫ h : ℝ, ‖(A h - R h) * w h‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ h : ℝ, C * |w h| := by
      apply integral_mono hID.norm (hw.norm.const_mul _)
      intro h
      change ‖(A h - R h) * w h‖ ≤ C * ‖w h‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hpoint (2 * Real.pi * h * L)) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

private theorem spare_factorial_cosine_gap_test (T L b C : ℝ) (hb : 0 ≤ b)
    (hpoint : ∀ u, |fullGapSpectrum T u - reconstructedGapSpectrum T u b| ≤ C)
    (hN : 0 < Ncount 0 T) {w : ℝ → ℝ} (hw : Integrable w) :
    |factorialCosineGapTest T L w -
      ((∫ h : ℝ, reconstructedGapSpectrum T (2 * Real.pi * h * L) b * w h) - cosineGapProbe w 0)| ≤
        C * ∫ h : ℝ, |w h| := by
  rw [factorialCosineGapTest_eq T L w hN, sub_sub_sub_cancel_right]
  exact spare_cosine_gap_test T L b C hb hpoint hw

private theorem spare_gaussianFactorialMoment {a T b C : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hN : 0 < Ncount 0 T)
    (hpoint : ∀ u, |fullGapSpectrum T u - reconstructedGapSpectrum T u b| ≤ C) :
    |gaussianFactorialMoment a T - (reconstructedGaussianPowerWithAllowance a T b - 1)| ≤
      C := by
  obtain ⟨hi, hm, hw⟩ := gaussianFrequencyWeight_spec ha
  have h := spare_factorial_cosine_gap_test T (Real.log T / (2 * Real.pi)) b C hb hpoint hN hi
  rw [factorialCosineGapTest] at h
  simp_rw [hw] at h
  rw [hm] at h
  simpa only [gaussianFactorialMoment_eq_sum, reconstructedGaussianPowerWithAllowance, mul_one,
    zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero] using h

private theorem spare_absolute_gaussian_split_error {a T b C : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hN : 0 < Ncount 0 T)
    (hpoint : ∀ u, |fullGapSpectrum T u - reconstructedGapSpectrum T u b| ≤ C) :
    |(actualCollision T : ℝ) - (Ncount 0 T : ℝ) + unequalGaussianTotal a T -
        (Ncount 0 T : ℝ) * (reconstructedGaussianPowerWithAllowance a T b - 1)| ≤
      (Ncount 0 T : ℝ) * C := by
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcol : (actualCollision T : ℝ) =
      (Ncount 0 T : ℝ) + (occurrenceExcess (copyOrdinate T) : ℝ) := by
    simp only [actualCollision, occurrenceCollision_eq_card_add_excess, card_copies, Nat.cast_add]
  have he := spare_gaussianFactorialMoment ha hb hN hpoint
  calc
    _ = |(Ncount 0 T : ℝ) * (gaussianFactorialMoment a T -
        (reconstructedGaussianPowerWithAllowance a T b - 1))| := by
      rw [gaussianFactorialMoment_split, hcol, unequalGaussianTotal]
      congr 1
      field_simp [hn]
      ring
    _ = (Ncount 0 T : ℝ) * |gaussianFactorialMoment a T -
        (reconstructedGaussianPowerWithAllowance a T b - 1)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

private theorem distinctRoot_error_of_absolute {T a C : ℝ}
    (herr : |(actualCollision T : ℝ) - (Ncount 0 T : ℝ) + unequalGaussianTotal a T -
      absoluteGaussianExcess a T| ≤ C) :
    |distinctRootGaussianMass a T - reconstructedDistinctRootMass a T| ≤ C := by
  have hs := actualCollision_eq_rootDiagonal_add T
  rw [multiplicityCollision_eq_count_add_excess] at hs
  have hc : multiplicityCount (cutoff T) zeroMult = Ncount 0 T := (count_eq_sum T).symm
  rw [hc] at hs
  have hs' := congrArg (fun n : ℕ => (n : ℝ)) hs
  simp only [Nat.cast_add] at hs'
  rw [distinctRootGaussianMass, reconstructedDistinctRootMass]
  convert herr using 2
  linarith

theorem reconstructedDistinctRoot_inverseCountSq_error {T a : ℝ}
    (hN : 0 < Ncount 0 T) (ha : 0 < a) :
    |distinctRootGaussianMass a T - reconstructedDistinctRootMass a T| ≤
      1 / (1152 * (Ncount 0 T : ℝ)^2) := by
  let b := gaussianCollisionAllowance T
  let N : ℝ := Ncount 0 T
  have hn : 0 < N := by
    dsimp only [N]
    exact_mod_cast hN
  have hb : 0 ≤ b := gaussianCollisionAllowance_nonneg hN
  have hpoint (u : ℝ) :
      |fullGapSpectrum T u - reconstructedGapSpectrum T u b| ≤ (Real.exp (-(2*b)) / 8) / N := by
    unfold fullGapSpectrum reconstructedGapSpectrum
    rw [← sub_div, ← OrdinateCollisionCertificate.occurrenceAmplitude_normSq,
      ActualZeroCollisionCertificate.actual_occurrenceAmplitude, Complex.normSq_eq_norm_sq,
      abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (unnormalizedGapPower_fourfold_radius_error T u b hb) hn.le
  have h := spare_absolute_gaussian_split_error ha hb hN hpoint
  apply distinctRoot_error_of_absolute
  apply h.trans_eq
  change N * ((Real.exp (-(2*b)) / 8) / N) = 1 / (1152*N^2)
  have hlog : b = Real.log (12*N) := rfl
  rw [hlog, show -(2 * Real.log (12*N)) = -(Real.log (12*N) + Real.log (12*N)) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log (by positivity : 0 < 12*N)]
  field_simp [hn.ne']
  <;> ring

theorem calibratedSineRootExcess_inverseCountSq {T : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T) :
    |calibratedSineRootExcess T - (distinctRootCollisionCount T : ℝ)| ≤
      1 / 8 + 1 / (1152 * (Ncount 0 T : ℝ)^2) := by
  let a := distinctRootGaussianPrecision T
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨hm, hu⟩ := distinctRootGaussianPrecision_bounds hT hN
  obtain ⟨hl, hr⟩ := abs_le.mp (reconstructedDistinctRoot_inverseCountSq_error hN ha)
  rw [distinctRootGaussianMass] at hl hr
  have hm0 := mul_nonneg (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))
    (sinePalmGaussianMass_nonneg a)
  have hu0 := unequalGaussianTotal_nonneg a T
  change |reconstructedDistinctRootMass a T - _ - _| ≤ _
  change (Ncount 0 T : ℝ) * sinePalmGaussianMass a ≤ 1 / 8 at hm
  change unequalGaussianTotal a T ≤ 1 / 8 at hu
  exact abs_le.mpr ⟨by linarith only [hr, hu0, hm], by linarith only [hl, hu, hm0]⟩

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.calibratedSineRootExcess_inverseCountSq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms calibratedSineRootExcess_inverseCountSq
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.reconstructedDistinctRoot_inverseCountSq_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reconstructedDistinctRoot_inverseCountSq_error

end RiemannResearch.Analysis.ActualZeroOrdinate
