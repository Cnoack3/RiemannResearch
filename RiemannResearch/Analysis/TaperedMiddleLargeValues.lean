/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSlopeTwoFiniteLargeValues
import RiemannResearch.Analysis.DyadicInversePointwise
import RiemannResearch.Analysis.SparseMiddleDivisorEnergy
import RiemannResearch.Analysis.SparseMiddleMixedMoment
import Mathlib.Tactic

/-!
# A shorter large-values test for the tapered middle inverse

The catalogue's critical-line fourth moment for zeta and the pointwise bounds
for the same Dirichlet inverse give a uniform fourth moment of order S^3.01
for the full middle signal. This suffices for the large first moment after
testing through S^0.535. Compare the four-thirds route in
`RH/DyadicInverseDetectorEndpoint.md`, (4).
-/

noncomputable section
open Set MeasureTheory Filter
namespace RiemannResearch.Analysis.InghamInverse
open DirichletMeanSquare

/-- The original middle with the normalized tapered Möbius mollifier. -/
abbrev taperedCriticalMiddle (D : ℝ → ℕ) (w : ℝ → ℕ → ℂ)
    (hD : ∀ S, 1 ≤ D S) (h1 : ∀ S, w S 1 = 1) : ℝ → ℝ → ℂ :=
  criticalInverseMiddle D (fun S => taperedMobiusMollifier (D S) (w S))
    (fun S => taperedMobiusMollifier_one (hD S) (h1 S))

/-- Uniform physical fourth moment for the complete tapered middle. Only the
coefficient plateau and short mollifier support enter the implied constant. -/
theorem tapered_middle_fourth_for_large_values {plateauExponent : ℝ} (hPlateau : 0 < plateauExponent) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (D : ℝ → ℕ) (w : ℝ → ℕ → ℂ)
      (hD : ∀ S, 1 ≤ D S) (h1 : ∀ S, w S 1 = 1) (S : ℝ), 1 ≤ S →
      (D S : ℝ) ≤ S ^ (1 / 1000 : ℝ) → ⌊S ^ plateauExponent⌋₊ ≤ D S →
      (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w S n = 1) → (∀ n, ‖w S n‖ ≤ 1) →
      (∫ t, ‖taperedCriticalMiddle D w hD h1 S t‖ ^ 4 ∂detectorMeasure S) ≤
        B * S ^ (301 / 100 : ℝ) := by
  obtain ⟨C, hC, hq⟩ := tapered_detector_inverse_subpower_of_pos plateauExponent (1 / 1000) hPlateau (by norm_num)
  obtain ⟨E, hE, hz⟩ := critical_zeta_fourth_dyadic_small_power
  refine ⟨(8 * C) ^ 4 * E, by positivity, ?_⟩
  intro D w hD h1 S hS hDS hpl hflat hw
  have hs := zero_lt_one.trans_le hS
  let m := taperedMobiusMollifier (D S) (w S)
  let q := detectorInverse m (taperedMobiusMollifier_one (hD S) (h1 S))
  let U := ⌊S ^ (53 / 100 : ℝ)⌋₊
  let R := ⌊S⌋₊ - ⌊S ^ (84 / 100 : ℝ)⌋₊
  let ζ := fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + Complex.I * t)
  let L := (8 * C) * S ^ (1003 / 2000 : ℝ)
  have hU : (U : ℝ) ≤ S := calc
    _ ≤ S ^ (53 / 100 : ℝ) := Nat.floor_le (by positivity)
    _ ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
    _ = S := Real.rpow_one _
  have hR : (R : ℝ) ≤ S :=
    (show (R : ℝ) ≤ (⌊S⌋₊ : ℕ) by exact_mod_cast Nat.sub_le ⌊S⌋₊ ⌊S ^ (84 / 100 : ℝ)⌋₊).trans
      (Nat.floor_le hs.le)
  have hM (t : ℝ) : ‖tailPartial m (1 / 2) 0 (D S) t‖ ≤ 2 * S ^ (1 / 2000 : ℝ) := by
    have h := short_mollifier_sqrt_norm_le m (D S) (B := 1) zero_le_one
      (fun n _ _ => taper_norm_le_one _ hw n) t
    have hd := Real.sqrt_le_sqrt hDS
    rw [Real.sqrt_eq_rpow (S ^ (1 / 1000 : ℝ)), ← Real.rpow_mul hs.le, show (1 / 1000 : ℝ) * (1 / 2) = 1 / 2000 by norm_num] at hd
    linarith only [h, hd]
  have hQ (N : ℕ) (hN : (N : ℝ) ≤ S) (t : ℝ) :
      ‖tailPartial q (1 / 2) 0 N t‖ ≤ 2 * (C * S ^ (1 / 1000 : ℝ)) * S ^ (1 / 2 : ℝ) := by
    have hcoeff (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
        ‖q n‖ ≤ C * S ^ (1 / 1000 : ℝ) := by
      have hnS : (n : ℝ) ≤ S := (show (n : ℝ) ≤ N by exact_mod_cast hnN).trans hN
      exact (hq S (D S) n (w S) (hD S) (h1 S) hS hpl hflat hw hn.ne' hnS).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnS (by norm_num)) hC.le)
    apply (short_mollifier_sqrt_norm_le q N (by positivity) hcoeff t).trans
    rw [← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) (by positivity)
  have hpoint (t : ℝ) : ‖taperedCriticalMiddle D w hD h1 S t‖ ≤ ‖ζ t‖ * L := by
    change ‖ζ t * tailPartial m (1 / 2) 0 (D S) t *
      (tailPartial q (1 / 2) 0 R t - tailPartial q (1 / 2) 0 U t)‖ ≤ _
    rw [norm_mul, norm_mul]
    have hblock := (norm_sub_le _ _).trans (add_le_add (hQ R hR t) (hQ U hU t))
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)) hblock
      (norm_nonneg _) (by positivity)).trans
    have hp : S ^ (1 / 2000 : ℝ) * (S ^ (1 / 1000 : ℝ) * S ^ (1 / 2 : ℝ)) =
        S ^ (1003 / 2000 : ℝ) := by rw [← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num
    dsimp [L]
    rw [← hp]
    exact le_of_eq (by ring)
  have hi : Integrable (fun t => ‖ζ t‖ ^ 4 * L ^ 4) (detectorMeasure S) :=
    ((InghamMollifier.continuous_critical_zeta.norm.pow 4).mul continuous_const).integrableOn_Icc
  have hmoment : (∫ t, ‖ζ t‖ ^ 4 ∂detectorMeasure S) ≤ E * S ^ (10004 / 10000 : ℝ) := by
    change (∫ t in Icc (2 * S / 3) (3 * S), ‖ζ t‖ ^ 4) ≤ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith only [hs])]
    exact hz S hS
  have hLpow : L ^ 4 = (8 * C) ^ 4 * S ^ (1003 / 500 : ℝ) := by
    dsimp [L]
    rw [mul_pow, ← Real.rpow_natCast (S ^ _) 4, ← Real.rpow_mul hs.le]
    norm_num
  calc
    _ ≤ ∫ t, ‖ζ t‖ ^ 4 * L ^ 4 ∂detectorMeasure S := by
      apply integral_mono_of_nonneg (.of_forall fun _ => by positivity) hi
      filter_upwards with t
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hpoint t) 4
    _ = (∫ t, ‖ζ t‖ ^ 4 ∂detectorMeasure S) * L ^ 4 := integral_mul_const _ _
    _ ≤ (E * S ^ (10004 / 10000 : ℝ)) * L ^ 4 := mul_le_mul_of_nonneg_right hmoment (by positivity)
    _ = ((8 * C) ^ 4 * E) * (S ^ (10004 / 10000 : ℝ) * S ^ (1003 / 500 : ℝ)) := by
      rw [hLpow]; ring
    _ ≤ _ := by
      rw [← Real.rpow_add hs]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS (by norm_num)) (by positivity)

/-- A uniform fourth moment of size S^3.01 shortens the finite weak-square
test to S^0.535 for every detector scale V through S^0.3. -/
theorem middleQuarticCost_le_of_shorter_levels {S A B : ℝ} (hS : 1 ≤ S)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {g : ℝ → ℂ} (hg : Continuous g)
    (h4 : (∫ t, ‖g t‖ ^ 4 ∂detectorMeasure S) ≤ B * S ^ (301 / 100 : ℝ))
    (hweak : ∀ z ∈ Icc 1 (S ^ (107 / 200 : ℝ)),
      (detectorMeasure S).real {t | z < ‖g t‖} ≤ A * S / z ^ 2)
    {V : ℝ} (hV : V ∈ Icc 1 (S ^ (3 / 10 : ℝ))) :
    middleQuarticCost S g V ≤ (Real.pi * (A + 3) + (3 * A + B)) * (S / V ^ 2) := by
  have hs := zero_lt_one.trans_le hS
  have hv := zero_lt_one.trans_le hV.1
  let Z := S ^ (107 / 200 : ℝ)
  let Y := S ^ (77 / 100 : ℝ)
  have hZ : 0 < Z := Real.rpow_pos_of_pos hs _
  have hY : 0 < Y := Real.rpow_pos_of_pos hs _
  have hVZ : V ≤ Z := hV.2.trans (Real.rpow_le_rpow_of_exponent_le hS (by norm_num))
  have hYV : Y * V ≤ Z ^ 2 := calc
    _ ≤ Y * S ^ (3 / 10 : ℝ) := mul_le_mul_of_nonneg_left hV.2 hY.le
    _ = Z ^ 2 := by
      dsimp [Y, Z]; rw [← Real.rpow_add hs, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hSV : S ^ (301 / 100 : ℝ) * V ≤ S * Y ^ 3 := calc
    _ ≤ S ^ (301 / 100 : ℝ) * S ^ (3 / 10 : ℝ) := mul_le_mul_of_nonneg_left hV.2 (by positivity)
    _ = S * Y ^ 3 := by
      dsimp [Y]
      rw [← Real.rpow_add hs, ← Real.rpow_natCast (S ^ _) 3, ← Real.rpow_mul hs.le]
      conv_rhs => lhs; rw [← Real.rpow_one S]
      rw [← Real.rpow_add hs]; norm_num
  apply middleQuarticCost_le_of_firstMoment hS hA hg hV.1
    (fun z hz => hweak z ⟨hz.1, hz.2.trans hVZ⟩)
  let m := fun t => ‖g t‖ ^ 4 / Y ^ 3
  have hm : Integrable m (detectorMeasure S) := (hg.norm.pow 4).integrableOn_Icc.div_const _
  have hlarge (t : ℝ) (ht : Y < ‖g t‖) : ‖g t‖ ≤ m t := by
    apply (le_div_iff₀ (pow_pos hY 3)).mpr
    calc
      _ ≤ ‖g t‖ * ‖g t‖ ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hY.le ht.le 3) (norm_nonneg _)
      _ = _ := by ring
  have ht := firstMoment_tail_of_capped_weak_square (detectorMeasure S) hg.norm.measurable
    (fun t => norm_nonneg _) hm (fun t => div_nonneg (by positivity) (pow_nonneg hY.le _))
    hv hVZ hY.le (mul_nonneg hA hs.le) hlarge
    (fun z hz => hweak z ⟨hV.1.trans hz.1, hz.2⟩)
  have hprob : A * S / Z ^ 2 * Y ≤ A * S / V := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos hZ) hv).mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hYV (mul_nonneg hA hs.le)
  have hfar : (∫ t, m t ∂detectorMeasure S) ≤ B * S / V := by
    change (∫ t, ‖g t‖ ^ 4 / Y ^ 3 ∂detectorMeasure S) ≤ _
    rw [integral_div]
    apply (div_le_div_of_nonneg_right h4 (pow_nonneg hY.le _)).trans
    apply (div_le_div_iff₀ (pow_pos hY 3) hv).mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSV hB
  calc
    _ ≤ 2 * (A * S) / V + A * S / V + B * S / V :=
      ht.trans (add_le_add (add_le_add le_rfl hprob) hfar)
    _ = _ := by ring

end RiemannResearch.Analysis.InghamInverse

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open InghamInverse

/-- For the site's tapered family, testing dyadic amplitudes only through S^0.535
suffices. The fourth moment used above that range is supplied by the repository. -/
theorem uniformSelbergDensity_two_of_tapered_middle_levels
    (D : ℝ → ℕ) (w : ℝ → ℕ → ℂ) (hD : ∀ S, 1 ≤ D S) (h1 : ∀ S, w S 1 = 1)
    {plateauExponent A : ℝ} (hPlateau : 0 < plateauExponent) (hA : 0 ≤ A)
    (htaper : ∀ᶠ S : ℝ in detectorDyadicHeights, (D S : ℝ) ≤ S ^ (1 / 1000 : ℝ) ∧
      ⌊S ^ plateauExponent⌋₊ ≤ D S ∧ (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w S n = 1) ∧ ∀ n, ‖w S n‖ ≤ 1)
    (hmesh : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ n : ℕ, (2 : ℝ) ^ n ≤ S ^ (107 / 200 : ℝ) →
      (detectorMeasure S).real {t | (2 : ℝ) ^ n < ‖taperedCriticalMiddle D w hD h1 S t‖} ≤
        A * S / ((2 : ℝ) ^ n) ^ 2)
    (hrect : MiddleQuarticContourComparison (4 / 5) (taperedCriticalMiddle D w hD h1))
    (hfar : ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (4 / 5 : ℝ) 1,
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ))) : UniformSelbergDensity 2 := by
  obtain ⟨B, hB, hfour⟩ := tapered_middle_fourth_for_large_values hPlateau
  apply uniformSelbergDensity_two_of_compact_dyadic_far (b := (4 / 5 : ℝ)) (by norm_num) _ hfar
  apply compact_dyadic_oneLog_of_middleQuarticCost (by norm_num) hrect
    (A := Real.pi * (4 * A + 3) + (3 * (4 * A) + B)) (by positivity)
  have hlarge : ∀ᶠ S : ℝ in detectorDyadicHeights, 1 ≤ S :=
    (eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_left
  filter_upwards [hlarge, htaper, hmesh] with S hS hshape hlevels
  intro V hV
  rw [show (4 / 5 : ℝ) - 1 / 2 = 3 / 10 by norm_num] at hV
  have hall := finite_weak_square_of_dyadic_levels (detectorMeasure S)
    (fun t => ‖taperedCriticalMiddle D w hD h1 S t‖) (mul_nonneg hA (zero_le_one.trans hS)) hlevels
  apply middleQuarticCost_le_of_shorter_levels hS (A := 4 * A) (by positivity) hB
    (continuous_criticalInverseMiddle _ _ _ S)
    (hfour D w hD h1 S hS hshape.1 hshape.2.1 hshape.2.2.1 hshape.2.2.2) _ hV
  intro z hz
  simpa only [mul_assoc] using hall z hz

end RiemannResearch.Analysis.ActualZeroOrdinate
