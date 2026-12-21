/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.DiagonalHaarCollisions
import RiemannResearch.Analysis.DiagonalFMZSquareTail
import RiemannResearch.Analysis.FourierWeakTail
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Moving Fourier tests on the prime diagonal

Source: the Compact Orbit question about infinite diagonal Parseval.
Keep the complex sum inside each frequency before estimating. The
height-dependent bound only uses a truncated range of tail thresholds
and allows the index-to-frequency assignment to change at each height.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw

local instance movingDiagonalTorusMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance movingDiagonalTorusBorel : BorelSpace PrimeTorus := ⟨rfl⟩
local instance movingDiagonalPairMeasurable : MeasurableSpace (PrimeTorus × PrimeTorus) := borel _
local instance movingDiagonalPairBorel : BorelSpace (PrimeTorus × PrimeTorus) := ⟨rfl⟩
open RiemannResearch.Fourier

/-- The square condition is also necessary for distinct restricted modes. -/
theorem diagonalHaar_summable_iff {ι : Type*} (s t : ι → PrimeWord)
    (hi : Function.Injective (fun i => wordFrequency (s i ++ t i))) (c : ι → ℂ) :
    Summable (fun i => c i • pairWordL2 (s i) (t i)) ↔ Summable (fun i => ‖c i‖ ^ 2) :=
  (pairWordL2_orthonormal s t hi).orthogonalFamily.summable_iff_norm_sq_summable c

/-- Exact synthesis with an arbitrary bounded multiplier. The absolute
masses only govern summability of the ungrouped series. The energy sees
the signed totals, which may vanish even for a very large mode. -/
theorem diagonalHaar_multiplier_exact {α ι : Type*} [DecidableEq ι]
    (s t : ι → PrimeWord) (hi : Function.Injective (fun i => wordFrequency (s i ++ t i)))
    (m : α → ι) (a : α → ℂ) (D : ι → ℂ) {B : ℝ} (hD : ∀ i, ‖D i‖ ≤ B)
    (ha : ∀ i, Summable (fun j => ‖inMode m a i j‖))
    (hs : Summable (fun i => (∑' j, ‖inMode m a i j‖) ^ 2)) :
    let b := fun i => ∑' j, inMode m a i j
    let v := fun i => pairWordL2 (s i) (t i)
    let c := fun j => (a j * D (m j)) • v (m j)
    HasSum c (∑' i, (b i * D i) • v i) ∧
      ‖∑' j, c j‖ ^ 2 = ∑' i, ‖b i‖ ^ 2 * ‖D i‖ ^ 2 := by
  intro b v c
  let d := fun j => a j * D (m j)
  have he (i : ι) (j : α) : inMode m d i j = inMode m a i j * D i := by
    by_cases h : m j = i <;> simp [d, inMode, h]
  have habs (i : ι) : Summable (fun j => ‖inMode m d i j‖) := by
    simp only [he, norm_mul]
    exact (ha i).mul_right _
  have hsq : Summable (fun i => (∑' j, ‖inMode m d i j‖) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hs.mul_right (B ^ 2))
    intro i
    simp only [he, norm_mul, tsum_mul_right, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD i) 2) (sq_nonneg _)
  have h := diagonalHaar_parseval_collisions s t hi m d habs hsq
  simp only [he, tsum_mul_right, norm_mul, mul_pow] at h
  exact h

/-- Moving windows for weak square tails. The low modes are controlled by
the total mass, and only the thresholds from r(T) to J(T) need a tail bound. -/
theorem moving_square_cap_limit {ι : Type*}
    (a : ℝ → ι → ℂ) (w : ℝ → ι → ℝ) (r J A : ℝ → ℝ)
    (ha : ∀ᶠ T in atTop, Summable (fun i => ‖a T i‖ ^ 2))
    (hw : ∀ T i, 0 ≤ w T i)
    (hr : ∀ᶠ T in atTop, 0 ≤ r T ∧ r T ≤ J T ∧ 0 < J T ∧ 0 ≤ A T)
    (hlow : Tendsto (fun T => r T ^ 2 * (∑' i, ‖a T i‖ ^ 2) / J T) atTop (𝓝 0))
    (hA : Tendsto A atTop (𝓝 0))
    (htail : ∀ᶠ T in atTop, ∀ x ∈ Set.Icc (r T) (J T),
      x * (∑' i, if x < w T i then ‖a T i‖ ^ 2 else 0) ≤ A T) :
    Tendsto (fun T => (∑' i, ‖a T i‖ ^ 2 * (min (w T i) (J T)) ^ 2) / J T)
      atTop (𝓝 0) := by
  have hz := (hlow.add hA).const_mul 16
  rw [zero_add, mul_zero] at hz
  apply squeeze_zero' _ _ hz
  · filter_upwards [hr] with T hT
    exact div_nonneg (tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hT.2.2.1.le
  filter_upwards [hr, ha, htail] with T hT hsum htailT
  obtain ⟨hr0, hrJ, hJ, hAT⟩ := hT
  have hb : Summable (fun i => ‖a T i ^ 2‖) := by simpa only [norm_pow] using hsum
  have H := capped_second_le (fun i => a T i ^ 2) (w T) hb (hw T) hr0 hrJ hAT
    (by simpa only [modeTail, norm_pow] using htailT)
  simp only [norm_pow] at H
  exact (div_le_div_of_nonneg_right H hJ.le).trans_eq (by field_simp)

/-- Unconditional convergence for changing words and changing coefficients.
The two scalar budgets can vary independently. No single dominating series
or convergence of the coefficients is required. -/
theorem tendsto_diagonal_fmz_moving {ι : Type*} (s t : ℝ → ι → PrimeWord)
    (hi : ∀ᶠ T in atTop, Function.Injective (fun i => wordFrequency (s T i ++ t T i)))
    (a : ℝ → ι → ℂ) (ha : ∀ᶠ T in atTop, Summable (fun i => ‖a T i‖ ^ 2))
    (r A : ℝ → ℝ)
    (hr : ∀ᶠ T in atTop, 0 ≤ r T ∧ r T ≤ Real.log T ^ 2 ∧ 0 ≤ A T)
    (hlow : Tendsto (fun T => r T ^ 2 * (∑' i, ‖a T i‖ ^ 2) / Real.log T ^ 2) atTop (𝓝 0))
    (hA : Tendsto A atTop (𝓝 0))
    (htail : ∀ᶠ T in atTop, ∀ x ∈ Set.Icc (r T) (Real.log T ^ 2),
      x * (∑' i, if x < wordWeight (s T i ++ t T i) ^ 2 then ‖a T i‖ ^ 2 else 0) ≤ A T) :
    let c := fun T i => (a T i * wordRemainder T (s T i ++ t T i)) • pairWordL2 (s T i) (t T i)
    (∀ᶠ T in atTop, Summable (c T)) ∧ Tendsto (fun T => ∑' i, c T i) atTop (𝓝 0) := by
  intro c
  obtain ⟨K, _, h⟩ := eventually_diagonal_fmz_cap (ι := ι)
  have he := (h.and (hi.and ha)).mono fun T hT => hT.1 (s T) (t T) hT.2.1 (a T) hT.2.2
  refine ⟨he.mono fun _ hT => hT.1, ?_⟩
  have hcap := moving_square_cap_limit a (fun T i => wordWeight (s T i ++ t T i) ^ 2)
    r (fun T => Real.log T ^ 2) A ha (fun _ _ => sq_nonneg _) (by
      filter_upwards [hr, eventually_gt_atTop (1 : ℝ)] with T hT ht
      exact ⟨hT.1, hT.2.1, pow_pos (Real.log_pos ht) _, hT.2.2⟩) hlow hA htail
  have hz := hcap.const_mul (K ^ 2)
  rw [mul_zero] at hz
  have hl := squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
    (he.mono fun _ hT => hT.2) hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, c] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hl

/-- The moving test can be supplied before collecting repeated characters.
Only the signed mode sums enter the two asymptotic conditions. -/
theorem tendsto_diagonal_fmz_colliding {α ι : Type*} [DecidableEq ι]
    (s t : ℝ → ι → PrimeWord)
    (hi : ∀ᶠ T in atTop, Function.Injective (fun i => wordFrequency (s T i ++ t T i)))
    (m : ℝ → α → ι) (a : ℝ → α → ℂ)
    (ha : ∀ᶠ T in atTop, ∀ i, Summable (fun j => ‖inMode (m T) (a T) i j‖))
    (hs : ∀ᶠ T in atTop, Summable (fun i => (∑' j, ‖inMode (m T) (a T) i j‖) ^ 2))
    (r A : ℝ → ℝ)
    (hr : ∀ᶠ T in atTop, 0 ≤ r T ∧ r T ≤ Real.log T ^ 2 ∧ 0 ≤ A T)
    (hA : Tendsto A atTop (𝓝 0)) :
    let b := fun T i => ∑' j, inMode (m T) (a T) i j
    let D := fun T i => wordRemainder T (s T i ++ t T i)
    let V := fun T i => pairWordL2 (s T i) (t T i)
    let c := fun T j => (a T j * D T (m T j)) • V T (m T j)
    Tendsto (fun T => r T ^ 2 * (∑' i, ‖b T i‖ ^ 2) / Real.log T ^ 2) atTop (𝓝 0) →
    (∀ᶠ T in atTop, ∀ x ∈ Set.Icc (r T) (Real.log T ^ 2),
      x * (∑' i, if x < wordWeight (s T i ++ t T i) ^ 2 then ‖b T i‖ ^ 2 else 0) ≤ A T) →
    (∀ᶠ T in atTop, Summable (c T) ∧
      ‖∑' j, c T j‖ ^ 2 = ∑' i, ‖b T i‖ ^ 2 * ‖D T i‖ ^ 2) ∧
    Tendsto (fun T => ∑' j, c T j) atTop (𝓝 0) := by
  intro b D V c hlow htail
  have hb : ∀ᶠ T in atTop, Summable (fun i => ‖b T i‖ ^ 2) := by
    filter_upwards [ha, hs] with T haT hsT
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm (haT i)) 2) hsT
  have hz := (tendsto_diagonal_fmz_moving s t hi b hb r A hr hlow hA htail).2
  obtain ⟨K,hK,henv⟩ := eventually_wordRemainder_cap
  have he : ∀ᶠ T in atTop, HasSum (c T) (∑' i, (b T i * D T i) • V T i) ∧
      ‖∑' j, c T j‖ ^ 2 = ∑' i, ‖b T i‖ ^ 2 * ‖D T i‖ ^ 2 := by
    filter_upwards [ha, hs, hi, henv, eventually_gt_atTop (1 : ℝ)] with T haT hsT hiT hE hT
    have hbound (i) : ‖D T i‖ ≤ K / Real.log T * Real.log T ^ 2 :=
      (hE _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (div_nonneg hK.le (Real.log_pos hT).le))
    exact diagonalHaar_multiplier_exact (s T) (t T) hiT (m T) (a T) (D T) hbound haT hsT
  exact ⟨he.mono fun _ h => ⟨h.1.summable,h.2⟩, hz.congr' (he.mono fun _ h => h.1.tsum_eq.symm)⟩

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.diagonalHaar_summable_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagonalHaar_summable_iff

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.diagonalHaar_multiplier_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagonalHaar_multiplier_exact

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.tendsto_diagonal_fmz_moving'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_diagonal_fmz_moving

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.tendsto_diagonal_fmz_colliding'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_diagonal_fmz_colliding

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
