/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualInghamDensityBound
import RiemannResearch.Analysis.ActualSelbergDensityAssembly
import RiemannResearch.Analysis.ActualSelbergTransitionWindow
import RiemannResearch.Analysis.ActualSelbergTruncatedNearLine
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroLogExcessIntegral
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-line log-excess criteria for Z03

The classical Ingham provider is now available for the actual inclusive zero
count. This discharges the away-line input in the Z03 checkpoint. The target
is equivalent to the stated truncated near-line log-excess estimate. For
slopes below `4/3`, the required estimate can instead be restricted to the
moving transition window. At slope two, integrating up to one gives the exact
full-strip criterion in terms of cumulative horizontal excess.

The near/away-line strategy and shifted count are the ones in Baluyot,
*On the Zeros of Riemann's Zeta-function* (2017), §3.6, and the
[RiemannResearch Ingham / Z03 checkpoint](https://riemann-ingham-z03-checkpoint-20261116.dreamymeter1.chatgpt.site).
-/

noncomputable section
open MeasureTheory Set

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Integrate the Selberg profile while retaining its upper-endpoint term. -/
theorem rightLogExcessWindow_le_of_selbergDensity {H T α C a : ℝ}
    (hHT : H ≤ T) (hT : 1 < T) (ha : 0 < a) (hα : α ∈ Icc (1 / 2 : ℝ) 1)
    (hD : SelbergDensityBound T C a) :
    rightLogExcessWindow H T α ≤
      C / a * T * (Real.exp (-(a * Real.log T) * (α - 1 / 2)) -
        Real.exp (-(a * Real.log T) * (1 - 1 / 2))) := by
  have hT₀ : 0 < T := by linarith
  let q := a * Real.log T
  let profile (σ : ℝ) := C * T * Real.log T * Real.exp (-q * (σ - 1 / 2))
  have hcont : Continuous profile := by
    dsimp [profile]
    fun_prop
  have hmono : (∫ σ in α..(1 : ℝ), rightInclusiveWindow H T σ) ≤
      ∫ σ in α..(1 : ℝ), profile σ := by
    apply intervalIntegral.integral_mono_on hα.2
      (intervalIntegrable_rightInclusiveWindow H T α 1) (hcont.intervalIntegrable α 1)
    intro σ hσ
    rw [rightInclusiveWindow_eq_sub hHT]
    exact (sub_le_self _ (rightInclusiveCount_nonneg _ _)).trans
      ((selbergDensityBound_iff_exp T C a hT₀).mp hD σ ⟨hα.1.trans hσ.1, hσ.2⟩)
  let F (σ : ℝ) := -(C / a * T) * Real.exp (-q * (σ - 1 / 2))
  have hderiv (σ : ℝ) : HasDerivAt F (profile σ) σ := by
    have hlin : HasDerivAt (fun x : ℝ => -q * (x - 1 / 2)) (-q) σ := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id σ).sub_const (1 / 2 : ℝ)).const_mul (-q)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-q * (x - 1 / 2)))
        (Real.exp (-q * (σ - 1 / 2)) * (-q)) σ := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (-q * (σ - 1 / 2))).comp σ hlin
    have hrate :
        -(C / a * T) * (Real.exp (-q * (σ - 1 / 2)) * (-q)) = profile σ := by
      dsimp [profile, q]
      field_simp [ha.ne']
    have h := hexp.const_mul (-(C / a * T))
    rw [hrate] at h
    exact h
  rw [rightLogExcessWindow_eq_integral_rightInclusiveWindow H T α hα.2]
  calc
    _ ≤ ∫ σ in α..(1 : ℝ), profile σ := hmono
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hcont.intervalIntegrable α 1)]
      dsimp [F, q]
      ring

/-- Integrating the slope-two count over the closed strip keeps the endpoint
term at one, with exactly half the count constant. The lower height is zero. -/
theorem cumulativeLogExcess_le_of_selbergDensity_two {T C v : ℝ}
    (hT : 1 < T) (hv : v ∈ Icc (1 / 2 : ℝ) 1) (hD : SelbergDensityBound T C 2) :
    rightLogExcessWindow 0 T v ≤ C / 2 * (T ^ (2 * (1 - v)) - 1) := by
  have ht : 0 < T := zero_lt_one.trans hT
  have power (x : ℝ) : T * Real.exp (-(2 * Real.log T) * (x - 1 / 2)) =
      T ^ (2 * (1 - x)) := by
    rw [Real.rpow_def_of_pos ht,
      show Real.log T * (2 * (1 - x)) = Real.log T + (-(2 * Real.log T) * (x - 1 / 2)) by ring,
      Real.exp_add, Real.exp_log ht]
  calc
    _ ≤ C / 2 * T * (Real.exp (-(2 * Real.log T) * (v - 1 / 2)) -
        Real.exp (-(2 * Real.log T) * (1 - 1 / 2))) :=
      rightLogExcessWindow_le_of_selbergDensity ht.le hT (by norm_num) hv hD
    _ = C / 2 * (T * Real.exp (-(2 * Real.log T) * (v - 1 / 2)) -
        T * Real.exp (-(2 * Real.log T) * (1 - 1 / 2))) := by ring
    _ = _ := by rw [power v, power 1]; norm_num

/-- A single cumulative excess estimate one logarithmic unit to the left
bounds the inclusive count. The endpoint subtraction is kept after shifting. -/
theorem rightInclusiveCount_le_of_cumulativeLogExcess_shift {T σ D : ℝ} (hT : 1 < T)
    (hW : rightLogExcessWindow 0 T (σ - 1 / Real.log T) ≤
      D * (T ^ (2 * (1 - (σ - 1 / Real.log T))) - 1)) :
    rightInclusiveCount T σ ≤ D * (Real.exp 2 * T ^ (2 * (1 - σ)) - 1) * Real.log T := by
  have ht : 0 < T := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  have hwin : rightInclusiveWindow 0 T σ = rightInclusiveCount T σ := by
    unfold rightInclusiveWindow rightInclusiveCount realSum
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp [(mem_cutoff.mp hρ).2.1]
  have hpow : T ^ (2 * (1 - (σ - 1 / Real.log T))) = Real.exp 2 * T ^ (2 * (1 - σ)) := by
    rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht, ← Real.exp_add]
    congr 1
    field_simp [hL.ne']
    <;> ring
  have hb := (rightInclusiveWindow_mul_gap_le 0 T (σ - 1 / Real.log T) σ
    (sub_le_self _ (one_div_pos.mpr hL).le)).trans hW
  rw [hwin, hpow, show σ - (σ - 1 / Real.log T) = 1 / Real.log T by ring,
    one_div, ← div_eq_inv_mul] at hb
  exact (div_le_iff₀ hL).mp hb

/-- The full-strip one-log count is equivalent to a uniform cumulative
horizontal excess bound with the endpoint term subtracted. Both constants
and both height thresholds are independent of the moving abscissa. -/
theorem uniformSelbergDensity_two_iff_cumulativeLogExcess :
    UniformSelbergDensity 2 ↔
      ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T → ∀ v ∈ Icc (1 / 2 : ℝ) 1,
        rightLogExcessWindow 0 T v ≤ D * (T ^ (2 * (1 - v)) - 1) := by
  constructor
  · rintro ⟨C, H, hC, hH, hcount⟩
    exact ⟨C / 2, H, by positivity, hH, fun T hT v hv =>
      cumulativeLogExcess_le_of_selbergDensity_two (hH.trans_le hT) hv (hcount T hT)⟩
  · rintro ⟨D, H, hD, hH, hW⟩
    obtain ⟨B, hB, hsmall⟩ := exists_selberg_form_on_logarithmic_strip 2 1 (by norm_num)
    let C := max B (D * Real.exp 2)
    refine ⟨C, max H 9, hB.le.trans (le_max_left _ _), hH.trans_le (le_max_left _ _), ?_⟩
    intro T hheight σ hσ
    have hH' := (le_max_left H 9).trans hheight
    have hT := hH.trans_le hH'
    have hL := Real.log_pos hT
    have ht : 0 < T := zero_lt_one.trans hT
    have enlarge {A : ℝ} (hA : A ≤ C) :
        A * T ^ (2 * (1 - σ)) * Real.log T ≤ C * T ^ (2 * (1 - σ)) * Real.log T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg ht.le _)) hL.le
    have hexp : 1 - 2 * (σ - 1 / 2) = 2 * (1 - σ) := by ring
    rw [hexp]
    by_cases hshift : 1 / 2 + 1 / Real.log T ≤ σ
    · have hv : σ - 1 / Real.log T ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨by linarith, (sub_le_self _ (one_div_pos.mpr hL).le).trans hσ.2⟩
      have hb := rightInclusiveCount_le_of_cumulativeLogExcess_shift hT
        (hW T hH' _ hv)
      apply hb.trans
      apply le_trans _ (enlarge (le_max_right B (D * Real.exp 2)))
      apply mul_le_mul_of_nonneg_right _ hL.le
      calc
        _ ≤ D * (Real.exp 2 * T ^ (2 * (1 - σ))) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hD
        _ = _ := by ring
    · have hband : (σ - 1 / 2) * Real.log T ≤ 1 :=
        (le_div_iff₀ hL).mp (by linarith [lt_of_not_ge hshift])
      have hb := hsmall T ((le_max_right H 9).trans hheight) σ hband
      rw [hexp] at hb
      exact hb.trans (enlarge (le_max_left _ _))

/-- A uniform Selberg estimate gives a dyadic excess envelope with the same
exponent and no additional logarithmic term. -/
theorem exists_dyadic_logExcess_of_uniformSelbergDensity {a : ℝ} (ha : 0 < a)
    (hD : UniformSelbergDensity a) :
    ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T → ∀ α ∈ Icc (1 / 2 : ℝ) 1,
      rightLogExcessWindow (T / 2) T α ≤
        D * T * Real.exp (-(a * Real.log T) * (α - 1 / 2)) := by
  obtain ⟨C, H, hC, hH, hb⟩ := hD
  refine ⟨C / a, H, div_nonneg hC ha.le, hH, ?_⟩
  intro T hT α hα
  have hT₁ := hH.trans_le hT
  have hT₀ : 0 ≤ T := by linarith
  exact (rightLogExcessWindow_le_of_selbergDensity (by linarith) hT₁ ha hα
    (hb T hT)).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _))
      (mul_nonneg (div_nonneg hC ha.le) hT₀))

/-- The fixed-strip near-line excess estimate recorded as Z1 in the
Ingham / Z03 checkpoint. -/
def UniformSelbergTruncatedNearExcess (a : ℝ) : Prop :=
  ∃ η A D E H : ℝ, 0 < η ∧ 0 < 1 - a * η ∧ 0 ≤ D ∧ 0 ≤ E ∧ 1 < H ∧
    ∀ T : ℝ, H ≤ T → ∀ α ∈ Icc (1 / 2 + A / Real.log T) (1 / 2 + η),
      rightLogExcessWindow (T / 2) T α ≤
        D * T * Real.exp (-(a * Real.log T) * (α - 1 / 2)) + E * Real.log T

/-- Exact criterion for the checkpoint's fixed-strip route, using the
unconditional Ingham theorem. -/
theorem uniformSelbergDensity_iff_truncated_near_excess {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 4 / 3) :
    UniformSelbergDensity a ↔ UniformSelbergTruncatedNearExcess a := by
  constructor
  · intro h
    obtain ⟨D, H, hD, hH, hb⟩ := exists_dyadic_logExcess_of_uniformSelbergDensity ha h
    refine ⟨1 / 2, 0, D, 0, H, by norm_num, by linarith only [ha'], hD, le_rfl, hH, ?_⟩
    intro T hT α hα
    have hα' : α ∈ Icc (1 / 2 : ℝ) 1 := by
      simpa only [zero_div, add_zero, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using hα
    simpa only [zero_mul, add_zero] using hb T hT α hα'
  · rintro ⟨η, A, D, E, H, hη, hp, hD, hE, hH, hbound⟩
    exact uniformSelbergDensity_of_truncated_near_excess_and_ingham
      ha ha' hη hp inghamDensityBound ⟨D, E, H, hD, hE, hH, hbound⟩

/-- A dyadic excess envelope is needed only in the transition range. The
optimized shift decreases the scaled threshold by `1/a`, so the lower cut
for applying the count criterion is `A + 1/a`. -/
theorem uniformSelbergDensity_iff_dyadic_transition_logExcess {a : ℝ}
    (A : ℝ) (hA : 0 ≤ A) (ha : 0 < a) (ha' : a < 4 / 3) :
    UniformSelbergDensity a ↔
      ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T → ∀ α ∈ Icc (1 / 2 : ℝ) 1,
        A < (α - 1 / 2) * Real.log T →
        (4 / 3 - a) * ((α - 1 / 2) * Real.log T) < 2 * Real.log (Real.log T) →
        rightLogExcessWindow (T / 2) T α ≤
          D * T * Real.exp (-(a * Real.log T) * (α - 1 / 2)) := by
  constructor
  · intro h
    obtain ⟨D, H, hD, hH, hb⟩ := exists_dyadic_logExcess_of_uniformSelbergDensity ha h
    exact ⟨D, H, hD, hH, fun T hT α hα _ _ => hb T (by linarith) α hα⟩
  · rintro ⟨D, H, hD, hH, hb⟩
    apply (uniformSelbergDensity_iff_dyadic_transition (A + 1 / a) ha.le ha').mpr
    refine ⟨a * Real.exp 1 * D, H, by positivity, hH, ?_⟩
    intro T hT σ hσ hlo hhi
    have hT₁ : 1 < T := by linarith
    have hT₀ : 0 < T := by linarith
    have hlog := Real.log_pos hT₁
    have hgap : 0 < 1 / (a * Real.log T) := one_div_pos.mpr (mul_pos ha hlog)
    let α := σ - 1 / (a * Real.log T)
    have hshift : (α - 1 / 2) * Real.log T =
        (σ - 1 / 2) * Real.log T - 1 / a := by
      dsimp [α]
      field_simp [ha.ne', hlog.ne']
      ring
    have halow : A < (α - 1 / 2) * Real.log T := by
      rw [hshift]
      linarith only [hlo]
    have hastrip : α ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (hA.trans halow.le) hlog),
        (sub_le_self σ hgap.le).trans hσ.2⟩
    have hamove : (α - 1 / 2) * Real.log T ≤ (σ - 1 / 2) * Real.log T := by
      rw [hshift]
      exact sub_le_self _ (one_div_nonneg.mpr ha.le)
    have hahigh := (mul_le_mul_of_nonneg_left hamove (sub_nonneg.mpr ha'.le)).trans_lt hhi
    have hcount := densityWindow_le_of_shifted_logExcess
      (H := T / 2) (σ := σ) (D := D) (E := 0) hT₁ ha
      (by simpa only [α, zero_mul, add_zero] using hb T hT α hastrip halow hahigh)
    calc
      _ ≤ (a * Real.exp 1 * D) *
          (T * Real.log T * Real.exp (-(a * Real.log T) * (σ - 1 / 2))) := by
        simpa only [zero_mul, mul_zero, add_zero, mul_assoc] using hcount
      _ = _ := by rw [← selberg_power_kernel_eq_exp T a σ hT₀]; ring

/-- Z03 at the quarter exponent, with the exact transition constant `24/13`. -/
theorem uniformSelbergDensity_quarter_iff_dyadic_transition_logExcess (A : ℝ) (hA : 0 ≤ A) :
    UniformSelbergDensity (1 / 4) ↔
      ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T → ∀ α ∈ Icc (1 / 2 : ℝ) 1,
        A < (α - 1 / 2) * Real.log T →
        (α - 1 / 2) * Real.log T < (24 / 13) * Real.log (Real.log T) →
        rightLogExcessWindow (T / 2) T α ≤
          D * T * Real.exp (-((1 / 4 : ℝ) * Real.log T) * (α - 1 / 2)) := by
  have hfactor (u v : ℝ) : (4 / 3 - (1 / 4 : ℝ)) * u < 2 * v ↔ u < (24 / 13) * v := by
    constructor <;> intro h <;> linarith only [h]
  simpa only [hfactor] using
    uniformSelbergDensity_iff_dyadic_transition_logExcess
      (a := (1 / 4 : ℝ)) A hA (by norm_num) (by norm_num)

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniformSelbergDensity_two_iff_cumulativeLogExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_two_iff_cumulativeLogExcess

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniformSelbergDensity_iff_truncated_near_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_iff_truncated_near_excess

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniformSelbergDensity_quarter_iff_dyadic_transition_logExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_quarter_iff_dyadic_transition_logExcess

end RiemannResearch.Analysis.ActualZeroOrdinate
