/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Portions adapted from the PrimeNumberTheoremAnd contributors and
Anthropic, PBC. Released under Apache 2.0 license, see file LICENSE.
-/
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Quantitative.ClassicalStrongPNT
import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.StrongPNTPrefix
import RiemannResearch.RH.WeilExplicitFormula.RvM.ZetaGrowth
import RiemannResearch.RH.WeilExplicitFormula.RvM.LocalCount
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.RiemannHypothesisRightHalfStrip
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Local pole expansion on a disk crossing the critical line

The affine map z ↦ 3/2 + ik + (5/4) z maps the unit disk far enough
to the left to capture the critical zeros in the middle of the window.
Use the same normalized function and the same zero set for both the
logarithmic derivative estimate and the multiplicity bound.

The Blaschke estimate is ClassicalRegion.FinalBound, adapted in
ClassicalStrongPNT from PrimeNumberTheoremAnd at 747e480362ef6a0a7341055a84372333d72fa62a.
The rescaling and finite-set arguments follow Zeta23.RvM.half_count_large
in the vendored RvM.LocalCount module.
-/

noncomputable section
open Complex Set Zeta23 Zeta23.RvM
open RiemannResearch.NumberTheory.PrimeNumberTheorem.Quantitative.ClassicalRegion
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

local notation "κ" => ((5 / 4 : ℝ) : ℂ)
local notation "P" k:arg => (3 / 2 + ((k : ℝ) : ℂ) * Complex.I : ℂ)

private theorem scale_norm : ‖κ‖ = (5 / 4 : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]

private theorem scale_ne : κ ≠ 0 := by
  apply norm_pos_iff.mp
  rw [scale_norm]
  norm_num

private theorem geometry {k : ℝ} (hk : 5 ≤ |k|) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0.15 ≤ (P k + κ * w).re ∧ 1 ≤ ‖P k + κ * w - 1‖ ∧
      |(P k + κ * w).im| ≤ |k| + 2 := by
  have h : ‖κ * w‖ ≤ 5 / 4 := by rw [norm_mul, scale_norm]; linarith
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  have h₂ := (Complex.abs_im_le_norm _).trans h
  have hr : (P k).re = 3 / 2 := by simp
  have hi : (P k).im = k := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.add_re, hr]
    linarith
  · apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.add_im, hi]
    have h₃ := abs_add_le (k + (κ * w).im) (-(κ * w).im)
    rw [← sub_eq_add_neg, add_sub_cancel_right, abs_neg] at h₃
    linarith
  · rw [Complex.add_im, hi]
    exact (abs_add_le _ _).trans (by linarith)

private theorem away {k : ℝ} (hk : 5 ≤ |k|) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    P k + κ * w ≠ 1 := by
  intro he
  have h := (geometry hk hw).2.1
  rw [he, sub_self, norm_zero] at h
  exact (not_le_of_gt zero_lt_one) h

private theorem center_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k : ℝ, riemannZeta (P k) ≠ 0 ∧ ‖(riemannZeta (P k))⁻¹‖ ≤ D := by
  let v := ‖riemannZeta 3 / riemannZeta (3 / 2)‖
  have hv : 0 < v := norm_pos_iff.mpr (div_ne_zero
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))
  refine ⟨max 1 v⁻¹, le_max_left _ _, ?_⟩
  intro k
  have h : v ≤ ‖riemannZeta (P k)‖ := by
    rw [mul_comm ((k : ℝ) : ℂ) Complex.I]
    unfold v
    exact_mod_cast ZetaFixedLowerBound k
  refine ⟨norm_pos_iff.mp (hv.trans_le h), ?_⟩
  rw [norm_inv]
  exact (inv_anti₀ hv h).trans (le_max_right _ _)

private theorem normalized_disk :
    ∃ L : ℝ, 0 < L ∧ ∀ k : ℝ, 5 ≤ |k| →
      let u := (riemannZeta (P k))⁻¹
      let g := gfun (P k) κ u
      u ≠ 0 ∧ AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) ∧
      g 0 = 1 ∧ (SetOfZeros 1 g).Finite ∧
        ∃ B : ℝ, 1 < B ∧ Real.log B ≤ L * Real.log (|k| + 3) ∧
          ∀ w : ℂ, ‖w‖ ≤ 0.98 → ‖g w‖ ≤ B := by
  obtain ⟨D, hD, hlow⟩ := center_bound
  have hp : 0 < D := zero_lt_one.trans_le hD
  have hlog : 0 < Real.log (20 * D) := Real.log_pos (by linarith)
  refine ⟨Real.log (20 * D) + 1, by positivity, ?_⟩
  intro k hk u g
  obtain ⟨hc, hν⟩ := hlow k
  have hu : u ≠ 0 := inv_ne_zero hc
  refine ⟨hu, ?_, ?_, ?_, 20 * D * (|k| + 3), ?_, ?_, ?_⟩
  · intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact gfun_analyticAt (away hk hw)
  · simp [g, gfun, u, hc]
  · have hK := riemannZeta_zeros_finite_of_isCompact (isCompact_closedBall (P k) (5 / 4 : ℝ))
    refine (hK.image fun ρ => (ρ - P k) / κ).subset ?_
    rintro w ⟨hw, hgw⟩
    refine ⟨P k + κ * w, ⟨?_, away hk hw, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, scale_norm]
      linarith
    · simpa only [g, gfun, mul_eq_zero, or_iff_left hu] using hgw
    · change (P k + κ * w - P k) / κ = w
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ scale_ne]
  · exact one_lt_mul (by linarith) (by linarith)
  · have h₁ : 1 ≤ Real.log (|k| + 3) := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1)
      linarith [Real.exp_one_lt_d9]
    rw [Real.log_mul (by positivity) (by positivity), add_mul, one_mul]
    exact add_le_add (le_mul_of_one_le_right hlog.le h₁) le_rfl
  · intro w hw
    obtain ⟨hr, h₁, hi⟩ := geometry hk (hw.trans (by norm_num))
    have hz := zeta_growth_right_at _ hr h₁
    rw [Real.rpow_one] at hz
    change ‖riemannZeta (P k + κ * w) * u‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (20 * (|k| + 3)) * D := mul_le_mul (by linarith only [hz, hi, hk]) hν
        (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem scaled_disk :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℝ, 5 ≤ |k| →
      let u := (riemannZeta (P k))⁻¹
      let g := gfun (P k) κ u
      ∃ T : Finset ℂ, u ≠ 0 ∧ (∀ w ∈ T, ‖w‖ ≤ 1 ∧ g w = 0) ∧
        (∑ w ∈ T, (analyticOrderNatAt g w : ℝ)) ≤ C * Real.log (|k| + 3) ∧
        ∀ z : ℂ, ‖z‖ ≤ 0.92 → g z ≠ 0 →
          ‖deriv g z / g z - ∑ w ∈ T, (analyticOrderNatAt g w : ℂ) / (z - w)‖ ≤
            C * Real.log (|k| + 3) := by
  obtain ⟨L, hL, h⟩ := normalized_disk
  let A := 1 / Real.log (0.98 / 0.94)
  let E : ℝ := 16 * 0.94 ^ 2 / (0.94 - 0.92) ^ 3 +
    1 / ((0.98 ^ 2 / 0.96 - 0.96) * Real.log (0.98 / 0.96))
  let K := max |A| |E|
  refine ⟨max 1 (K * L), le_max_left _ _, ?_⟩
  intro k hk u g
  obtain ⟨hu, ha, h0, hf, B, hB, hlog, hh⟩ := h k hk
  let T := (finiteSetOfZeros_mono (by norm_num : (0.94 : ℝ) < 1) hf).toFinset
  have hK : K * Real.log B ≤ max 1 (K * L) * Real.log (|k| + 3) := by
    have hk' : 0 ≤ K := (abs_nonneg A).trans (le_max_left _ _)
    apply (mul_le_mul_of_nonneg_left hlog hk').trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg (by linarith))
  refine ⟨T, hu, ?_, ?_, ?_⟩
  · intro w hw
    have hm : w ∈ SetOfZeros 0.94 g := (Set.Finite.mem_toFinset _).mp hw
    exact ⟨hm.1.trans (by norm_num), hm.2⟩
  · have hm := ZerosBound (B := B) (r := 0.94) (R := 0.98)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha h0 hf hh
    apply le_trans _ hK
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((le_abs_self A).trans (le_max_left _ _ : |A| ≤ K)) (Real.log_nonneg hB.le))
    rw [← Nat.cast_sum]
    exact hm
  · intro z hz hn
    have hm := FinalBound (r' := 0.92) (r := 0.94) (R' := 0.96) (R := 0.98)
      (z := z) hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) ha h0 hf hh ⟨by simpa using hz, fun h' => hn h'.2⟩
    exact hm.trans ((mul_le_mul_of_nonneg_right
      ((le_abs_self E).trans (le_max_right _ _ : |E| ≤ K)) (Real.log_nonneg hB.le)).trans hK)

private theorem affine_derivative {p z u : ℂ} (hne : p + κ * z ≠ 1) (hu : u ≠ 0) :
    deriv (gfun p κ u) z / gfun p κ u z = κ * logDeriv riemannZeta (p + κ * z) := by
  have hd : HasDerivAt (fun w : ℂ => p + κ * w) κ z := by
    simpa using ((hasDerivAt_id z).const_mul κ).const_add p
  have h := (((differentiableAt_riemannZeta hne).hasDerivAt.comp z hd).mul_const u)
  have he : deriv (gfun p κ u) z = deriv riemannZeta (p + κ * z) * κ * u := h.deriv
  rw [he, gfun]
  change _ = κ * (deriv riemannZeta (p + κ * z) / riemannZeta (p + κ * z))
  rw [mul_div_mul_right _ _ hu, mul_comm _ κ, mul_div_assoc]

/-- Uniform signed residue expansion at distance at most 23/20 from
3/2 + ik. The finite mass is the sum of the actual analytic orders. -/
theorem disk_expansion (rh : RiemannHypothesis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℝ, 5 ≤ |k| →
      ∃ (S : Finset ℂ) (m : ℂ → ℝ), (∀ ρ ∈ S, 0 ≤ m ρ) ∧
        (∀ ρ ∈ S, ρ.re = 1 / 2) ∧
        (∑ ρ ∈ S, m ρ) ≤ C * Real.log (|k| + 3) ∧
        ∀ s : ℂ, 1 / 2 < s.re → ‖s - (3 / 2 + k * Complex.I)‖ ≤ 23 / 20 →
          ‖logDeriv riemannZeta s - ∑ ρ ∈ S, (m ρ : ℂ) / (s - ρ)‖ ≤
            C * Real.log (|k| + 3) := by
  classical
  obtain ⟨C, hC, hh⟩ := scaled_disk
  refine ⟨C, hC, ?_⟩
  intro k hk
  let p := P k
  let u := (riemannZeta p)⁻¹
  let g := gfun p κ u
  let φ := fun w : ℂ => p + κ * w
  have hi : Function.Injective φ := by
    intro x y h
    exact mul_left_cancel₀ scale_ne (add_left_cancel (show p + κ * x = p + κ * y from h))
  obtain ⟨T, hu, ht, hm, he⟩ := hh k hk
  have hm' (w : ℂ) (hw : w ∈ T) :
      analyticOrderNatAt g w = zeroMult (φ w) :=
    analyticOrderNatAt_gfun scale_ne hu (away hk (ht w hw).1)
  refine ⟨T.image φ, fun ρ => (zeroMult ρ : ℝ), fun _ _ => Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hρ
    have hz : riemannZeta (φ w) = 0 :=
      (mul_eq_zero.mp (show riemannZeta (φ w) * u = 0 from (ht w hw).2)).resolve_right hu
    have hlo : 0 < (φ w).re := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.15)
      (geometry hk (ht w hw).1).1
    have hup : (φ w).re < 1 := lt_of_not_ge fun h =>
      riemannZeta_ne_zero_of_one_le_re h hz
    exact RH_implies_on_line rh ⟨hz, hlo, hup⟩
  · rw [Finset.sum_image hi.injOn]
    refine le_trans (le_of_eq ?_) hm
    exact Finset.sum_congr rfl fun w hw => congrArg Nat.cast (hm' w hw).symm
  · intro s hs hdist
    let z := (s - p) / κ
    have hz : p + κ * z = s := by
      dsimp [z]
      rw [mul_div_cancel₀ _ scale_ne, add_sub_cancel]
    have hn : ‖z‖ ≤ 0.92 := by
      rw [show z = (s - p) / κ by rfl, norm_div, scale_norm, div_le_iff₀ (by norm_num)]
      exact hdist.trans (by norm_num)
    have hs0 : riemannZeta s ≠ 0 := by
      rcases lt_or_ge s.re 1 with hr | hr
      · exact RiemannResearch.RH.riemannHypothesis_iff_right_half_strip_zero_free.mp rh s hs hr
      · exact riemannZeta_ne_zero_of_one_le_re hr
    have hnz : g z ≠ 0 := by
      change riemannZeta (p + κ * z) * u ≠ 0
      rw [hz]
      exact mul_ne_zero hs0 hu
    have hd : deriv g z / g z = κ * logDeriv riemannZeta s :=
      (affine_derivative (away hk (hn.trans (by norm_num))) hu).trans
        (congrArg (fun y => κ * logDeriv riemannZeta y) hz)
    have hsum :
        κ * ∑ ρ ∈ T.image φ, ((zeroMult ρ : ℝ) : ℂ) / (s - ρ) =
          ∑ w ∈ T, (analyticOrderNatAt g w : ℂ) / (z - w) := by
      rw [Finset.sum_image hi.injOn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hsub : s - φ w = κ * (z - w) := by
        change s - (p + κ * w) = _
        rw [← hz]
        ring
      rw [hm' w hw, hsub, Complex.ofReal_natCast, ← mul_div_assoc, mul_div_mul_left _ _ scale_ne]
    apply le_trans _ (he z hn hnz)
    change _ ≤ ‖deriv g z / g z - ∑ w ∈ T, (analyticOrderNatAt g w : ℂ) / (z - w)‖
    rw [hd, ← hsum, ← mul_sub, norm_mul, scale_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.disk_expansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disk_expansion

end RiemannResearch.Analysis.QuadraticSelbergWindow
