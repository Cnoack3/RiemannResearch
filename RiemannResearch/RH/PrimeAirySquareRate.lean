/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAirySquareLimit
import RiemannResearch.RH.PrimeAiryStride
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.Analysis.FactorialPrimeMomentTail
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff

/-!
# An explicit geometric rate after square-pole subtraction

Source: https://critical-line-kpz.dreamymeter1.chatgpt.site/deficit.html#squares.
The exponential rate is given explicitly in terms of the integer center.
Only the multiplicative constant is left implicit.
-/
noncomputable section
open Zeta23
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.Analysis.FactorialPrimeMomentTail
open RiemannResearch.Analysis.PurePrimeFactorialHeads
open RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
open RiemannResearch.Analysis.ActualZeroReciprocalConstant

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

def squareOuterRadius (s : ℕ) : ℝ :=
  min ((s:ℝ)-2/5) (Real.sqrt (((s:ℝ)-1/2)^2 + 20))

theorem squareOuterRadius_bounds {s : ℕ} (hs : 3 ≤ s) :
    (s:ℝ)-1/2 < squareOuterRadius s ∧ squareOuterRadius s ≤ (s:ℝ)-2/5 ∧
      squareOuterRadius s ^ 2 ≤ ((s:ℝ)-1/2)^2 + 20 := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hn := Real.sqrt_nonneg (((s:ℝ)-1/2)^2 + 20)
  have he := Real.sq_sqrt (by positivity : 0 ≤ ((s:ℝ)-1/2)^2 + 20)
  have hl : (s:ℝ)-1/2 < squareOuterRadius s :=
    lt_min (by linarith) (by nlinarith)
  have hp : 0 ≤ squareOuterRadius s := by linarith
  exact ⟨hl, min_le_left _ _, (pow_le_pow_left₀ hp (min_le_right _ _) 2).trans_eq he⟩

private theorem square_outer_full (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s)
    {R : ℝ} (hR : 0 < R) (hRs : R < s) (hR2 : R^2 ≤ ((s:ℝ)-1/2)^2 + 20) :
    ∃ C : ℝ, ∀ k : ℕ, |fullCoefficient s k| * R^(k+1) ≤ C := by
  have hem : poles s R = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz',hd⟩ := (mem_poles _ _ _).mp hz
    have hi : 20 < z.im ^ 2 := twenty_lt_ordinate_sq ⟨z,hz'⟩
    have h := (pow_le_pow_left₀ dist_nonneg hd 2).trans hR2
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.natCast_re, Complex.sub_im, Complex.natCast_im, sub_zero,
      RH_implies_on_line hRH hz'] at h
    linarith only [h, hi]
  obtain ⟨C,hC⟩ := bound hR hRs
  refine ⟨C, fun k => ?_⟩
  have hx := expansion hs R k
  rw [hem, Finset.sum_empty, add_zero] at hx
  have hc := hC k
  rw [← hx, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hR] at hc
  exact hc

/-- The ratio B/R is strictly smaller than one. The constant is allowed
to depend on the center but the estimate holds at every order. -/
theorem deficit_square_rate_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |deficit s ((s:ℝ)-1/2) k - 1/2| ≤
      C * (((s:ℝ)-1/2)/squareOuterRadius s)^(k+1) := by
  let R := squareOuterRadius s
  let b := (s:ℝ)-1/2
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨hlo,hhi,hsq⟩ := squareOuterRadius_bounds hs
  have hR : 0 < R := hb.trans hlo
  have hRs : R ≤ (s:ℝ)-2/5 := hhi
  have h2R : 0 < 2*R := by positivity
  have h₂ : 2*R ≤ ((2*s:ℕ):ℝ)-1/2 := by push_cast; linarith
  have h₂sq : (2*R)^2 ≤ (((2*s:ℕ):ℝ)-1/2)^2 + 20 := by
    exact (pow_le_pow_left₀ h2R.le h₂ 2).trans (le_add_of_nonneg_right (by norm_num))
  obtain ⟨C₀,h₀⟩ := prime_square_residual
  obtain ⟨C₁,h₁⟩ := square_outer_full hRH hs hR (by linarith) hsq
  obtain ⟨C₂,h₂'⟩ := square_outer_full hRH (show 3 ≤ 2*s by omega) h2R
    (by linarith only [h₂]) h₂sq
  refine ⟨|C₀| * R + |C₁| + |C₂|/2, by positivity, fun k => ?_⟩
  let P := pureCoefficient s k (ratioCutoff s k)
  let F := fullCoefficient s k
  let G := fullCoefficient (2*s) k
  let E := P - F - 2^k * (1 / (((2*s:ℕ):ℝ)-1)^(k+1) - G)
  have hE : |E| * R^(k+1) ≤ |C₀| * R := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR.le hRs k) (abs_nonneg E)).trans
      ((h₀ s hs k).trans (le_abs_self _))) hR.le
  have hF : |F| * R^(k+1) ≤ |C₁| := (h₁ k).trans (le_abs_self _)
  have hG : |2^k * G| * R^(k+1) ≤ |C₂|/2 := by
    have h := (h₂' k).trans (le_abs_self _)
    rw [mul_pow, pow_succ (2:ℝ)] at h
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
    unfold G
    linarith only [h]
  have hsum : |E + F - 2^k * G| * R^(k+1) ≤ |C₀| * R + |C₁| + |C₂|/2 := by
    refine (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) (pow_nonneg hR.le _)).trans ?_
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add hE hF) hG
  have heq : ((2*s:ℕ):ℝ)-1 = 2*b := by unfold b; push_cast; ring
  have hhalf : (2:ℝ)^k * (1 / (2*b)^(k+1)) * b^(k+1) = 1/2 := by
    rw [mul_pow, pow_succ (2:ℝ)]
    field_simp
  have he : P * b^(k+1) - 1/2 = (E + F - 2^k * G) * b^(k+1) := by
    unfold E
    rw [heq]
    linarith only [hhalf]
  change |P * b^(k+1) - 1/2| ≤ _
  rw [he, abs_mul, abs_of_pos (pow_pos hb _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsum
    (pow_nonneg (div_pos hb hR).le (k+1)))
  rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hR.ne']

/-- With q=(s−1)/B, the shortfall is q^j/2 up to a constant times
((s−1)/R)^j, with R strictly larger than B. -/
theorem stride_shortfall_rate_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 0 < j →
      |1 - strideMass s j - (1/2:ℝ) * (((s:ℝ)-1)/((s:ℝ)-1/2))^j| ≤
        C * (((s:ℝ)-1)/squareOuterRadius s)^j := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < (s:ℝ)-1/2 := by linarith
  have hq : 0 < ((s:ℝ)-1)/((s:ℝ)-1/2) := div_pos (by linarith) hb
  obtain ⟨C,hC,h⟩ := deficit_square_rate_RH hRH hs
  refine ⟨C,hC,fun j hj => ?_⟩
  have hi := strideMass_identity hs hb (j-1)
  have hh := h (j-1)
  rw [Nat.sub_add_cancel hj] at hi hh
  rw [hi, ← sub_mul, abs_mul, abs_of_pos (pow_pos hq _)]
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hq.le _)).trans_eq ?_
  rw [mul_assoc, ← mul_pow, mul_comm (((s:ℝ)-1/2)/squareOuterRadius s),
    div_mul_div_cancel₀ hb.ne']

#print axioms stride_shortfall_rate_RH

end RiemannResearch.RH.Burnol.PrimeAiryGrid
