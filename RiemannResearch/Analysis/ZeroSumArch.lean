/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroSumVertical
import RiemannResearch.Analysis.ZeroPairTrace
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.StirlingVert

/-! # Comparing the two archimedean densities in the zero sum

The gamma density of the critical line and the archimedean density of the
completed function on the right line differ by O(t⁻²). Each forward interval
has length at most 2πq/log T. The sum of inverse squared ordinates over all
positive occurrences is bounded independently of the cutoff. After dividing
by D(T) this yields a uniform O(q/(T log² T)) error. Consequently the
horizontal trace is the difference of two sums over actual zeros to this
precision. The broadened Poisson sum has the same first correction as the
gamma drift, and its second-order excess over that drift is explicit.

Source for the derivative bound is the project's vertical Stirling formula.
The angular zero sum uses the reflected xi formula of ZeroSumVertical.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap
  ZeroOrdinate ActualZeroGaussianLaplace PrimeCountingWindow

private theorem rightArchDensity_formula (t : ℝ) :
    rightArchDensity t =
      (-(Real.log Real.pi)/2 + (Complex.digamma ((1 : ℂ) + Complex.I * (↑(t/2) : ℂ))).re/2
        + 2/(4+t^2) + 1/(1+t^2))/Real.pi := by
  have h₁ : ((2 : ℂ) + t * Complex.I)/2 = (1 : ℂ) + Complex.I * (↑(t/2) : ℂ) := by
    push_cast
    ring
  rw [rightArchDensity, XiPrime.Lfn_eq_digamma (by norm_num), h₁]
  norm_num [Complex.div_re, Complex.mul_re, Complex.normSq_apply, pow_two]
  ring

theorem rightArchDensity_sub_gamma_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |rightArchDensity t - mu t| ≤ C/t^2 := by
  obtain ⟨K, hK⟩ := gammaFacts.stirling
  refine ⟨13/Real.pi + |K|, by positivity, ?_⟩
  intro t ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  let v := (Complex.digamma ((1 : ℂ) + Complex.I * (↑(t/2) : ℂ))).re
  have hv : |v - Real.log (t/2)| ≤ 20/t^2 := by
    have h := StirlingVert.re_digamma_stirling' (a := 1) (by norm_num) le_rfl
      (t := t/2) (by rw [abs_of_pos (half_pos ht₀)]; linarith)
    rw [abs_of_pos (half_pos ht₀), show (5 : ℝ) / (t/2)^2 = 20/t^2 by ring] at h
    exact h
  let g := (1/(2*Real.pi)) * Real.log (t/(2*Real.pi))
  have hg : |mu t - g| ≤ |K|/t^2 := by
    have h := hK t (by rwa [abs_of_pos ht₀])
    rw [abs_of_pos ht₀] at h
    exact h.trans (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have he : rightArchDensity t - g =
      ((v-Real.log (t/2))/2 + 2/(4+t^2) + 1/(1+t^2))/Real.pi := by
    rw [rightArchDensity_formula]
    dsimp only [g, v]
    rw [show t/(2*Real.pi) = (t/2)/Real.pi by ring, Real.log_div (half_pos ht₀).ne' Real.pi_ne_zero]
    ring
  have h₁ : 2/(4+t^2) ≤ 2/t^2 := by
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht₀) (by linarith)
  have h₂ : 1/(1+t^2) ≤ 1/t^2 := by
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht₀) (by linarith)
  have hu : |rightArchDensity t - g| ≤ (13/Real.pi)/t^2 := by
    rw [he, abs_div, abs_of_pos Real.pi_pos, show (13/Real.pi)/t^2 = (13/t^2)/Real.pi by ring]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    obtain ⟨hl, hr⟩ := abs_le.mp hv
    apply abs_le.mpr
    have ha : 0 ≤ 2/(4+t^2) := by positivity
    have hb : 0 ≤ 1/(1+t^2) := by positivity
    have hc : 0 ≤ 1/t^2 := by positivity
    simp only [div_eq_mul_inv] at hl hr h₁ h₂ ha hb hc ⊢
    constructor
    · linarith only [hl, ha, hb, hc]
    · linarith only [hr, h₁, h₂]
  calc
    _ ≤ |rightArchDensity t - g| + |mu t - g| := by
      rw [abs_sub_comm (mu t) g]
      exact abs_sub_le _ _ _
    _ ≤ _ := by rw [add_div]; exact add_le_add hu hg

private theorem copy_inv_square_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, (∑ i : Copies T, 1/(copyOrdinate T i)^2) ≤ K := by
  classical
  let w := laplaceMass 1
  have hsum : Summable w := laplaceMass_summable (by norm_num)
  have w₀ : ∀ ρ, 0 ≤ w ρ := fun ρ => laplaceMass_nonneg 1 ρ (by norm_num)
  refine ⟨2 * ∑' ρ, w ρ, mul_nonneg (by norm_num) (tsum_nonneg w₀), ?_⟩
  intro T
  let e : {z // z ∈ cutoff T} ↪ ActualZeroGaussianLaplace.ActualZero :=
    ⟨fun z => ⟨z.1, (mem_cutoff.mp z.2).1⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun x : ActualZeroGaussianLaplace.ActualZero => x.val) h)⟩
  have hb (z : {z // z ∈ cutoff T}) :
      (zeroMult z.val : ℝ) * (1/z.val.im^2) ≤ 2*w (e z) := by
    obtain ⟨hz,hp,_⟩ := mem_cutoff.mp z.2
    have h₁ := one_lt_im_of_positive_zero hz hp
    have hd : decay 1 (e z) ≤ 2 * z.val.im^2 := by
      change 1^2 + z.val.im^2 - displacement (e z)^2 ≤ _
      nlinarith [sq_nonneg (displacement (e z))]
    have hpos := decay_pos (x := 1) (by norm_num) (e z)
    change (zeroMult z.val : ℝ) * (1/z.val.im^2) ≤ 2*((zeroMult z.val : ℝ)/decay 1 (e z))
    rw [mul_one_div, ← mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) hpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (zeroMult z.val))]
  have hm := hsum.sum_le_tsum ((cutoff T).attach.map e) (fun i _ => w₀ i)
  rw [Finset.sum_map] at hm
  rw [show (∑ i : Copies T, 1/(copyOrdinate T i)^2) = realSum T (fun z => 1/z.im^2)
    from (realSum_eq_copies T (fun z => 1/z.im^2)).symm, realSum, ← Finset.sum_attach]
  calc
    _ ≤ ∑ z ∈ (cutoff T).attach, 2*w (e z) := Finset.sum_le_sum (fun z _ => hb z)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hm (by norm_num)

/-- The exact difference of the right and central archimedean window averages. -/
def sampledArchDifference (T q : ℝ) : ℝ :=
  sampledRightArch T q - sampledHeightIncrement smoothCount T q

theorem sampledArchDifference_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T q : ℝ}, 1 < T → 0 ≤ q →
      |sampledArchDifference T q| ≤ C*q/(T * Real.log T ^ 2) := by
  obtain ⟨B,hB,hb⟩ := rightArchDensity_sub_gamma_bound
  obtain ⟨K,hK,hk⟩ := copy_inv_square_bound
  refine ⟨4*Real.pi^2*B*K, by positivity, ?_⟩
  intro T q hT hq
  have hL := Real.log_pos hT
  have hD : 0 < unfoldedCutoff T := div_pos (mul_pos (zero_lt_one.trans hT) hL) (by positivity)
  let δ := q / unfoldingScale T
  have hδ : 0 ≤ δ := div_nonneg hq (div_nonneg hL.le (by positivity))
  let a := copyOrdinate T
  let b := fun i : Copies T => min T (a i + δ)
  have hrow (i : Copies T) :
      |(∫ t in (a i)..(b i), rightArchDensity t) - (smoothCount (b i)-smoothCount (a i))| ≤
        (B*δ) * (1/(a i)^2) := by
    obtain ⟨hz,hp,hu⟩ := mem_cutoff.mp i.1.property
    have ha : 1 ≤ a i := (one_lt_im_of_positive_zero hz hp).le
    have hp' : 0 < a i := hp
    have hab : a i ≤ b i := le_min hu (le_add_of_nonneg_right hδ)
    have hdiff : b i - a i ≤ δ := by linarith only [min_le_right T (a i + δ)]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := b i)
      (f := fun t : ℝ => rightArchDensity t - mu t) (C := B/(a i)^2) (fun t ht => by
        have ht' : a i ≤ t := (show a i < t from (by rw [uIoc_of_le hab] at ht; exact ht.1)).le
        exact (hb t (ha.trans ht')).trans
          (div_le_div_of_nonneg_left hB.le (sq_pos_of_pos hp') (pow_le_pow_left₀ hp'.le ht' 2)))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hi
    rw [smoothCount_sub, ← intervalIntegral.integral_sub
      (continuous_rightArchDensity.intervalIntegrable _ _)
      ((RvM.mu_continuous gammaFacts).intervalIntegrable _ _)]
    calc
      _ ≤ B/(a i)^2 * (b i - a i) := hi
      _ ≤ B/(a i)^2 * δ := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by ring
  have htot := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Copies T))) => hrow i))
  rw [← Finset.mul_sum] at htot
  have hm := htot.trans (mul_le_mul_of_nonneg_left (hk T) (mul_nonneg hB.le hδ))
  rw [sampledArchDifference, sampledRightArch, sampledHeightIncrement, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos hD]
  apply (div_le_div_of_nonneg_right hm hD.le).trans_eq
  dsimp only [δ, unfoldingScale, unfoldedCutoff]
  field_simp [hL.ne', (zero_lt_one.trans hT).ne', Real.pi_ne_zero]
  ring

theorem sampledArchDifference_log_sq_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => Real.log T ^ 2 * sampledArchDifference T q) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := sampledArchDifference_bound
  refine squeeze_zero_norm' ?_ ((tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop).const_div_atTop (C*q))
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  change _ ≤ C*q/T
  apply (mul_le_mul_of_nonneg_left (h hT hq) (sq_nonneg _)).trans_eq
  field_simp [(Real.log_pos hT).ne', (zero_lt_one.trans hT).ne']

/-- The soft count exceeds the gamma count with an explicit second-order coefficient. -/
theorem sampledRightPoisson_sub_gamma_log_sq_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => Real.log T ^ 2 *
      (sampledRightPoisson T q - sampledHeightIncrement smoothCount T q))
      atTop (𝓝 (2 * q * ∑' n, rightLandauSquareTerm n)) := by
  have h := (sampledRightPoisson_sub_arch_log_sq_tendsto hq).add
    (sampledArchDifference_log_sq_tendsto hq)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with T
  unfold sampledArchDifference
  ring

theorem sampledRightPoisson_first_correction {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => Real.log T * (q - sampledRightPoisson T q))
      atTop (𝓝 (2 * (1 + Real.log (2 * Real.pi)) * q)) := by
  have h := (sampledGammaDrift_first_correction hq).sub
    ((sampledRightPoisson_sub_gamma_log_sq_tendsto hq.le).div_atTop Real.tendsto_log_atTop)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  field_simp [(Real.log_pos hT).ne']
  ring

theorem sampledRightPoisson_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledRightPoisson T q) atTop (𝓝 q) := by
  have h := ((sampledRightPoisson_first_correction hq).div_atTop Real.tendsto_log_atTop).const_sub q
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  field_simp [(Real.log_pos hT).ne']
  ring

end RiemannResearch.Analysis.MontgomeryPrimeTrace
