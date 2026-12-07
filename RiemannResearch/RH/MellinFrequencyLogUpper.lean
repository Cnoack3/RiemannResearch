import RiemannResearch.RH.MellinFrequencyDyadicGrowth
import RiemannResearch.RH.ParetoMobiusHeadInterpolation
import RiemannResearch.Analysis.RemoteLaplaceTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# An upper bound of logarithmic order for the legal Mellin diagonal

The established Möbius interpolation estimate controls the physical tail
on the entire legal prefix. On the head the squared norm of the critical
Mellin multiplier integrates to log X. Both estimates are uniform in the
real frequency. The choice X=(n + 1) ^ 4 is convenient, and no leading
asymptotic constant is asserted.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.MellinFrequency
open CoefficientStabilization

private theorem critical_kernel_norm_sq (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖paretoMellinKernel (criticalPoint t) x‖ ^ 2 = x⁻¹ := by
  rw [paretoMellinKernel_norm_sq _ hx, criticalPoint_re]
  norm_num [Real.rpow_neg_one]

private theorem critical_head_bound (f : ThresholdHilbert) (t : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖∫ x in Ioc 1 X, mellinWeightedStep f x * paretoMellinKernel (criticalPoint t) x‖ ≤
      ‖f‖ * Real.sqrt (Real.log X) := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hsub : Ioc (1 : ℝ) X ⊆ Ioi 1 := fun _ hx => hx.1
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 1 X) := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc 1 X) :=
      continuousOn_id.inv₀ fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : Measurable (paretoMellinKernel (criticalPoint t)) :=
    Complex.continuous_ofReal.measurable.pow_const _
  have hK : MemLp (paretoMellinKernel (criticalPoint t)) 2 (volume.restrict (Ioc 1 X)) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply hinv.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (critical_kernel_norm_sq t (zero_lt_one.trans hx.1)).symm
  have henergy : (∫ x in Ioc 1 X, ‖paretoMellinKernel (criticalPoint t) x‖ ^ 2) =
      Real.log X := by
    calc
      _ = ∫ x in Ioc 1 X, x⁻¹ := setIntegral_congr_fun measurableSet_Ioc
        (fun _ hx => critical_kernel_norm_sq t (zero_lt_one.trans hx.1))
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hX, integral_inv_of_pos zero_lt_one hX0, div_one]
  have hW := mellinWeightedStep_memLp f
  have hWi := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have hcut : (∫ x in Ioc 1 X, ‖mellinWeightedStep f x‖ ^ 2) ≤ ‖f‖ ^ 2 := by
    rw [← mellinWeightedStep_energy f]
    exact setIntegral_mono_set hWi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hc := RemoteLaplaceTail.norm_integral_mul_sq_le
    (hW.mono_measure (Measure.restrict_mono hsub le_rfl)) hK
  rw [henergy] at hc
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Real.log_nonneg hX)]
  exact hc.trans (mul_le_mul_of_nonneg_right hcut (Real.log_nonneg hX))

/-- Head Cauchy--Schwarz with the exact critical multiplier energy log X,
and the complete physical tail bounded by its convergent majorant. -/
theorem critical_mellin_cutoff_bound (f : ThresholdHilbert) {B : ℝ}
    (hf : ∀ j, |hilbertSequence f j| ≤ B) (t : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖paretoMellin f (criticalPoint t)‖ ≤ ‖f‖ * Real.sqrt (Real.log X) + 2 * B / Real.sqrt X := by
  let F (x : ℝ) := mellinWeightedStep f x * paretoMellinKernel (criticalPoint t) x
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hmajor {x : ℝ} (hx : 0 < x) : ‖F x‖ ≤ B * x ^ (-3 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(1 / 2 : ℝ) - 1 by ring, Real.rpow_sub hx, Real.rpow_one]
    unfold F mellinWeightedStep paretoMellinKernel
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hx, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.neg_re, criticalPoint_re]
    calc
      _ = |hilbertSequence f ⌊x⌋₊| * (x ^ (-(1 / 2):ℝ) / x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf _) (by positivity)
  have hmeas : Measurable F := (mellinWeightedStep_measurable f).mul
    (Complex.continuous_ofReal.measurable.pow_const _)
  have hi : IntegrableOn F (Ioi 1) := by
    have hi₀ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one
    apply (hi₀.const_mul B).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hmajor (zero_lt_one.trans hx)
  have hI : IntegrableOn F (Ioi X) := hi.mono_set (Ioi_subset_Ioi hX)
  have htail : ‖∫ x in Ioi X, F x‖ ≤ 2 * B / Real.sqrt X := by
    calc
      _ ≤ ∫ x in Ioi X, ‖F x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi X, B * x ^ (-3 / 2 : ℝ) := by
        apply integral_mono_ae hI.norm
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hX0).const_mul B)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hmajor (hX0.trans hx)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hX0,
          show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hX0.le, ← Real.sqrt_eq_rpow]
        ring
  have hd : Disjoint (Ioc (1 : ℝ) X) (Ioi X) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  have hu : Ioc (1 : ℝ) X ∪ Ioi X = Ioi 1 := by
    ext x
    change (1 < x ∧ x ≤ X ∨ X < x) ↔ 1 < x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hX.trans_lt h
    · intro hx
      rcases le_or_gt x X with h | h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
  change ‖∫ x in Ioi 1, F x‖ ≤ _
  rw [← hu, setIntegral_union hd measurableSet_Ioi (hi.mono_set fun _ hx => hx.1) hI]
  exact (norm_add_le _ _).trans (add_le_add (critical_head_bound f t hX) htail)

theorem legal_mellin_eval_log_upper (n : ℕ) (f : ThresholdHilbert) (hf : f ∈ finiteSpace n)
    (t : ℝ) :
    ‖paretoMellin f (criticalPoint t)‖ ≤
      (2 * Real.sqrt (Real.log ((n : ℝ) + 1)) + 8) * ‖f‖ := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hX : 1 ≤ (a ^ 2) ^ 2 := one_le_pow₀ (one_le_pow₀ ha)
  have h := critical_mellin_cutoff_bound f (finiteSpace_sequence_abs_le n f hf) t hX
  rw [Real.sqrt_sq (sq_nonneg a), Real.log_pow, Real.log_pow] at h
  have hs : Real.sqrt (2 * (2 * Real.log a)) = 2 * Real.sqrt (Real.log a) := by
    rw [show 2 * (2 * Real.log a) = 4 * Real.log a by ring, Real.sqrt_mul (by norm_num)]
    norm_num
  norm_num only [Nat.cast_ofNat] at h
  rw [hs] at h
  have hn : Real.sqrt (n : ℝ) ≤ a := by
    have hc := Real.sq_sqrt (Nat.cast_nonneg n)
    dsimp [a]
    nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 1)]
  have hb : 2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ) ≤ 4 * a ^ 2 := by
    calc
      _ ≤ 2 * (2 * (n : ℝ) + 1) * a := mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ _ := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have htail : 2 * (2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ) * ‖f‖) / a ^ 2 ≤ 8 * ‖f‖ := by
    apply (div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ha))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg f)]
  change _ ≤ (2 * Real.sqrt (Real.log a) + 8) * ‖f‖
  linarith only [h, htail]

/-- Uniform in the frequency, including critical zeros. Together with the
dyadic lower estimate this fixes the order of reciprocal intensity at every
fixed frequency with nonzero zeta envelope. -/
theorem legal_diagonal_log_upper (n : ℕ) (t : ℝ) :
    (kernel n t t).re ≤ 16 * Real.log ((n : ℝ) + 1) + 256 := by
  let A := 2 * Real.sqrt (Real.log ((n : ℝ) + 1)) + 8
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpart (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖) :
      ‖evalVector n t L‖ ≤ A := by
    let w := evalVector n t L
    have he := evalVector_apply n t L w (evalVector_mem n t L)
    have hh : ‖w‖ ^ 2 ≤ A * ‖w‖ := calc
      _ = L (paretoMellin w (criticalPoint t)) := by
        rw [he]
        exact (real_inner_self_eq_norm_sq w).symm
      _ ≤ _ := (le_abs_self _).trans (hL _)
      _ ≤ _ := legal_mellin_eval_log_upper n w (evalVector_mem n t L) t
    change ‖w‖ ≤ A
    by_cases hz : ‖w‖ = 0
    · simpa only [hz] using hA
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hh)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  rw [diagonal_eq_evalVector_norms]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpart Complex.reCLM Complex.abs_re_le_norm) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hpart Complex.imCLM Complex.abs_im_le_norm) 2
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  dsimp [A] at h1 h2
  nlinarith only [h1, h2, Real.sq_sqrt hlog, sq_nonneg (2 * Real.sqrt (Real.log ((n : ℝ) + 1)) - 8)]

/-- Bounds on the reciprocal of the diagonal density with respect to dt. -/
theorem legal_reciprocalIntensity_bounds {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : riemannZeta (criticalPoint t) ≠ 0) :
    2 * Real.pi / (16 * Real.log ((n : ℝ) + 1) + 256) ≤ 2 * Real.pi / (kernel n t t).re ∧
    2 * Real.pi / (kernel n t t).re ≤
      2 * Real.pi / ((Nat.log 2 (n + 1) : ℝ) * dyadicIntensity t) := by
  have hk : 1 ≤ Nat.log 2 (n + 1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.succ_ne_zero n)).mpr (by omega)
  have hk' : 0 < (Nat.log 2 (n + 1) : ℝ) := by exact_mod_cast (show 0 < Nat.log 2 (n + 1) by omega)
  have hpos := mul_pos hk' (dyadicIntensity_pos ht)
  have hlo := legal_diagonal_log_lower n t
  refine ⟨div_le_div_of_nonneg_left (by positivity) (hpos.trans_le hlo)
    (legal_diagonal_log_upper n t),
    div_le_div_of_nonneg_left (by positivity) hpos hlo⟩

end RiemannResearch.RH.Pareto.MellinFrequency

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.legal_reciprocalIntensity_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Pareto.MellinFrequency.legal_reciprocalIntensity_bounds
