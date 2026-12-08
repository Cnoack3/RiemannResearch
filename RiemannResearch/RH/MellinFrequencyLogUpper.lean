import RiemannResearch.RH.MellinFrequencyDyadicGrowth
import RiemannResearch.RH.ParetoBoundedMellinLinearity
import RiemannResearch.RH.ParetoMobiusHeadInterpolation
import RiemannResearch.Analysis.RemoteLaplaceTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# An upper bound of logarithmic order for the legal Mellin diagonal

The established Möbius interpolation estimate controls the physical tail
on the entire legal prefix. On the head the squared norm of the critical
Mellin multiplier integrates to log X. Both estimates are uniform in the
real frequency. Pairing the two real evaluation vectors as a single complex
step and cutting at X=(n+1)^3 gives a diagonal upper bound with leading
coefficient three. Its optimality is open.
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

private theorem critical_band_bound {W : ℝ → ℂ} {N : ℝ} (hN : 0 ≤ N)
    (hW : MemLp W 2 (volume.restrict (Ioi 1)))
    (hE : (∫ x in Ioi 1, ‖W x‖ ^ 2) ≤ N ^ 2) (t : ℝ) {Y X : ℝ} (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    ‖∫ x in Ioc Y X, W x * paretoMellinKernel (criticalPoint t) x‖ ≤
      N * Real.sqrt (Real.log (X / Y)) := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hX0 : 0 < X := hY0.trans_le hYX
  have hratio : 1 ≤ X / Y := (one_le_div hY0).mpr hYX
  have hsub : Ioc Y X ⊆ Ioi 1 := fun _ hx => hY.trans_lt hx.1
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc Y X) := by
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc Y X) :=
      continuousOn_id.inv₀ fun x hx => ne_of_gt (hY0.trans_le hx.1)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : Measurable (paretoMellinKernel (criticalPoint t)) :=
    Complex.continuous_ofReal.measurable.pow_const _
  have hK : MemLp (paretoMellinKernel (criticalPoint t)) 2 (volume.restrict (Ioc Y X)) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply hinv.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (critical_kernel_norm_sq t (hY0.trans hx.1)).symm
  have henergy : (∫ x in Ioc Y X, ‖paretoMellinKernel (criticalPoint t) x‖ ^ 2) =
      Real.log (X / Y) := by
    calc
      _ = ∫ x in Ioc Y X, x⁻¹ := setIntegral_congr_fun measurableSet_Ioc
        (fun _ hx => critical_kernel_norm_sq t (hY0.trans hx.1))
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hYX, integral_inv_of_pos hY0 hX0]
  have hWi := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have hcut : (∫ x in Ioc Y X, ‖W x‖ ^ 2) ≤ N ^ 2 :=
    (setIntegral_mono_set hWi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans hE
  have hc := RemoteLaplaceTail.norm_integral_mul_sq_le
    (hW.mono_measure (Measure.restrict_mono hsub le_rfl)) hK
  rw [henergy] at hc
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hN (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Real.log_nonneg hratio)]
  exact hc.trans (mul_le_mul_of_nonneg_right hcut (Real.log_nonneg hratio))

/-- From Y to X the critical multiplier has exact squared energy log(X/Y).
The absolute majorant controls the entire tail beyond X. -/
theorem critical_complex_step_tail_bound (v : ℕ → ℂ) {B N : ℝ}
    (hv : ∀ j, ‖v j‖ ≤ B) (hN : 0 ≤ N)
    (hW : MemLp (fun x : ℝ => v ⌊x⌋₊ / (x : ℂ)) 2 (volume.restrict (Ioi 1)))
    (hE : (∫ x : ℝ in Ioi 1, ‖v ⌊x⌋₊ / (x : ℂ)‖ ^ 2) ≤ N ^ 2)
    (t : ℝ) {Y X : ℝ} (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    ‖∫ x : ℝ in Ioi Y, v ⌊x⌋₊ * (x : ℂ) ^ (-criticalPoint t - 1)‖ ≤
      N * Real.sqrt (Real.log (X / Y)) + 2 * B / Real.sqrt X := by
  let F (x : ℝ) := (v ⌊x⌋₊ / (x : ℂ)) * paretoMellinKernel (criticalPoint t) x
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hX0 : 0 < X := hY0.trans_le hYX
  have hmajor {x : ℝ} (hx : 0 < x) : ‖F x‖ ≤ B * x ^ (-3 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(1 / 2 : ℝ) - 1 by ring, Real.rpow_sub hx, Real.rpow_one]
    unfold F paretoMellinKernel
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.neg_re, criticalPoint_re]
    calc
      _ = ‖v ⌊x⌋₊‖ * (x ^ (-(1 / 2):ℝ) / x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hv _) (by positivity)
  have hmeas : Measurable F := (((measurable_of_countable v).comp Nat.measurable_floor).div
    Complex.continuous_ofReal.measurable).mul (Complex.continuous_ofReal.measurable.pow_const _)
  have hi : IntegrableOn F (Ioi Y) := by
    have hi₀ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hY0
    apply (hi₀.const_mul B).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hmajor (hY0.trans hx)
  have hI : IntegrableOn F (Ioi X) := hi.mono_set (Ioi_subset_Ioi hYX)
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
  have hd : Disjoint (Ioc Y X) (Ioi X) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  have hu : Ioc Y X ∪ Ioi X = Ioi Y := Ioc_union_Ioi_eq_Ioi hYX
  have he : (∫ x : ℝ in Ioi Y, v ⌊x⌋₊ * (x : ℂ) ^ (-criticalPoint t - 1)) =
      ∫ x in Ioi Y, F x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hY0.trans hx).ne'
    dsimp [F, paretoMellinKernel]
    rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]
    ring
  rw [he]
  rw [← hu, setIntegral_union hd measurableSet_Ioi (hi.mono_set fun _ hx => hx.1) hI]
  exact (norm_add_le _ _).trans (add_le_add (critical_band_bound hN hW hE t hY hYX) htail)

/-- Head Cauchy–Schwarz with exact multiplier energy log X and an absolute
bound for the whole physical tail. -/
theorem critical_mellin_cutoff_bound (f : ThresholdHilbert) {B : ℝ}
    (hf : ∀ j, |hilbertSequence f j| ≤ B) (t : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖paretoMellin f (criticalPoint t)‖ ≤ ‖f‖ * Real.sqrt (Real.log X) + 2 * B / Real.sqrt X := by
  rw [paretoMellin_eq_step_integral]
  have h := critical_complex_step_tail_bound (fun j => (hilbertSequence f j : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf) (norm_nonneg f)
    (mellinWeightedStep_memLp f) (mellinWeightedStep_energy f).le t (Y := 1) le_rfl hX
  simpa only [div_one] using h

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

/-- Discrete weighted energy gives both square integrability and the exact
continuous norm of a complex physical step. -/
theorem complexStep_memLp_energy {v : ℕ → ℂ} {E : ℝ}
    (h : HasSum (fun k => paretoWeight k * ‖v (k + 1)‖ ^ 2) E) :
    MemLp (fun x : ℝ => v ⌊x⌋₊ / (x : ℂ)) 2 (volume.restrict (Ioi 1)) ∧
      (∫ x : ℝ in Ioi 1, ‖v ⌊x⌋₊ / (x : ℂ)‖ ^ 2) = E := by
  have hi : Summable (fun k => positiveWeight k * ‖v k‖ ^ 2) :=
    (summable_nat_add_iff 1).mp (by simpa only [positiveWeight_succ] using h.summable)
  have he : (∑' k, positiveWeight k * ‖v k‖ ^ 2) = E := by
    rw [hi.tsum_eq_zero_add]
    simpa only [show positiveWeight 0 = 0 by simp [positiveWeight], zero_mul, zero_add, positiveWeight_succ]
      using h.tsum_eq
  have hw (x : ℝ) : ‖v ⌊x⌋₊ / (x : ℂ)‖ ^ 2 = ‖v ⌊x⌋₊‖ ^ 2 / x ^ 2 := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · have hm : Measurable (fun x : ℝ => v ⌊x⌋₊ / (x : ℂ)) :=
      ((measurable_of_countable v).comp Nat.measurable_floor).div Complex.continuous_ofReal.measurable
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    simp_rw [hw]
    exact paretoStepEnergy_integrable (fun k => ‖v k‖) hi
  · simp_rw [hw]
    exact (paretoStep_energy_identity (fun k => ‖v k‖) hi).trans he

/-- Pair the real and imaginary evaluation vectors of the actual inverse-Gram
kernel. Any estimate for the resulting bounded complex steps controls its diagonal. -/
theorem legal_diagonal_of_complex_step_bound (n : ℕ) (t : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (v : ℕ → ℂ) (N : ℝ), 0 ≤ N →
      (∀ j, ‖v j‖ ≤ 2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ) * N) →
      HasSum (fun k => paretoWeight k * ‖v (k + 1)‖ ^ 2) (N ^ 2) →
      ‖∫ x : ℝ in Ioi 1, v ⌊x⌋₊ * (x : ℂ) ^ (-criticalPoint t - 1)‖ ≤ A * N) :
    (kernel n t t).re ≤ A ^ 2 := by
  let f := evalVector n t Complex.reCLM
  let g := evalVector n t Complex.imCLM
  let D := Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2)
  let C := 2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ)
  have hD : D ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hf := finiteSpace_sequence_abs_le n f (evalVector_mem n t Complex.reCLM)
  have hg := finiteSpace_sequence_abs_le n g (evalVector_mem n t Complex.imCLM)
  let v (j : ℕ) : ℂ := ⟨hilbertSequence f j, -hilbertSequence g j⟩
  have hvsq (j : ℕ) : ‖v j‖ ^ 2 = hilbertSequence f j ^ 2 + hilbertSequence g j ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [v]
    ring
  have hv (j : ℕ) : ‖v j‖ ≤ C * D := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 hD0)).mp
    have hf' := pow_le_pow_left₀ (abs_nonneg _) (hf j) 2
    have hg' := pow_le_pow_left₀ (abs_nonneg _) (hg j) 2
    change |hilbertSequence f j| ^ 2 ≤ (C * ‖f‖) ^ 2 at hf'
    change |hilbertSequence g j| ^ 2 ≤ (C * ‖g‖) ^ 2 at hg'
    rw [sq_abs] at hf' hg'
    rw [hvsq, mul_pow, hD]
    nlinarith only [hf', hg']
  have hsq (u : ThresholdHilbert) : HasSum (fun k => (u k) ^ 2) (‖u‖ ^ 2) := by
    rw [hilbert_norm_sq]
    exact (hilbert_coordinate_square_summable u).hasSum
  have hw (k : ℕ) : paretoWeight k * ‖v (k + 1)‖ ^ 2 = (f k) ^ 2 + (g k) ^ 2 := by
    rw [hvsq, mul_add, ← positiveWeight_succ, hilbertSequence_weighted_square,
      hilbertSequence_weighted_square]
  have hE : HasSum (fun k => paretoWeight k * ‖v (k + 1)‖ ^ 2) (D ^ 2) := by
    simp_rw [hw, hD]
    exact (hsq f).add (hsq g)
  have hcut := hstep v D hD0 hv hE
  let s := criticalPoint t
  have hs : 0 < s.re := by rw [show s.re = 1 / 2 from criticalPoint_re t]; norm_num
  have he : (∫ x : ℝ in Ioi 1, v ⌊x⌋₊ * (x : ℂ) ^ (-s - 1)) =
      paretoMellin f s - Complex.I * paretoMellin g s := by
    have hv' (j : ℕ) : v j = (hilbertSequence f j : ℂ) -
        Complex.I * (hilbertSequence g j : ℂ) := by
      apply Complex.ext <;> simp [v, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im]
    rw [paretoMellin_eq_step_integral, paretoMellin_eq_step_integral]
    simp_rw [hv', sub_mul, mul_assoc]
    rw [integral_sub (@paretoMellin_step_integrable_of_bounded f _ hf s hs)
      ((@paretoMellin_step_integrable_of_bounded g _ hg s hs).const_mul Complex.I), integral_const_mul]
  have hRe : (paretoMellin f s).re = ‖f‖ ^ 2 :=
    (evalVector_apply n t Complex.reCLM f (evalVector_mem n t _)).trans (real_inner_self_eq_norm_sq f)
  have hIm : (paretoMellin g s).im = ‖g‖ ^ 2 :=
    (evalVector_apply n t Complex.imCLM g (evalVector_mem n t _)).trans (real_inner_self_eq_norm_sq g)
  have hreal : (paretoMellin f s - Complex.I * paretoMellin g s).re = D ^ 2 := by
    simp [Complex.sub_re, Complex.mul_re, hRe, hIm, hD]
  rw [he] at hcut
  have hle : D ^ 2 ≤ A * D := by
    rw [← hreal]
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hcut
  have hroot : D ≤ A := by
    rcases eq_or_lt_of_le hD0 with h | h
    · simpa only [← h] using hA
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hle) h
  rw [diagonal_eq_evalVector_norms, ← hD]
  exact pow_le_pow_left₀ hD0 hroot 2

/-- Head and tail estimate on the paired real and imaginary evaluations. -/
theorem legal_diagonal_cutoff_upper (n : ℕ) (t : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    (kernel n t t).re ≤ (Real.sqrt (Real.log X) +
      2 * (2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ)) / Real.sqrt X) ^ 2 := by
  apply legal_diagonal_of_complex_step_bound n t (by positivity)
  intro v N hN hv he
  obtain ⟨hm, hE⟩ := complexStep_memLp_energy he
  have h := critical_complex_step_tail_bound v hv hN hm hE.le t (Y := 1) le_rfl hX
  rw [div_one] at h
  exact h.trans_eq (by ring)

/-- Every cutoff at or above the cubic length has bounded physical tail cost. -/
theorem cubic_tail_factor_le (n : ℕ) {X : ℝ} (hX : ((n : ℝ) + 1) ^ 3 ≤ X) :
    2 * (2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ)) / Real.sqrt X ≤ 8 := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hs : Real.sqrt (a ^ 3) = a * Real.sqrt a := by
    rw [show a ^ 3 = a ^ 2 * a by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha0.le]
  have hb : 2 * (2 * (2 * (n : ℝ) + 1) * Real.sqrt (n : ℝ)) / Real.sqrt (a ^ 3) ≤ 8 := by
    rw [hs, div_le_iff₀ (mul_pos ha0 (Real.sqrt_pos.mpr ha0))]
    have h := mul_le_mul (show 2 * (2 * (n : ℝ) + 1) ≤ 4 * a by dsimp [a]; linarith)
      (Real.sqrt_le_sqrt (show (n : ℝ) ≤ a by dsimp [a]; linarith))
      (Real.sqrt_nonneg _) (by positivity)
    linarith only [h]
  exact (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (pow_pos ha0 3))
    (Real.sqrt_le_sqrt hX)).trans hb

/-- A cubic physical cutoff leaves a bounded tail. The squared bound has
leading coefficient three in log(rank+1), uniformly in the frequency. -/
theorem legal_diagonal_cubic_log_upper (n : ℕ) (t : ℝ) :
    (kernel n t t).re ≤ (Real.sqrt (3 * Real.log ((n : ℝ) + 1)) + 8) ^ 2 := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb := cubic_tail_factor_le n (X := a ^ 3) le_rfl
  have hbound := legal_diagonal_cutoff_upper n t (one_le_pow₀ (n := 3) ha)
  rw [Real.log_pow] at hbound
  refine hbound.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  simpa only [Nat.cast_ofNat, a] using add_le_add (le_refl (Real.sqrt (3 * Real.log a))) hb

/-- The same additive constant as the original estimate permits coefficient four. -/
theorem legal_diagonal_log_upper_four (n : ℕ) (t : ℝ) :
    (kernel n t t).re ≤ 4 * Real.log ((n : ℝ) + 1) + 256 := by
  have hlog := Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs := Real.sq_sqrt (show 0 ≤ 3 * Real.log ((n : ℝ) + 1) by positivity)
  exact (legal_diagonal_cubic_log_upper n t).trans (by
    nlinarith only [hs, sq_nonneg (Real.sqrt (3 * Real.log ((n : ℝ) + 1)) - 24)])

/-- Uniform in the frequency, including critical zeros. -/
theorem legal_diagonal_log_upper (n : ℕ) (t : ℝ) :
    (kernel n t t).re ≤ 16 * Real.log ((n : ℝ) + 1) + 256 := by
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (legal_diagonal_log_upper_four n t).trans (by linarith only [hlog])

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
