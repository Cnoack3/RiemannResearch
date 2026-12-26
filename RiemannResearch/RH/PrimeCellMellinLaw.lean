import RiemannResearch.RH.PrimeCellNormalization
import RiemannResearch.RH.MellinFrequencyWindowEscape
import RiemannResearch.RH.PrimeMellinWindowMass

/-!
# The prime-only Mellin projection law and fixed windows

Source: the user's proposed kernel transport. The MellinModeOrthonormality,
MellinFrequencyRankGrowth, MellinWindowCount and MellinFrequencyWindowEscape
proofs in this repository treat all conductors. Here the columns are prime
only. Replace the dilation argument by the weak convergence and arithmetic
modulus of scaledGenerator. The finite count law uses the project's
formalization of the Bernoulli count identity of Hough, Krishnapur, Peres
and Virag, https://arxiv.org/abs/math/0503110, Theorem 7.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto.PrimeCell
open MellinFrequency
open RiemannResearch.Analysis.FiniteHilbertGram

/- The following implements the MellinModeOrthonormality argument for the
prime dictionary, then the finite projection law with these features. -/
open ProbabilityTheory

def primeFeature (j : ℕ) (t : ℝ) : ℂ :=
  paretoMellin (mode j) (criticalPoint t)

theorem primeFeature_continuous (j : ℕ) : Continuous (primeFeature j) := by
  obtain ⟨C, hC⟩ := mode_bounded j
  have hcrit : Continuous criticalPoint :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (paretoMellin_differentiableAt_of_bounded (mode j) hC
    (criticalPoint t) (by simp)).continuousAt.comp hcrit.continuousAt

def fourierPrime (j : ℕ) (ξ : ℝ) : ℂ :=
  primeFeature j (2 * Real.pi * ξ)

theorem fourierPrime_continuous (j : ℕ) : Continuous (fourierPrime j) :=
  (primeFeature_continuous j).comp (continuous_const.mul continuous_id)

theorem fourierPrime_ae (j : ℕ) :
    (fun ξ => paretoMellinLogFourier (mode j) ξ) =ᵐ[volume]
      fourierPrime j := by
  obtain ⟨C, hC⟩ := mode_bounded j
  exact paretoMellinLogFourier_ae_eq_of_bounded (mode j) hC

theorem fourierPrime_gram (i j : ℕ) :
    (∫ ξ, star (fourierPrime i ξ) * fourierPrime j ξ) =
      if i = j then (1 : ℂ) else 0 := by
  calc
    _ = inner ℂ (paretoMellinLogFourier (mode i))
        (paretoMellinLogFourier (mode j)) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fourierPrime_ae i, fourierPrime_ae j] with ξ hi hj
      rw [hi, hj]
      simp [RCLike.inner_apply, mul_comm]
    _ = (inner ℝ (mode i) (mode j) : ℂ) :=
      paretoMellinLogFourier_inner _ _
    _ = _ := by
      rw [(orthonormal_iff_ite.mp orth) i j]
      split_ifs <;> simp

theorem primeFeature_angular_gram (i j : ℕ) :
    (1 / (2 * Real.pi) : ℝ) •
      (∫ t, star (primeFeature i t) * primeFeature j t) =
        if i = j then (1 : ℂ) else 0 := by
  have hs := Measure.integral_comp_mul_left
    (fun t => star (primeFeature i t) * primeFeature j t) (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [abs_of_pos (inv_pos.mpr hpi)] at hs
  simpa only [fourierPrime, one_div] using hs.symm.trans (fourierPrime_gram i j)

theorem freq_gram (i j : ℕ) :
    (∫ t, star (primeFeature i t) * primeFeature j t ∂frequencyMeasure) =
      if i = j then (1 : ℂ) else 0 := by
  rw [frequencyMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  exact primeFeature_angular_gram i j

/-- The nonzero diagonal integral proves actual integrability; it cannot be
an artifact of Lean's value zero for a divergent Bochner integral. -/
theorem primeFeature_self_product_integrable (j : ℕ) :
    Integrable (fun t => star (primeFeature j t) * primeFeature j t) frequencyMeasure := by
  by_contra hn
  have h := freq_gram j j
  rw [integral_undef hn] at h
  simp at h

theorem primeFeature_memLp (j : ℕ) : MemLp (primeFeature j) 2 frequencyMeasure := by
  apply (memLp_two_iff_integrable_sq_norm
    (primeFeature_continuous j).measurable.aestronglyMeasurable).mpr
  convert (primeFeature_self_product_integrable j).re using 1
  funext t
  simp [Complex.sq_norm, Complex.normSq_apply]

def primeFamily (n : ℕ) (i : Fin n) : ℝ → ℂ := primeFeature i.val

theorem primeFamily_gram (n : ℕ) (i j : Fin n) :
    (∫ t, star (primeFamily n i t) * primeFamily n j t ∂frequencyMeasure) =
      if i = j then (1 : ℂ) else 0 := by
  simpa only [primeFamily, Fin.val_inj] using freq_gram i.val j.val

def primeLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  ContinuousProjectionDPP.law frequencyMeasure (primeFamily n)

instance primeLaw_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (primeLaw n) :=
  ContinuousProjectionDPP.isProbabilityMeasure_law_of_orthonormal (primeFamily n)
    (fun i => primeFeature_memLp i.val) (primeFamily_gram n)

def primeKernel (n : ℕ) := ContinuousProjectionDPP.kernel (primeFamily n)

theorem diagonal (n : ℕ) (t : ℝ) :
    (primeKernel n t t).re = ∑ i : Fin n, ‖primeFeature i.val t‖ ^ 2 := by
  simp only [primeKernel, ContinuousProjectionDPP.kernel, primeFamily, Complex.re_sum,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem diag_step (n : ℕ) (t : ℝ) :
    (primeKernel (n+1) t t).re = (primeKernel n t t).re + ‖primeFeature n t‖^2 := by
  rw [diagonal, diagonal, Fin.sum_univ_castSucc]
  rfl

theorem rank_mono (t : ℝ) : Monotone fun n => (primeKernel n t t).re := by
  apply monotone_nat_of_le_succ
  intro n
  rw [diag_step]
  linarith only [sq_nonneg ‖primeFeature n t‖]

private theorem mode_representation (a : ℕ → ℝ) (ha : Summable fun j => (a j) ^ 2) :
    ∃ w : ThresholdHilbert, ∀ j, inner ℝ w (mode j) = a j := by
  have hq : Summable (fun j => ‖a j‖^2) := by simpa only [Real.norm_eq_abs,sq_abs] using ha
  have hsum : Summable (fun j => a j • mode j) :=
    (orth.orthogonalFamily.summable_iff_norm_sq_summable a).mpr hq
  refine ⟨∑' j, a j • mode j, fun i => ?_⟩
  rw [real_inner_comm]
  change innerSL ℝ (mode i) (∑' j, a j • mode j) = _
  rw [ContinuousLinearMap.map_tsum _ hsum, tsum_eq_single i]
  · simp [innerSL_apply_apply, orth.1 i]
  · intro j hj
    simp [innerSL_apply_apply, orth.2 hj.symm]

/-- Agreement on the first n modes represents the chosen real component on the whole prefix. -/
theorem eval_real (L : ℂ →L[ℝ] ℝ) (t : ℝ) (w : ThresholdHilbert)
    (n : ℕ) (hw : ∀ j : Fin n, inner ℝ w (mode j.val) = L (primeFeature j.val t))
    (f : ThresholdHilbert) (hf : f ∈ primeSpan n) :
    L (paretoMellin f (criticalPoint t)) = inner ℝ w f := by
  let v (i : Fin n) := mode i.val
  let c (i : Fin n) := inner ℝ (v i) f
  have he := projection_eq_orthonormal_sum
    (orth.comp (fun i : Fin n => i.val) Fin.val_injective) f
  change (synthesisSpan (fun i : Fin n => mode i.val)).starProjection f =
    ∑ i : Fin n, c i • v i at he
  have hf' : f ∈ synthesisSpan (fun i : Fin n => mode i.val) := by
    exact hf
  rw [Submodule.starProjection_eq_self_iff.mpr hf'] at he
  have h : f = ∑ i : Fin n, c i • v i := he
  rw [h, paretoMellin_fintype_sum_of_bounded]
  · simp only [map_sum, paretoMellin_smul, map_smul, inner_sum,
      real_inner_smul_right, smul_eq_mul, v, hw, primeFeature]
  · intro i
    apply finiteSpace_sequence_bounded (prime n)
    apply primeSpan_le
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,rfl⟩
  · simp

private theorem probe_weak (w : ThresholdHilbert) :
    Tendsto (fun n => inner ℝ w (scaledGenerator (prime n))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, inner_zero_right] using
    (scaledGenerator_weak w).comp increasing.tendsto_atTop

/-- Every nonzero zeta envelope forces unbounded unscaled prime intensity. -/
theorem prime_diagonal_atTop {t : ℝ} (ht : riemannZeta (criticalPoint t) ≠ 0) :
    Tendsto (fun n => (primeKernel n t t).re) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  by_contra h
  have hB (n : ℕ) : (primeKernel n t t).re ≤ B := by
    apply le_of_lt
    apply lt_of_not_ge
    intro hn
    exact h (eventually_atTop.mpr ⟨n,fun m hm => hn.trans (rank_mono t hm)⟩)
  have hz : Summable (fun j => ‖primeFeature j t‖^2) := by
    apply summable_of_sum_range_le (fun j => sq_nonneg _) (c := B)
    intro n
    have hb := hB n
    rw [diagonal, Fin.sum_univ_eq_sum_range (fun j => ‖primeFeature j t‖^2) n] at hb
    exact hb
  have hs (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖) :
      Summable (fun j => (L (primeFeature j t))^2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hz
    intro j
    simpa only [← pow_two, sq_abs] using
      mul_self_le_mul_self (abs_nonneg _) (hL (primeFeature j t))
  obtain ⟨u,hu⟩ := mode_representation _ (hs Complex.reCLM Complex.abs_re_le_norm)
  obtain ⟨v,hv⟩ := mode_representation _ (hs Complex.imCLM Complex.abs_im_le_norm)
  have hre (n : ℕ) : (paretoMellin (scaledGenerator (prime n)) (criticalPoint t)).re =
      inner ℝ u (scaledGenerator (prime n)) :=
    eval_real _ t u _ (fun i => hu i.val) _ (scaled_mem n)
  have him (n : ℕ) : (paretoMellin (scaledGenerator (prime n)) (criticalPoint t)).im =
      inner ℝ v (scaledGenerator (prime n)) :=
    eval_real _ t v _ (fun i => hv i.val) _ (scaled_mem n)
  have hl : Tendsto
      (fun n => paretoMellin (scaledGenerator (prime n)) (criticalPoint t)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n => (paretoMellin (scaledGenerator (prime n)) (criticalPoint t)).re)
        atTop (𝓝 0) := by simpa only [hre] using probe_weak u
    have hi : Tendsto (fun n => (paretoMellin (scaledGenerator (prime n)) (criticalPoint t)).im)
        atTop (𝓝 0) := by simpa only [him] using probe_weak v
    have hc := ((Complex.continuous_ofReal.tendsto 0).comp hr).add
      (((Complex.continuous_ofReal.tendsto 0).comp hi).mul_const Complex.I)
    simpa only [Function.comp_def, Complex.re_add_im, Complex.ofReal_zero, zero_mul, add_zero,
      Pi.add_apply] using hc
  let c := ‖riemannZeta (criticalPoint t) / criticalPoint t‖
  have hc : 0 < c := norm_pos_iff.mpr (div_ne_zero ht (criticalPoint_ne_zero t))
  have hp : Tendsto (fun n => Real.sqrt (prime n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp increasing.tendsto_atTop)
  obtain ⟨j,hj,hm⟩ := ((hp.eventually (eventually_gt_atTop 2)).and
    (hl.norm.eventually (gt_mem_nhds (by simpa using half_pos hc : ‖(0:ℂ)‖ < c / 2)))).exists
  have he := (abs_le.mp (scaledGenerator_modulus (prime j) (isPrime j).pos t)).1
  have hlt : 1 / Real.sqrt (prime j : ℝ) < 1/2 := by
    exact one_div_lt_one_div_of_lt (by norm_num) hj
  dsimp only [c] at hm hc
  linarith only [he, hm, mul_lt_mul_of_pos_right hlt hc]

open RiemannResearch.Probability
open scoped ENNReal

def eigen (n : ℕ) (I : Set ℝ) : Fin n → ℝ :=
  (ContinuousProjectionDPP.windowCompression_isHermitian
    frequencyMeasure (primeFamily n) I).eigenvalues

theorem eigen_mem_Icc (n : ℕ) {I : Set ℝ}
    (hI : MeasurableSet I) (i : Fin n) :
    eigen n I i ∈ Set.Icc (0 : ℝ) 1 :=
  ContinuousProjectionDPP.windowCompression_eigenvalues_mem_Icc frequencyMeasure
    (primeFamily n) (fun i => primeFeature_memLp i.val) (primeFamily_gram n) hI i

theorem count_pgf (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    (z : ℝ) :
    (∫ x, z ^ mellinWindowCount n I x ∂primeLaw n) =
      ∏ i, (1 - eigen n I i + z * eigen n I i) :=
  ContinuousProjectionDPP.windowCount_generating_spectral
    (primeFamily n) (fun i => primeFeature_memLp i.val) (primeFamily_gram n) hI z

theorem moments (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I) :
    (∫ x, (mellinWindowCount n I x : ℝ) ∂primeLaw n) =
        ∑ i, eigen n I i ∧
      variance (fun x => (mellinWindowCount n I x : ℝ)) (primeLaw n) =
        ∑ i, eigen n I i * (1 - eigen n I i) :=
  count_moments_of_generating _ (mellinWindowCount_measurable n hI)
    (mellinWindowCount_finite_range n I) _ (eigen_mem_Icc n hI)
    (count_pgf n hI)

/-- The mean is the integral of the actual inverse-Gram Mellin intensity. -/
theorem mean_trace (n : ℕ) {I : Set ℝ}
    (hI : MeasurableSet I) :
    (∫ x, (mellinWindowCount n I x : ℝ) ∂primeLaw n) =
      ∫ t in I, (primeKernel n t t).re ∂frequencyMeasure := by
  rw [(moments n hI).1]
  have ht := ContinuousProjectionDPP.windowCompression_trace frequencyMeasure
    (primeFamily n) (fun i => primeFeature_memLp i.val) I
  have hs := (ContinuousProjectionDPP.windowCompression_isHermitian
    frequencyMeasure (primeFamily n) I).trace_eq_sum_eigenvalues
  have hint : Integrable (fun t => primeKernel n t t) (frequencyMeasure.restrict I) := by
    unfold primeKernel
    exact (ContinuousProjectionDPP.kernel_diagonal_integrable
      (primeFamily n) (fun i => primeFeature_memLp i.val)).integrableOn
  have hreal := integral_re hint
  change (∫ t in I, (primeKernel n t t).re ∂frequencyMeasure) =
    (∫ t in I, primeKernel n t t ∂frequencyMeasure).re at hreal
  rw [hreal]
  have h := congrArg Complex.re (hs.symm.trans ht)
  simpa [eigen, primeKernel] using h

theorem lower_tail (n : ℕ) {I : Set ℝ}
    (hI : MeasurableSet I) (a t : ℝ) (ht : 0 ≤ t) :
    (primeLaw n).real {x | (mellinWindowCount n I x : ℝ) ≤ a} ≤
      Real.exp (t * a) *
        ∏ i, (1 - eigen n I i +
          Real.exp (-t) * eigen n I i) :=
  count_lower_tail_le_product
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (mellinWindowCount_measurable n hI))
    (mellinWindowCount_le n I) (count_pgf n hI) a t ht

theorem trace_integrable (n : ℕ) : Integrable (fun t => (primeKernel n t t).re)
    frequencyMeasure := by
  unfold primeKernel
  exact (ContinuousProjectionDPP.kernel_diagonal_integrable
    (primeFamily n) (fun i => primeFeature_memLp i.val)).re

theorem prime_trace_atTop {I : Set ℝ} (hi : frequencyMeasure I ≠ 0) :
    Tendsto (fun n => ∫ t in I, (primeKernel n t t).re ∂frequencyMeasure) atTop atTop := by
  let ν := frequencyMeasure.restrict I
  let F := fun (n : ℕ) (t : ℝ) => ENNReal.ofReal (primeKernel n t t).re
  have hF (n : ℕ) : Measurable (F n) := by
    apply ENNReal.measurable_ofReal.comp
    simp only [diagonal]
    exact (continuous_finsetSum Finset.univ fun (i : Fin n) _ =>
      (primeFeature_continuous i.val).norm.pow 2).measurable
  have hm (t : ℝ) : Monotone fun n => F n t :=
    fun _ _ h => ENNReal.ofReal_le_ofReal (rank_mono t h)
  have hsup : (fun t => ⨆ n, F n t) =ᵐ[ν] fun _ => ∞ := by
    filter_upwards [ae_restrict_of_ae (s := I) zeta_ne_zero_ae] with t ht
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hm t))
      (ENNReal.tendsto_ofReal_atTop.comp (prime_diagonal_atTop ht))
  have hval : (⨆ n, ∫⁻ t, F n t ∂ν) = ∞ := by
    rw [← lintegral_iSup_ae hF (fun n => Filter.Eventually.of_forall
      (fun t => hm t (Nat.le_succ n))), lintegral_congr_ae hsup, lintegral_const]
    simp [ν, hi]
  have hlim := tendsto_atTop_iSup (show Monotone (fun n => ∫⁻ t, F n t ∂ν) from
    fun _ _ h => lintegral_mono (fun t => hm t h))
  rw [hval] at hlim
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  have he (n : ℕ) : ENNReal.ofReal (∫ t in I, (primeKernel n t t).re ∂frequencyMeasure) =
      ∫⁻ t, F n t ∂ν := by
    apply ofReal_integral_eq_lintegral_ofReal (trace_integrable n).integrableOn
    exact Filter.Eventually.of_forall fun t => by
      change 0 ≤ (primeKernel n t t).re
      rw [diagonal]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  simpa only [he] using hlim

theorem prime_mean_atTop {I : Set ℝ} (hI : MeasurableSet I)
    (hi : frequencyMeasure I ≠ 0) :
    Tendsto (fun n => ∫ x, (mellinWindowCount n I x : ℝ) ∂primeLaw n) atTop atTop := by
  simpa only [mean_trace _ hI] using
    (prime_trace_atTop hi)

theorem prime_bounded_count_tendsto_zero {I : Set ℝ} (hI : MeasurableSet I)
    (hi : frequencyMeasure I ≠ 0) (a : ℝ) :
    Tendsto (fun n => (primeLaw n).real {x | (mellinWindowCount n I x : ℝ) ≤ a})
      atTop (𝓝 0) := by
  let T := fun n => ∫ x, (mellinWindowCount n I x : ℝ) ∂primeLaw n
  have hT : Tendsto (fun n => T n / 2) atTop atTop :=
    (prime_mean_atTop hI hi).atTop_div_const (by norm_num)
  have he : Tendsto (fun n => Real.exp (Real.log 2*a)*Real.exp (-(T n/2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hT).const_mul (Real.exp (Real.log 2*a))
  apply squeeze_zero (fun _ => measureReal_nonneg) _ he
  intro n
  have h0 := lower_tail n hI a (Real.log 2) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ _ := h0
    _ ≤ Real.exp (Real.log 2*a) * ∏ i, Real.exp (-(eigen n I i / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
      apply Finset.prod_le_prod
      · intro i _
        have h := eigen_mem_Icc n hI i
        linarith only [h.1,h.2]
      · intro i _
        linarith only [Real.add_one_le_exp (-(eigen n I i/2))]
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
        ← (moments n hI).1]

theorem prime_hole_tendsto_zero {I : Set ℝ} (hI : MeasurableSet I)
    (hi : frequencyMeasure I ≠ 0) :
    Tendsto (fun n => (primeLaw n).real {x | mellinWindowCount n I x = 0})
      atTop (𝓝 0) := by
  simpa using prime_bounded_count_tendsto_zero hI hi 0

/-- Contradicts any proposed fixed-window law with a positive probability
of an empty window. In particular, any unit intensity process has such a
window when its length is less than one. -/
theorem no_positive_hole_limit {I : Set ℝ} (hI : MeasurableSet I)
    (hi : frequencyMeasure I ≠ 0) {q : ℝ} (hq : 0 < q) :
    ¬ Tendsto (fun n => (primeLaw n).real {x | mellinWindowCount n I x = 0})
      atTop (𝓝 q) :=
  fun he => hq.ne (tendsto_nhds_unique (prime_hole_tendsto_zero hI hi) he)

theorem vanish_at_zero {t : ℝ} (hz : riemannZeta (criticalPoint t) = 0) (n : ℕ) :
    (primeKernel n t t).re = 0 := by
  rw [diagonal]
  apply Finset.sum_eq_zero
  intro i _
  have hm : mode i.val ∈ primeSpan n := Submodule.subset_span ⟨i, rfl⟩
  rw [primeFeature, finiteLegalFeature_at_criticalZero _ (primeSpan_le _ hm) hz]
  simp

end RiemannResearch.RH.Pareto.PrimeCell
