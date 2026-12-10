import RiemannResearch.RH.ParetoOccupationVariance
import RiemannResearch.RH.MellinFiniteOccupationLaw
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Intrinsic mode noise and spatial leakage of the summable occupation law

The finite two-layer laws provide a trace identity. Their first and second
factorial integrals converge to those of the constructed continuum law.
The product of the two diagonal masses dominates the cross-window energy.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal ComplexConjugate
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations.FiniteLaw
open RiemannResearch.Probability.FiniteSelection ProbabilityTheory.ContinuousProjectionDPP

abbrev prefixOccupationWeights (b : Schedule) (n : ℕ) (i : Fin n) := b.weight i.val

private def prefixMoment (b : Schedule) (B : Set ℝ) (k n : ℕ) : ℂ :=
  ∫ x, prefixDensity b n k x ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B)

private theorem prefix_minors (b : Schedule) (B : Set ℝ) (n k : ℕ) :
    prefixMoment b B k n = ∑ f : Fin k → Fin n,
      ((weightedGram (prefixOccupationWeights b n) B).submatrix f f).det := by
  let θ := prefixOccupationWeights b n
  let ψ := observedMode θ
  have hc (i j : Fin n) : Integrable (fun t => conj (ψ i t) * ψ j t) (frequencyMeasure.restrict B) :=
    (integrable_cross_of_memLp ψ (observed_memLp θ) i j).integrableOn
  have hG : featureCrossGram (frequencyMeasure.restrict B) ψ = weightedGram θ B := observed_gram θ B
  have H := integral_kernel_tupleDet_eq_sum_submatrix ψ hc k
  rw [hG] at H
  exact H

private theorem sum_one_minor {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    (∑ f : Fin 1 → Fin n, (Q.submatrix f f).det) = Q.trace := by
  simp only [Matrix.det_fin_one,Matrix.submatrix_apply]
  exact (Equiv.funUnique (Fin 1) (Fin n)).sum_comp (fun i => Q i i)

private theorem sum_two_minors {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    (∑ f : Fin 2 → Fin n, (Q.submatrix f f).det) = Q.trace^2-(Q*Q).trace := by
  calc
    _ = ∑ p : Fin n × Fin n, (Q p.1 p.1*Q p.2 p.2-Q p.1 p.2*Q p.2 p.1) := by
      simp only [Matrix.det_fin_two,Matrix.submatrix_apply]
      exact (finTwoArrowEquiv (Fin n)).sum_comp (fun p => Q p.1 p.1*Q p.2 p.2-Q p.1 p.2*Q p.2 p.1)
    _ = _ := by
      simp only [Fintype.sum_prod_type,Finset.sum_sub_distrib,Matrix.trace,Matrix.diag,Matrix.mul_apply,pow_two]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- The finite visible-count variances converge on every Borel window. -/
theorem finite_variance_tendsto (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) :
    Tendsto (fun n => variance (fun x => (windowCount (visible B) x : ℝ))
      (samplingLaw (prefixOccupationWeights b n))) atTop
      (𝓝 (variance (fun c => (count B c : ℝ)) (continuum b))) := by
  have hlim (k : ℕ) : Tendsto (fun n => (prefixMoment b B k n).re) atTop
      (𝓝 (integratedCorrelation b B k)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (integral_density_limit b B k)
  rw [count_variance_correlations b hB]
  apply (((hlim 1).add (hlim 2)).sub ((hlim 1).pow 2)).congr
  intro n
  let θ := prefixOccupationWeights b n
  let Q := weightedGram θ B
  have hθ (i : Fin n) := b.bounds i.val
  have e₁ : prefixMoment b B 1 n = Q.trace := (prefix_minors b B n 1).trans (sum_one_minor Q)
  have e₂ : prefixMoment b B 2 n = Q.trace^2-(Q*Q).trace :=
    (prefix_minors b B n 2).trans (sum_two_minors Q)
  have him : Q.trace.im = 0 := by
    simp only [Q,Matrix.trace,Matrix.diag,Complex.im_sum,weightedGram_diag θ hθ B,
      Complex.ofReal_im,Finset.sum_const_zero]
  change (prefixMoment b B 1 n).re+(prefixMoment b B 2 n).re-(prefixMoment b B 1 n).re^2 =
    variance (fun x => (windowCount (visible B) x : ℝ)) (samplingLaw θ)
  rw [visible_count_variance θ hθ B hB,e₁,e₂]
  change Q.trace.re+(Q.trace^2-(Q*Q).trace).re-Q.trace.re^2=(Q.trace-(Q*Q).trace).re
  simp only [Complex.sub_re,pow_two,Complex.mul_re,him,zero_mul,sub_zero]
  ring

private abbrev row (b : Schedule) (n : ℕ) (t : ℝ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => MellinOccupations.feature b.weight i.val t

private theorem row_norm_le (b : Schedule) (n : ℕ) {t : ℝ} (ht : diagonalMass b t ≠ ⊤) :
    ‖row b n t‖^2 ≤ (diagonalMass b t).toReal := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i : Fin n, ‖MellinOccupations.feature b.weight i.val t‖^2) ≤ _
  rw [← Finset.sum_range (n := n) (fun j => ‖MellinOccupations.feature b.weight j t‖^2),
    diagonalMass,ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  exact (good_summable b ht).sum_le_tsum _ (fun _ _ => sq_nonneg _)

def prefixKernelEnergy (b : Schedule) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  ‖kernel (observedMode (prefixOccupationWeights b n)) z.1 z.2‖^2

private theorem prefix_kernel_energy_bound (b : Schedule) (n : ℕ) {z : ℝ × ℝ}
    (hx : diagonalMass b z.1 ≠ ⊤) (hy : diagonalMass b z.2 ≠ ⊤) :
    prefixKernelEnergy b n z ≤ (diagonalMass b z.1).toReal*(diagonalMass b z.2).toReal := by
  have hk : kernel (observedMode (prefixOccupationWeights b n)) z.1 z.2 =
      inner ℂ (row b n z.2) (row b n z.1) := by
    change (∑ i : Fin n, MellinOccupations.feature b.weight i.val z.1 *
      star (MellinOccupations.feature b.weight i.val z.2)) = _
    simp only [row,PiLp.inner_apply,RCLike.inner_apply]
    rfl
  have hs := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (row b n z.2) (row b n z.1)) 2
  rw [mul_pow,mul_comm] at hs
  rw [prefixKernelEnergy,hk]
  exact hs.trans (mul_le_mul (row_norm_le b n hx) (row_norm_le b n hy)
    (sq_nonneg _) ENNReal.toReal_nonneg)

theorem cross_window_leakage_limit (b : Schedule) (B C : Set ℝ) :
    Tendsto (fun n => ∫ x in B, ∫ y in C, prefixKernelEnergy b n (x,y) ∂frequencyMeasure ∂frequencyMeasure)
      atTop (𝓝 (∫ x in B, ∫ y in C, ‖kernelVersion b x y‖^2 ∂frequencyMeasure ∂frequencyMeasure)) := by
  let μ := frequencyMeasure.restrict B
  let ν := frequencyMeasure.restrict C
  let D := fun z : ℝ × ℝ => (diagonalMass b z.1).toReal*(diagonalMass b z.2).toReal
  let K := fun z : ℝ × ℝ => ‖kernelVersion b z.1 z.2‖^2
  have hD : Integrable D (μ.prod ν) :=
    ((diagonal_integrable b).integrableOn (s := B)).mul_prod ((diagonal_integrable b).integrableOn (s := C))
  have hx : ∀ᵐ z ∂μ.prod ν, diagonalMass b z.1 ≠ ⊤ :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (ae_restrict_of_ae (good_ae b))
  have hy : ∀ᵐ z ∂μ.prod ν, diagonalMass b z.2 ≠ ⊤ :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (ae_restrict_of_ae (good_ae b))
  have hm (n : ℕ) : AEStronglyMeasurable (prefixKernelEnergy b n) (μ.prod ν) := by
    apply Continuous.aestronglyMeasurable
    apply Continuous.pow
    apply Continuous.norm
    change Continuous (fun z : ℝ × ℝ => ∑ i : Fin n, MellinOccupations.feature b.weight i.val z.1 *
      star (MellinOccupations.feature b.weight i.val z.2))
    exact continuous_finsetSum _ fun i _ => ((MellinOccupations.feature_continuous b.weight i.val).comp
      continuous_fst).mul (((MellinOccupations.feature_continuous b.weight i.val).comp continuous_snd).star)
  have hb (n : ℕ) : ∀ᵐ z ∂μ.prod ν, ‖prefixKernelEnergy b n z‖ ≤ D z := by
    filter_upwards [hx,hy] with z h₁ h₂
    have hpos : 0 ≤ prefixKernelEnergy b n z := sq_nonneg _
    rw [Real.norm_of_nonneg hpos]
    exact prefix_kernel_energy_bound b n h₁ h₂
  have ht : ∀ᵐ z ∂μ.prod ν, Tendsto (fun n => prefixKernelEnergy b n z) atTop (𝓝 (K z)) := by
    filter_upwards [hx,hy] with z h₁ h₂
    exact ((entry_limit b h₁ h₂).norm.pow 2)
  have hi (n : ℕ) := hD.mono' (hm n) (hb n)
  have hK : Integrable K (μ.prod ν) := by
    apply hD.mono' ((measurable_kernelVersion b).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [ht,hx,hy] with z h h₁ h₂
    have hpos : 0 ≤ K z := sq_nonneg _
    rw [Real.norm_of_nonneg hpos]
    exact le_of_tendsto h (Eventually.of_forall fun n => prefix_kernel_energy_bound b n h₁ h₂)
  have H := tendsto_integral_of_dominated_convergence D hm hD hb ht
  rw [integral_prod K hK] at H
  have eqn (n : ℕ) := integral_prod (prefixKernelEnergy b n) (hi n)
  simp_rw [eqn] at H
  exact H

private theorem intrinsic_summable (b : Schedule) (B : Set ℝ) :
    Summable (fun j => b.weight j*(1-b.weight j)*MellinSpectralMass.localMellinModeMass B j) := by
  have hmass (j : ℕ) : MellinSpectralMass.localMellinModeMass B j ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact integral_nonneg fun _ => sq_nonneg _
    · have h := (memLp_two_iff_integrable_sq_norm (modeFeature_memLp j).aestronglyMeasurable).mp
          (modeFeature_memLp j)
      exact (setIntegral_le_integral h (ae_of_all _ fun _ => sq_nonneg _)).trans_eq (mode_norm_integral j)
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (mul_nonneg (b.bounds j).1
    (sub_nonneg.mpr (b.bounds j).2)) (hmass j).1) _ b.summable
  intro j
  calc
    _ ≤ b.weight j*(1-b.weight j)*1 := mul_le_mul_of_nonneg_left (hmass j).2
      (mul_nonneg (b.bounds j).1 (sub_nonneg.mpr (b.bounds j).2))
    _ ≤ _ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sub_le_self 1 (b.bounds j).1) (b.bounds j).1

/-- The actual continuum variance equals intrinsic fractional-occupation
noise plus the squared kernel energy between the window and its complement. -/
theorem continuum_count_variance_decomposition (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) :
    variance (fun c => (count B c : ℝ)) (continuum b) =
      (∑' j, b.weight j*(1-b.weight j)*MellinSpectralMass.localMellinModeMass B j) +
      ∫ x in B, ∫ y in Bᶜ, ‖kernelVersion b x y‖^2 ∂frequencyMeasure ∂frequencyMeasure := by
  have h := (intrinsic_summable b B).hasSum.tendsto_sum_nat
  have hf := finite_variance_tendsto b hB
  apply tendsto_nhds_unique hf
  apply (h.add (cross_window_leakage_limit b B Bᶜ)).congr
  intro n
  rw [visible_count_variance_decomposition (prefixOccupationWeights b n) (fun i => b.bounds i.val) B hB]
  rw [Finset.sum_range]
  rfl

end RiemannResearch.RH.Pareto.OccupationLaw
