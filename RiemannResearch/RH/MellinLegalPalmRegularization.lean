/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.MellinDPPIntensity
import RiemannResearch.RH.ResidueModeGramInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reduced-Palm regularization for the legal conductor prefix

The [DPP Atlas](https://chatgpt.com/space/page_fd7d258027408191ad7289cbddd922bd)
gives the finite-rank regularization argument. The inverse-Gram core has a
strictly positive diagonal at every anchor. Canceling the zeta envelope before
taking the anchor limit retains the exact rank-one correction, also at a zero.
-/

noncomputable section
open Filter Set MeasureTheory RiemannResearch.Analysis.ComplexKernel
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.MellinFrequency
open CoefficientStabilization IntegerDPP

/-- The orthonormal-mode symbol with the common zeta envelope removed. -/
def modeSymbol (n : ℕ) (j : Fin n) (t : ℝ) : ℂ :=
  ∑ i : Fin n, (modeMatrix n j i : ℂ) * residueSymbol i.val t

theorem core_eq_modeSymbol_sum (n : ℕ) (t u : ℝ) :
    core n t u = ∑ j : Fin n, modeSymbol n j t * star (modeSymbol n j u) := by
  simp only [core, fullGram_inverse_eq_modeMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, modeSymbol, star_sum, star_mul, Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem modeSymbol_first {n : ℕ} (hn : 0 < n) (t : ℝ) :
    modeSymbol n ⟨0, hn⟩ t = ((2 / Real.sqrt (Real.log 2) : ℝ) : ℂ) * residueSymbol 0 t := by
  let j : Fin n := ⟨0, hn⟩
  unfold modeSymbol modeMatrix
  change (∑ i : Fin n, (modeCoefficient (i.val + 2) 0 : ℂ) * residueSymbol i.val t) = _
  rw [Finset.sum_eq_single j]
  · exact congrArg (fun a : ℝ => (a : ℂ) * residueSymbol 0 t) modeCoefficient_two_zero
  · intro i _ hij
    have hi : i.val ≠ 0 := fun he => hij (Fin.ext he)
    have hiz : modeCoefficient (i.val + 2) 0 = 0 := by
      rw [modeCoefficient, residueMode_zero, map_smul, coefficientCLM_biorthogonal]
      simp [hi]
    simp [hiz]
  · simp

/-- Even at a critical zero, the removed envelope leaves a positive core diagonal. -/
theorem core_diagonal_pos {n : ℕ} (hn : 0 < n) (t : ℝ) : 0 < (core n t t).re := by
  rw [core_eq_modeSymbol_sum]
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  have hscalar : ((2 / Real.sqrt (Real.log 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num)
      (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))).ne')
  have hm : modeSymbol n ⟨0, hn⟩ t ≠ 0 := by
    rw [modeSymbol_first hn]
    exact mul_ne_zero hscalar (residueSymbol_zero_ne_zero t)
  exact (sq_pos_of_pos (norm_pos_iff.mpr hm)).trans_le
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖modeSymbol n i t‖)
      (Finset.mem_univ (⟨0, hn⟩ : Fin n)))

private theorem core_diagonal_ne_zero {n : ℕ} (hn : 0 < n) (t : ℝ) : core n t t ≠ 0 := by
  intro h
  have hp := core_diagonal_pos hn t
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

private theorem continuous_core_pair (n : ℕ) : Continuous (fun p : ℝ × ℝ => core n p.1 p.2) := by
  have hcrit : Continuous criticalPoint :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hsymbol (i : ℕ) : Continuous (residueSymbol i) := by
    have hi : ((i + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact continuous_const.sub (hcrit.neg.const_cpow (.inl hi))
  unfold core
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    (((hsymbol i.val).comp continuous_fst).mul continuous_const).mul
      (continuous_star.comp ((hsymbol j.val).comp continuous_snd))))

/-- Removing one direction after canceling the anchor envelope. -/
def regularizedPalmKernel (n : ℕ) (c t u : ℝ) : ℂ :=
  kernel n t u - zetaEnvelope t *
    (core n t c * core n c u / core n c c) * star (zetaEnvelope u)

/-- Away from the zero set, the extension agrees with the usual Schur quotient. -/
theorem regularizedPalmKernel_eq_schur {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hc : zetaEnvelope c ≠ 0) (t u : ℝ) :
    regularizedPalmKernel n c t u =
      kernel n t u - kernel n t c * kernel n c u / kernel n c c := by
  have hstar : star (zetaEnvelope c) ≠ 0 := fun h => hc (star_eq_zero.mp h)
  unfold regularizedPalmKernel
  rw [kernel_factorization n t c, kernel_factorization n c u, kernel_factorization n c c]
  simp only [envelopeKernel]
  congr 1
  field_simp [hc, hstar, core_diagonal_ne_zero hn c]

/-- The regularized kernel is continuous in the anchor, including exact zeros. -/
theorem continuous_regularizedPalmKernel {n : ℕ} (hn : 0 < n) (t u : ℝ) :
    Continuous (fun c => regularizedPalmKernel n c t u) := by
  have h := continuous_core_pair n
  unfold regularizedPalmKernel
  exact continuous_const.sub ((continuous_const.mul
    (((h.comp (continuous_const.prodMk continuous_id)).mul
        (h.comp (continuous_id.prodMk continuous_const))).div
      (h.comp (continuous_id.prodMk continuous_id)) (core_diagonal_ne_zero hn))).mul
        continuous_const)

/-- The nonsingular Palm kernels converge to the regularized kernel at any anchor. -/
theorem tendsto_palm_schur_regularized {n : ℕ} (hn : 0 < n) (c t u : ℝ) :
    Tendsto (fun a => kernel n t u - kernel n t a * kernel n a u / kernel n a a)
      (𝓝[{a | zetaEnvelope a ≠ 0}] c) (𝓝 (regularizedPalmKernel n c t u)) := by
  have h : Tendsto (fun a => regularizedPalmKernel n a t u)
      (𝓝[{a | zetaEnvelope a ≠ 0}] c) (𝓝 (regularizedPalmKernel n c t u)) :=
    ((continuous_regularizedPalmKernel hn t u).tendsto c).mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact regularizedPalmKernel_eq_schur hn ha t u

/-- The regularization preserves the exact zero row at every critical-line zero. -/
theorem regularizedPalmKernel_row_zero (n : ℕ) (c : ℝ) {t : ℝ}
    (ht : riemannZeta (criticalPoint t) = 0) (u : ℝ) : regularizedPalmKernel n c t u = 0 := by
  simp [regularizedPalmKernel, kernel_row_zero_of_zeta_zero n ht u, zetaEnvelope, ht]

/-- The nonzero direction used by the regularized Palm correction, before normalization. -/
def palmRemovalVector (n : ℕ) (c t : ℝ) : ℂ := zetaEnvelope t * core n t c

/-- The same rank-one formula applies at ordinary anchors and at exact zeros. -/
theorem regularizedPalmKernel_eq_rankOne (n : ℕ) (c t u : ℝ) :
    regularizedPalmKernel n c t u = kernel n t u -
      palmRemovalVector n c t * star (palmRemovalVector n c u) / core n c c := by
  simp only [regularizedPalmKernel, palmRemovalVector, star_mul, core_hermitian, div_eq_mul_inv]
  ring

private theorem modeFeature_eq_envelope_symbol (n : ℕ) (i : Fin n) (t : ℝ) :
    modeFeature i.val t = zetaEnvelope t * modeSymbol n i t := by
  rw [modeFeature_expansion n i t, modeSymbol, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [residueAtom_transform]
  ring

private theorem palmRemovalVector_eq_modes (n : ℕ) (c t : ℝ) :
    palmRemovalVector n c t = ∑ i : Fin n, star (modeSymbol n i c) * modeFeature i.val t := by
  rw [palmRemovalVector, core_eq_modeSymbol_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [modeFeature_eq_envelope_symbol n i t]
  ring

private theorem palmRemovalVector_product (n : ℕ) (c t : ℝ) :
    palmRemovalVector n c t * star (palmRemovalVector n c t) =
      ∑ i : Fin n, ∑ j : Fin n, (star (modeSymbol n i c) * modeSymbol n j c) *
        (star (modeFeature j.val t) * modeFeature i.val t) := by
  simp only [palmRemovalVector_eq_modes, star_sum, star_mul, star_star, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The integrated removal mass is one on every positive-rank prefix, even at a zero. -/
theorem regularizedPalmKernel_trace {n : ℕ} (hn : 0 < n) (c : ℝ) :
    (∫ t, regularizedPalmKernel n c t t ∂frequencyMeasure) = (n : ℂ) - 1 := by
  let P (i j : Fin n) (t : ℝ) := (star (modeSymbol n i c) * modeSymbol n j c) *
    (star (modeFeature j.val t) * modeFeature i.val t)
  have hP (i j : Fin n) : Integrable (P i j) frequencyMeasure :=
    (modeFeature_cross_product_integrable j.val i.val).const_mul _
  have hPi (i : Fin n) : Integrable (fun t => ∑ j, P i j t) frequencyMeasure :=
    integrable_finsetSum _ (fun j _ => hP i j)
  have hraw : Integrable (fun t => palmRemovalVector n c t * star (palmRemovalVector n c t))
      frequencyMeasure := by
    simp_rw [palmRemovalVector_product]
    exact integrable_finsetSum _ (fun i _ => hPi i)
  have hint : (∫ t, palmRemovalVector n c t * star (palmRemovalVector n c t) ∂frequencyMeasure) =
      core n c c := by
    simp_rw [palmRemovalVector_product]
    change (∫ t, ∑ i, ∑ j, P i j t ∂frequencyMeasure) = _
    rw [integral_finsetSum _ (fun i _ => hPi i), core_eq_modeSymbol_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hP i j)]
    simp only [P, integral_const_mul, frequencyMeasure_gram, Fin.val_inj,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj
      simp [hj]
    · simp
  have hk : Integrable (fun t => kernel n t t) frequencyMeasure := by
    rw [← angularFeatures_kernel]
    exact ProbabilityTheory.ContinuousProjectionDPP.kernel_diagonal_integrable
      (angularFeatures n) (fun i => modeFeature_memLp i.val)
  simp_rw [regularizedPalmKernel_eq_rankOne, div_eq_mul_inv]
  rw [integral_sub hk (hraw.mul_const _), kernel_trace, integral_mul_const, hint,
    mul_inv_cancel₀ (core_diagonal_ne_zero hn c)]

end RiemannResearch.RH.Pareto.MellinFrequency
