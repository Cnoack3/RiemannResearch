import RiemannResearch.RH.MellinDPPIntensity
import RiemannResearch.RH.MellinFrequencyCriticalZeroSampling
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import RiemannResearch.RH.ParetoMellinDilation
import RiemannResearch.RH.CanonicalMobiusFullEnergy
import RiemannResearch.RH.MobiusResidualFirstCoordinate
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The unscaled legal Mellin intensity as the conductor rank grows

Normalized integer dilations of the conductor-two row preserve the absolute
critical-line Mellin value and escape every finite head in the physical Hilbert
space. This rules out a bounded point evaluation on the legal prefix spaces
at every frequency where the zeta envelope is nonzero. The reference measure
is dt/(2π). The microscopic auxiliary comparison below concerns the canonical
continuous kernel representatives at a fixed critical-zero anchor.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto

/-- Normalization cancels the radial Mellin factor on the critical line. -/
theorem paretoMellin_normalizedDilation_norm (f : ThresholdHilbert) (m : ℕ) (hm : 0 < m)
    (s : ℂ) (hs : s.re = 1 / 2) :
    ‖paretoMellin (hilbertNormalizedDilation m hm f) s‖ =
      ‖paretoMellin f s‖ := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  change ‖paretoMellin ((1 / Real.sqrt (m : ℝ)) • hilbertDilation m hm f) s‖ = _
  rw [paretoMellin_smul, paretoMellin_dilation, norm_smul, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hu : ‖(m : ℂ) ^ (1 - s)‖ = Real.sqrt (m : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hmr]
    rw [Complex.sub_re, Complex.one_re, hs, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  rw [hu]
  field_simp [(Real.sqrt_pos.mpr hmr).ne']

end RiemannResearch.RH.Pareto

namespace RiemannResearch.RH.Pareto.MellinFrequency
open CoefficientStabilization
open RiemannResearch.Analysis.FiniteHilbertGram

theorem diagonal_succ_add_mode (n : ℕ) (t : ℝ) :
    (kernel (n+1) t t).re = (kernel n t t).re + ‖modeFeature n t‖^2 := by
  rw [diagonal_eq_sum_norm_sq, diagonal_eq_sum_norm_sq, Fin.sum_univ_castSucc]
  rfl

theorem diagonal_rank_mono (t : ℝ) : Monotone fun n => (kernel n t t).re := by
  apply monotone_nat_of_le_succ
  intro n
  rw [diagonal_succ_add_mode]
  linarith only [sq_nonneg ‖modeFeature n t‖]

private def probe (n : ℕ) : ThresholdHilbert :=
  hilbertNormalizedDilation (n+2) (by omega) (residueAtom 0)

private theorem probe_norm (n : ℕ) : ‖probe n‖ = ‖residueAtom 0‖ :=
  (hilbertNormalizedDilation (n+2) (by omega)).norm_map _

private theorem probe_finite (n : ℕ) : probe n ∈ finiteSpace (2*(n+2)) := by
  change (1/Real.sqrt ((n+2:ℕ):ℝ)) • hilbertDilation (n+2) (by omega) (residueAtom 0) ∈ _
  rw [hilbertDilation_residueAtom]
  apply Submodule.smul_mem
  apply Submodule.sub_mem
  · apply Submodule.smul_mem
    apply normalizedResidueHilbert_mem_finiteSpace
    omega
  · apply Submodule.smul_mem
    apply normalizedResidueHilbert_mem_finiteSpace
    omega

private theorem probe_coordinate_zero {n j : ℕ} (hj : j ≤ n) : probe n j = 0 := by
  have he : hilbertSequence (probe n) (j+1) = 0 := by
    change hilbertSequence ((1/Real.sqrt ((n+2:ℕ):ℝ)) •
      hilbertDilation (n+2) (by omega) (residueAtom 0)) (j+1) = _
    rw [hilbertSequence_smul, hilbertDilation_sequence]
    simp [dilation, Nat.div_eq_of_lt (show j+1 < n+2 by omega)]
  have h := hilbertSequence_weighted_square (probe n) j
  rw [he] at h
  nlinarith only [h, sq_nonneg (probe n j)]

private theorem probe_weak (w : ThresholdHilbert) :
    Tendsto (fun n => inner ℝ w (probe n)) atTop (𝓝 0) := by
  let P (J : ℕ) : ThresholdHilbert := ∑ j ∈ Finset.range J, lp.single 2 j (w j)
  have hp : Tendsto P atTop (𝓝 w) := (lp.hasSum_single (by norm_num) w).tendsto_sum_nat
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨J,hJ⟩ := (Metric.tendsto_atTop.mp hp) (ε/(‖residueAtom 0‖+1)) (by positivity)
  refine ⟨J,fun n hn => ?_⟩
  have ho : inner ℝ (P J) (probe n) = 0 := by
    unfold P
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro j hj
    rw [lp.inner_single_left,probe_coordinate_zero ((Finset.mem_range.mp hj).le.trans hn)]
    simp
  have hd : ‖w-P J‖ * (‖residueAtom 0‖+1) < ε := by
    apply (lt_div_iff₀ (by positivity)).mp
    simpa only [dist_eq_norm, norm_sub_rev] using hJ J le_rfl
  have hb := norm_inner_le_norm (𝕜 := ℝ) (w-P J) (probe n)
  rw [inner_sub_left,ho,sub_zero,probe_norm] at hb
  rw [dist_eq_norm,sub_zero]
  exact hb.trans_lt (by nlinarith only [hd, norm_nonneg (w-P J)])

private theorem mode_representation (a : ℕ → ℝ) (ha : Summable fun j => (a j) ^ 2) :
    ∃ w : ThresholdHilbert, ∀ j, inner ℝ w (residueMode j) = a j := by
  have hq : Summable (fun j => ‖a j‖^2) := by simpa only [Real.norm_eq_abs,sq_abs] using ha
  have hsum : Summable (fun j => a j • residueMode j) :=
    (residueMode_orthonormal.orthogonalFamily.summable_iff_norm_sq_summable a).mpr hq
  refine ⟨∑' j, a j • residueMode j, fun i => ?_⟩
  rw [real_inner_comm]
  change innerSL ℝ (residueMode i) (∑' j, a j • residueMode j) = _
  rw [ContinuousLinearMap.map_tsum _ hsum, tsum_eq_single i]
  · simp [innerSL_apply_apply, residueMode_orthonormal.1 i]
  · intro j hj
    simp [innerSL_apply_apply, residueMode_orthonormal.2 hj.symm]

/-- Agreement on the first n modes represents the chosen real component on the whole prefix. -/
theorem finite_eval_part (L : ℂ →L[ℝ] ℝ) (t : ℝ) (w : ThresholdHilbert)
    (n : ℕ) (hw : ∀ j : Fin n, inner ℝ w (residueMode j.val) = L (modeFeature j.val t))
    (f : ThresholdHilbert) (hf : f ∈ finiteSpace n) :
    L (paretoMellin f (criticalPoint t)) = inner ℝ w f := by
  let v (i : Fin n) := residueMode i.val
  let c (i : Fin n) := inner ℝ (v i) f
  have he := projection_eq_orthonormal_sum
    (residueMode_orthonormal.comp (fun i : Fin n => i.val) Fin.val_injective) f
  change (synthesisSpan (fun i : Fin n => residueMode i.val)).starProjection f =
    ∑ i : Fin n, c i • v i at he
  have hf' : f ∈ synthesisSpan (fun i : Fin n => residueMode i.val) := by
    rw [residueMode_finiteSpace]
    exact hf
  rw [Submodule.starProjection_eq_self_iff.mpr hf'] at he
  have h : f = ∑ i : Fin n, c i • v i := he
  rw [h, paretoMellin_fintype_sum_of_bounded]
  · simp only [map_sum, paretoMellin_smul, map_smul, inner_sum,
      real_inner_smul_right, smul_eq_mul, v, hw, modeFeature]
  · intro i
    apply finiteSpace_sequence_bounded n
    apply Submodule.smul_mem
    rw [← residueMode_finiteSpace]
    exact Submodule.subset_span ⟨i,rfl⟩
  · simp

/-- The two real components of a bounded point evaluation would have Riesz
vectors. Normalized dilations tend weakly to zero, so the first arithmetic
feature would then have zero Mellin transform at this frequency. -/
theorem legal_diagonal_atTop_of_nonzero {t : ℝ} (ht : riemannZeta (criticalPoint t) ≠ 0) :
    Tendsto (fun n => (kernel n t t).re) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  by_contra h
  have hB (n : ℕ) : (kernel n t t).re ≤ B := by
    apply le_of_lt
    apply lt_of_not_ge
    intro hn
    exact h (eventually_atTop.mpr ⟨n,fun m hm => hn.trans (diagonal_rank_mono t hm)⟩)
  have hz : Summable (fun j => ‖modeFeature j t‖^2) := by
    apply summable_of_sum_range_le (fun j => sq_nonneg _) (c := B)
    intro n
    have hb := hB n
    rw [diagonal_eq_sum_norm_sq, Fin.sum_univ_eq_sum_range (fun j => ‖modeFeature j t‖^2) n] at hb
    exact hb
  have hs (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖) :
      Summable (fun j => (L (modeFeature j t))^2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hz
    intro j
    simpa only [← pow_two, sq_abs] using
      mul_self_le_mul_self (abs_nonneg _) (hL (modeFeature j t))
  obtain ⟨u,hu⟩ := mode_representation _ (hs Complex.reCLM Complex.abs_re_le_norm)
  obtain ⟨v,hv⟩ := mode_representation _ (hs Complex.imCLM Complex.abs_im_le_norm)
  have hre (n : ℕ) : (paretoMellin (probe n) (criticalPoint t)).re = inner ℝ u (probe n) :=
    finite_eval_part _ t u _ (fun i => hu i.val) _ (probe_finite n)
  have him (n : ℕ) : (paretoMellin (probe n) (criticalPoint t)).im = inner ℝ v (probe n) :=
    finite_eval_part _ t v _ (fun i => hv i.val) _ (probe_finite n)
  have hl : Tendsto (fun n => paretoMellin (probe n) (criticalPoint t)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n => (paretoMellin (probe n) (criticalPoint t)).re)
        atTop (𝓝 0) := by simpa only [hre] using probe_weak u
    have hi : Tendsto (fun n => (paretoMellin (probe n) (criticalPoint t)).im)
        atTop (𝓝 0) := by simpa only [him] using probe_weak v
    have hc := ((Complex.continuous_ofReal.tendsto 0).comp hr).add
      (((Complex.continuous_ofReal.tendsto 0).comp hi).mul_const Complex.I)
    simpa only [Function.comp_def, Complex.re_add_im, Complex.ofReal_zero, zero_mul, add_zero,
      Pi.add_apply] using hc
  have hl' : Tendsto (fun _ : ℕ => ‖paretoMellin (residueAtom 0) (criticalPoint t)‖)
      atTop (𝓝 0) := by
    simpa only [probe, paretoMellin_normalizedDilation_norm _ _ _ _ (criticalPoint_re t),
      norm_zero] using hl.norm
  have hh := norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl')
  rw [residueAtom_transform] at hh
  exact (mul_ne_zero (div_ne_zero ht (criticalPoint_ne_zero t))
    (residueSymbol_zero_ne_zero t)) hh

/-- The complementary case is identically zero at every rank. -/
theorem legal_diagonal_dichotomy (t : ℝ) :
    (riemannZeta (criticalPoint t) = 0 ∧ ∀ n, (kernel n t t).re = 0) ∨
    (riemannZeta (criticalPoint t) ≠ 0 ∧ Tendsto (fun n => (kernel n t t).re) atTop atTop) := by
  by_cases h : riemannZeta (criticalPoint t) = 0
  · exact Or.inl ⟨h, fun n => by rw [kernel_row_zero_of_zeta_zero n h t]; rfl⟩
  · exact Or.inr ⟨h,legal_diagonal_atTop_of_nonzero h⟩

/-- For any legal rank, normalization and gauge, the pinned legal entry is
zero. The canonical auxiliary (unconditioned bulk) entry tends to one. -/
theorem auxiliary_sub_legal_pinned {γ : ℝ} (hz : riemannZeta (criticalPoint γ) = 0)
    (r : ℕ → ℕ) (a : ℕ → ℂ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => ResidueMellin.unfoldedResidueKernel (N j) γ 0 0 -
      a j*kernel (r j) γ γ) atTop (𝓝 1) := by
  simpa [kernel_row_zero_of_zeta_zero _ hz, SpectralObstruction.logPhaseKernel] using
    ResidueMellin.unfoldedResidueKernel_tendsto N hN γ 0 0

end RiemannResearch.RH.Pareto.MellinFrequency

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.legal_diagonal_dichotomy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Pareto.MellinFrequency.legal_diagonal_dichotomy

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.auxiliary_sub_legal_pinned'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Pareto.MellinFrequency.auxiliary_sub_legal_pinned
