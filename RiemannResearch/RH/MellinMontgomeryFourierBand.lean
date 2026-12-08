import RiemannResearch.RH.MellinMontgomeryRankHeight
import RiemannResearch.RH.MellinModeOrthonormality
import RiemannResearch.Analysis.HilbertNuclearNorm
import RiemannResearch.Analysis.UnitBandProjection
import RiemannResearch.Analysis.FourierL1L2Plancherel
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Fourier support of the actual Montgomery-unfolded Mellin projection

The arithmetic modes use negative-exponential Fourier synthesis of logarithmic
profiles supported at nonnegative times. Height translation modulates this
profile and positive unfolding dilates its support. The target is the centered
unit-band operator from UnitBandProjection, in its specified phase.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal FourierTransform ComplexInnerProductSpace
namespace RiemannResearch.RH.Pareto.MellinFrequency.MontgomeryBand
open RiemannResearch.Analysis RiemannResearch.Analysis.MellinLogStep
open CoefficientStabilization

private def carrier (T L : ℝ) (f : ThresholdHilbert) (v : ℝ) : ℂ :=
  Complex.exp (((-(T * L * v) : ℝ) : ℂ) * Complex.I) * paretoMellinLogComplexProfile f (L * v)

private theorem carrier_measurable (T L : ℝ) (f : ThresholdHilbert) :
    Measurable (carrier T L f) := by
  apply Measurable.mul
  · fun_prop
  · exact (paretoMellinLogComplexProfile_measurable f).comp (measurable_const.mul measurable_id)

private theorem carrier_norm (T L : ℝ) (f : ThresholdHilbert) (v : ℝ) :
    ‖carrier T L f v‖ = ‖paretoMellinLogComplexProfile f (L * v)‖ := by
  simp [carrier, Complex.norm_exp]

private theorem carrier_memLp (T : ℝ) {L : ℝ} (hL : 0 < L) (f : ThresholdHilbert) :
    MemLp (carrier T L f) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (carrier_measurable T L f).aestronglyMeasurable).mpr
  simp_rw [carrier_norm]
  exact ((memLp_two_iff_integrable_sq_norm
    (paretoMellinLogComplexProfile_measurable f).aestronglyMeasurable).mp
      (paretoMellinLogComplexProfile_memLp f)).comp_mul_left' hL.ne'

private theorem carrier_integrable (T : ℝ) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Integrable (carrier T L (residueMode j)) := by
  obtain ⟨C, hC⟩ := residueMode_sequence_bounded j
  apply Integrable.mono'
    ((paretoMellinLogComplexProfile_integrable_of_bounded _ hC).norm.comp_mul_left' hL.ne')
    (carrier_measurable ..).aestronglyMeasurable
  exact Eventually.of_forall fun v => (carrier_norm ..).le

private theorem carrier_fourier (T : ℝ) {L : ℝ} (hL : 0 < L) (j : ℕ) (x : ℝ) :
    𝓕 (carrier T L (residueMode j)) x =
      (L⁻¹ : ℝ) • modeFeature j (T + 2 * Real.pi * x / L) := by
  let ξ := T / (2 * Real.pi) + x / L
  have point : 2 * Real.pi * ξ = T + 2 * Real.pi * x / L := by
    dsimp [ξ]
    field_simp [hL.ne', Real.pi_ne_zero]
  have h := paretoMellinLogComplexProfile_fourier (residueMode j) ξ
  rw [point] at h
  change _ = L⁻¹ • paretoMellin (residueMode j) (criticalPoint _)
  rw [← h, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let A := fun v : ℝ => Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) •
    paretoMellinLogComplexProfile (residueMode j) v
  calc
    _ = ∫ v : ℝ, A (L * v) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro v
      simp only [A, carrier, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2
      dsimp [ξ]
      push_cast
      field_simp [hL.ne', Real.pi_ne_zero]
      ring
    _ = _ := by
      simpa only [A, abs_of_pos (inv_pos.mpr hL)] using Measure.integral_comp_mul_left A L

/-- Orthonormal Mellin mode in the common unfolded angular-frequency chart.
The Fourier representative includes the square root required for Lebesgue measure. -/
def unfoldedMode (T : ℝ) (hT : 1 < T) (j : ℕ) : UnitBand.Space :=
  (Real.sqrt (Real.log T) : ℂ) • 𝓕 ((carrier_memLp T (Real.log_pos hT) (residueMode j)).toLp _)

theorem unfoldedMode_ae (T : ℝ) (hT : 1 < T) (j : ℕ) :
    ⇑(unfoldedMode T hT j) =ᵐ[volume] fun x =>
      ((Real.sqrt (Real.log T))⁻¹ : ℂ) * modeFeature j (montgomeryPrefixPoint T x) := by
  have hL := Real.log_pos hT
  have hs := Real.sq_sqrt hL.le
  have hroot : (Real.sqrt (Real.log T) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  have hL' : ((Real.log T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hmul : (Real.sqrt (Real.log T) : ℂ) * ((Real.log T : ℂ))⁻¹ =
      (Real.sqrt (Real.log T) : ℂ)⁻¹ := by
    have hh : (Real.sqrt (Real.log T) : ℂ) ^ 2 = (Real.log T : ℂ) := by exact_mod_cast hs
    field_simp [hroot, hL']
    linear_combination hh
  unfold unfoldedMode
  filter_upwards [Lp.coeFn_smul (Real.sqrt (Real.log T) : ℂ)
      (𝓕 ((carrier_memLp T hL (residueMode j)).toLp _) : UnitBand.Space),
    fourier_toLp_ae_eq_of_integrable (carrier_integrable T hL j)
      (carrier_memLp T hL (residueMode j))] with x hsm hf
  rw [hsm, Pi.smul_apply, hf, carrier_fourier T hL j x]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, montgomeryPrefixPoint,
    ← mul_assoc, hmul]

/-- The inverse Fourier transform vanishes almost everywhere on negative log time. -/
theorem unfoldedMode_one_sided (T : ℝ) (hT : 1 < T) (j : ℕ) :
    ∀ᵐ v : ℝ, v < 0 → (𝓕⁻ (unfoldedMode T hT j) : UnitBand.Space) v = 0 := by
  have hL := Real.log_pos hT
  have hFi : (𝓕⁻ (unfoldedMode T hT j) : UnitBand.Space) =
      (Real.sqrt (Real.log T) : ℂ) • (carrier_memLp T hL (residueMode j)).toLp _ := by
    unfold unfoldedMode
    rw [FourierTransform.fourierInv_smul, FourierTransform.fourierInv_fourier_eq]
  rw [hFi]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (Real.log T) : ℂ)
      ((carrier_memLp T hL (residueMode j)).toLp _),
    (carrier_memLp T hL (residueMode j)).coeFn_toLp] with v hsm hv
  intro hneg
  have hn : ¬ 0 ≤ Real.log T * v := not_le.mpr (mul_neg_of_pos_of_neg hL hneg)
  rw [hsm, Pi.smul_apply, hv]
  simp [carrier, paretoMellinLogComplexProfile, mellinLogProfile, logarithmicStep, hn]

private theorem carrier_inner (T : ℝ) {L : ℝ} (hL : 0 < L) (f g : ThresholdHilbert) :
    inner ℂ ((carrier_memLp T hL f).toLp _) ((carrier_memLp T hL g).toLp _) =
    L⁻¹ • inner ℂ (paretoMellinLogLp f) (paretoMellinLogLp g) := by
  let B := fun v => inner ℂ (paretoMellinLogComplexProfile f v) (paretoMellinLogComplexProfile g v)
  have hphase (v : ℝ) : inner ℂ (carrier T L f v) (carrier T L g v) = B (L * v) := by
    let z := Complex.exp (((-(T * L * v) : ℝ) : ℂ) * Complex.I)
    change inner ℂ (z • paretoMellinLogComplexProfile f (L * v))
      (z • paretoMellinLogComplexProfile g (L * v)) = B (L * v)
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul']
    simp [z, Complex.norm_exp, B]
  calc
    _ = ∫ v : ℝ, B (L * v) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(carrier_memLp T hL f).coeFn_toLp, (carrier_memLp T hL g).coeFn_toLp]
        with v hf hg
      rw [hf, hg, hphase]
    _ = L⁻¹ • ∫ v : ℝ, B v := by
      simpa only [abs_of_pos (inv_pos.mpr hL)] using Measure.integral_comp_mul_left B L
    _ = _ := by
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [paretoMellinLogLp_ae f, paretoMellinLogLp_ae g] with v hf hg
      simp [B, hf, hg]

theorem unfoldedMode_orthonormal (T : ℝ) (hT : 1 < T) : Orthonormal ℂ (unfoldedMode T hT) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hL := Real.log_pos hT
  have hs : (Real.sqrt (Real.log T) : ℂ) ^ 2 = (Real.log T : ℂ) := by
    exact_mod_cast Real.sq_sqrt hL.le
  simp only [unfoldedMode, inner_smul_left, inner_smul_right, Lp.inner_fourier_eq,
    carrier_inner T hL, paretoMellinLogLp_inner,
    (orthonormal_iff_ite.mp residueMode_orthonormal) i j,
    Complex.real_smul, Complex.conj_ofReal, Complex.ofReal_inv]
  split_ifs <;> simp
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  linear_combination hs

/-- The continuous representatives of the unfolded modes reproduce the
Montgomery inverse-Gram kernel, including its reference-measure factor. -/
theorem unfoldedFeature_kernel (n : ℕ) (T : ℝ) (hT : 1 < T) (x y : ℝ) :
    (∑ i : Fin n,
      ((((Real.sqrt (Real.log T))⁻¹ : ℝ) : ℂ) * modeFeature i.val (montgomeryPrefixPoint T x)) *
      star ((((Real.sqrt (Real.log T))⁻¹ : ℝ) : ℂ) *
        modeFeature i.val (montgomeryPrefixPoint T y))) =
        montgomeryPrefixKernel n T x y := by
  have hs : ((((Real.sqrt (Real.log T))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Real.log T))⁻¹ : ℝ) : ℂ)) =
      (((Real.log T)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt (Real.log_pos hT).le]
  simp only [montgomeryPrefixKernel, kernel_eq_mode_sum, Finset.mul_sum,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hs]
  ring

/-- Finite arithmetic mode span in the common unfolded space. -/
def modeSpace (n : ℕ) (T : ℝ) (hT : 1 < T) : Submodule ℂ UnitBand.Space :=
  Submodule.span ℂ (Set.range fun i : Fin n => unfoldedMode T hT i.val)

private instance modeFinite (n : ℕ) (T : ℝ) (hT : 1 < T) :
    FiniteDimensional ℂ (modeSpace n T hT) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

private instance modeComplete (n : ℕ) (T : ℝ) (hT : 1 < T) :
    CompleteSpace (modeSpace n T hT) := FiniteDimensional.complete ℂ _

/-- The orthogonal projection onto the actual unfolded Mellin features. -/
def unfoldedProjection (n : ℕ) (T : ℝ) (hT : 1 < T) : UnitBand.Space →L[ℂ] UnitBand.Space :=
  (modeSpace n T hT).starProjection

/-- The projection acts by the same finite orthonormal expansion whose
continuous representatives give the actual inverse-Gram kernel above. -/
theorem unfoldedProjection_apply (n : ℕ) (T : ℝ) (hT : 1 < T) (f : UnitBand.Space) :
    unfoldedProjection n T hT f =
      ∑ i : Fin n, inner ℂ (unfoldedMode T hT i.val) f • unfoldedMode T hT i.val := by
  let v : Fin n → UnitBand.Space := fun i => unfoldedMode T hT i.val
  let c := fun i => inner ℂ (v i) f
  let q := ∑ i : Fin n, c i • v i
  have hv : Orthonormal ℂ v :=
    (unfoldedMode_orthonormal T hT).comp Fin.val (fun _ _ h => Fin.ext h)
  change (modeSpace n T hT).starProjection f = q
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.sum_mem _ fun i _ =>
      (modeSpace n T hT).smul_mem (c i) (Submodule.subset_span ⟨i, rfl⟩)
  · have hle : modeSpace n T hT ≤ (ℂ ∙ (f - q))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      change inner ℂ (v i) (f - q) = 0
      rw [inner_sub_right, show inner ℂ (v i) q = c i from hv.inner_right_fintype c i, sub_self]
    intro y hy
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hy)

private abbrev negativeBand : Set ℝ := Icc (-1 / 2) (-1 / 4)

private theorem negativeBand_measurable : MeasurableSet negativeBand := measurableSet_Icc

private theorem negativeBand_finite : volume negativeBand ≠ ∞ := by
  simp [negativeBand, Real.volume_Icc]

private def negativeInput : UnitBand.Space :=
  indicatorConstLp 2 negativeBand_measurable negativeBand_finite (1 : ℂ)

/-- A fixed probe in the centered sine band, supported at negative inverse Fourier frequencies. -/
def sineProbe : UnitBand.Space := 𝓕 negativeInput

private theorem probe_pos : 0 < ‖sineProbe‖ := by
  change 0 < ‖(Lp.fourierTransformₗᵢ ℝ ℂ) negativeInput‖
  rw [LinearIsometryEquiv.norm_map]
  unfold negativeInput
  rw [norm_indicatorConstLp (p := 2) (hs := negativeBand_measurable)
    (hμs := negativeBand_finite) (c := (1 : ℂ)) (by norm_num) (by norm_num), norm_one, one_mul]
  apply Real.rpow_pos_of_pos
  change 0 < volume.real (Icc (-1 / 2 : ℝ) (-1 / 4))
  rw [Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

theorem sineProjection_probe : UnitBand.projection 0 sineProbe = sineProbe := by
  apply (UnitBand.projection_fixed_iff 0 _).mpr
  simp only [sineProbe, FourierTransform.fourierInv_fourier_eq]
  filter_upwards [show ⇑negativeInput =ᵐ[volume]
    negativeBand.indicator (fun _ => (1 : ℂ)) from indicatorConstLp_coeFn] with v hv
  intro hnot
  have hn : v ∉ negativeBand := by
    intro hh
    apply hnot
    rcases (show (-1 / 2 : ℝ) ≤ v ∧ v ≤ -1 / 4 from hh) with ⟨hl, hr⟩
    change 0 - 1 / 2 ≤ v ∧ v ≤ 0 + 1 / 2
    constructor <;> linarith
  rw [hv, indicator_of_notMem hn]

private theorem mode_probe_inner (T : ℝ) (hT : 1 < T) (j : ℕ) :
    inner ℂ (unfoldedMode T hT j) sineProbe = 0 := by
  have e : (𝓕 (𝓕⁻ (unfoldedMode T hT j) : UnitBand.Space) : UnitBand.Space) =
      unfoldedMode T hT j := FourierTransform.fourier_fourierInv_eq _
  rw [← e, sineProbe, Lp.inner_fourier_eq, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [unfoldedMode_one_sided T hT j, show ⇑negativeInput =ᵐ[volume]
    negativeBand.indicator (fun _ => (1 : ℂ)) from indicatorConstLp_coeFn] with v hmode hin
  by_cases hv : v ∈ negativeBand
  · have hv' : v < 0 := lt_of_le_of_lt hv.2 (by norm_num)
    simp [hmode hv']
  · simp [hin, indicator_of_notMem hv]

theorem unfoldedProjection_probe (n : ℕ) (T : ℝ) (hT : 1 < T) :
    unfoldedProjection n T hT sineProbe = 0 := by
  apply (modeSpace n T hT).starProjection_apply_eq_zero_iff.mpr
  have hle : modeSpace n T hT ≤ (ℂ ∙ sineProbe)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (mode_probe_inner T hT _)
  intro y hy
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hy)

private theorem sineProjection_contracts (f : UnitBand.Space) :
    ‖UnitBand.projection 0 f‖ ≤ ‖f‖ := by
  rw [UnitBand.projection_apply]
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ) _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have h : ‖UnitBand.multiplier 0 (𝓕⁻ f : UnitBand.Space)‖ ≤ ‖(𝓕⁻ f : UnitBand.Space)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [UnitBand.multiplier_apply_ae 0 (𝓕⁻ f : UnitBand.Space)] with v hv
    by_cases hb : v ∈ UnitBand.band 0 <;> simp [hv, UnitBand.symbol, hb]
  exact h.trans_eq ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map f)

private def box (m : ℕ) : Set ℝ := Icc (-(m : ℝ)) m

private def truncate (m : ℕ) (f : UnitBand.Space) : UnitBand.Space :=
  ((Lp.memLp f).indicator (show MeasurableSet (box m) from measurableSet_Icc)).toLp _

private theorem truncate_ae (m : ℕ) (f : UnitBand.Space) :
    ⇑(truncate m f) =ᵐ[volume] (box m).indicator ⇑f := MemLp.coeFn_toLp _

private theorem truncate_le (m : ℕ) (f : UnitBand.Space) : ‖truncate m f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [truncate_ae m f] with x hx
  by_cases hm : x ∈ box m <;> simp [hx, hm]

/-- Multiplication by the indicator of the bounded unfolded interval [-m,m]. -/
def window (m : ℕ) : UnitBand.Space →L[ℂ] UnitBand.Space :=
  LinearMap.mkContinuous
    { toFun := truncate m
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [truncate_ae m (f + g), Lp.coeFn_add f g,
          Lp.coeFn_add (truncate m f) (truncate m g), truncate_ae m f, truncate_ae m g]
          with x h₁ h₂ h₃ h₄ h₅
        by_cases h : x ∈ box m <;> simp_all [Set.indicator, Pi.add_apply]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [truncate_ae m (a • f), Lp.coeFn_smul a f,
          Lp.coeFn_smul a (truncate m f), truncate_ae m f] with x h₁ h₂ h₃ h₄
        by_cases h : x ∈ box m <;> simp_all [Set.indicator, Pi.smul_apply] } 1
    (by intro f; simpa using truncate_le m f)

private theorem window_error (m : ℕ) (f : UnitBand.Space) :
    ‖window m f - f‖ ^ 2 = ∫ x in (box m)ᶜ, ‖f x‖ ^ 2 := by
  have hs (g : UnitBand.Space) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    have h := L2.inner_def (𝕜 := ℂ) g g
    simp only [inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  rw [hs, ← integral_indicator (show MeasurableSet (box m)ᶜ from measurableSet_Icc.compl)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (window m f) f, truncate_ae m f] with x hsub hcut
  change window m f x = _ at hcut
  change (window m f - f) x = window m f x - f x at hsub
  rw [hsub, hcut]
  by_cases hm : x ∈ box m <;> simp [hm]

private theorem window_error_tendsto (f : UnitBand.Space) :
    Tendsto (fun m : ℕ => ‖window m f - f‖ ^ 2) atTop (𝓝 0) := by
  have hm : Monotone box := by
    intro m n h x hx
    have h' : (m : ℝ) ≤ n := by exact_mod_cast h
    exact ⟨(neg_le_neg h').trans hx.1, hx.2.trans h'⟩
  have he : (⋂ m : ℕ, (box m)ᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_gt |x|
    exact (mem_iInter.mp hx m) (show x ∈ box m from ⟨(abs_lt.mp hm).1.le,(abs_lt.mp hm).2.le⟩)
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  have h := tendsto_setIntegral_of_antitone
    (fun m : ℕ => (show MeasurableSet (box m) from measurableSet_Icc).compl)
    (fun _ _ hmn => Set.compl_subset_compl.mpr (hm hmn)) ⟨0, hf.integrableOn⟩
  simpa only [window_error, he, setIntegral_empty] using h

/-- One fixed bounded window separates every rank and height from the centered
sine operator. The lower bound already holds in operator norm. -/
theorem exists_window_opNorm_gap :
    ∃ m : ℕ, ∀ (n : ℕ) (T : ℝ) (hT : 1 < T),
      (1 / 2 : ℝ) ≤ ‖(window m).comp
        ((unfoldedProjection n T hT - UnitBand.projection 0).comp (window m))‖ := by
  have hsmall := (window_error_tendsto sineProbe).eventually_lt_const
    (show (0 : ℝ) < (‖sineProbe‖ / 6) ^ 2 from sq_pos_of_pos (div_pos probe_pos (by norm_num)))
  obtain ⟨m, hm⟩ := hsmall.exists
  have hδ : ‖window m sineProbe - sineProbe‖ < ‖sineProbe‖ / 6 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hm
  refine ⟨m, ?_⟩
  intro n T hT
  let P := unfoldedProjection n T hT
  let S := UnitBand.projection 0
  let W := window m
  let D := W.comp ((P - S).comp W)
  let w := sineProbe
  have hp : P w = 0 := unfoldedProjection_probe ..
  have hs : S w = w := sineProjection_probe
  have hW (v : UnitBand.Space) : ‖W v‖ ≤ ‖v‖ := truncate_le m v
  have hP (v : UnitBand.Space) : ‖P v‖ ≤ ‖v‖ := (modeSpace n T hT).norm_starProjection_apply_le v
  have hS (v : UnitBand.Space) : ‖S v‖ ≤ ‖v‖ := sineProjection_contracts v
  have hid : W w = W ((P - S) (W w - w)) - D w := by
    change W w = W ((P - S) (W w - w)) - W ((P - S) (W w))
    have hz : (P - S) w = -w := by
      change P w - S w = -w
      rw [hp, hs, zero_sub]
    rw [map_sub (P - S), hz, sub_neg_eq_add, map_add]
    abel
  have hD (v : UnitBand.Space) : ‖(P - S) v‖ ≤ 2 * ‖v‖ :=
    (norm_sub_le (P v) (S v)).trans (by linarith [hP v, hS v])
  have hw : ‖W w‖ ≤ 2 * ‖W w - w‖ + ‖D w‖ := by
    calc
      ‖W w‖ = ‖W ((P - S) (W w - w)) - D w‖ := congrArg norm hid
      _ ≤ ‖W ((P - S) (W w - w))‖ + ‖D w‖ := norm_sub_le _ _
      _ ≤ 2 * ‖W w - w‖ + ‖D w‖ :=
        add_le_add ((hW ((P - S) (W w - w))).trans (hD (W w - w))) le_rfl
  have htri : ‖w‖ ≤ ‖W w‖ + ‖W w - w‖ := by
    calc
      ‖w‖ = ‖W w - (W w - w)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  change 1 / 2 ≤ ‖D‖
  by_contra! hlt
  have hmul := mul_lt_mul_of_pos_right hlt (show 0 < ‖w‖ from probe_pos)
  change ‖W w - w‖ < ‖w‖ / 6 at hδ
  linarith only [htri, hw, D.le_opNorm w, hmul, hδ]

/-- A fixed bounded Montgomery window separates the two operators in the
extended Hilbert trace norm, for every prefix rank and every height T > 1. -/
theorem exists_window_traceNorm_gap :
    ∃ m : ℕ, ∀ (n : ℕ) (T : ℝ) (hT : 1 < T),
      ENNReal.ofReal (1 / 2) ≤ HilbertNuclear.traceNorm
        ((window m).comp
          ((unfoldedProjection n T hT - UnitBand.projection 0).comp (window m))) := by
  obtain ⟨m, hm⟩ := exists_window_opNorm_gap
  exact ⟨m, fun n T hT => (ENNReal.ofReal_le_ofReal (hm n T hT)).trans
    (HilbertNuclear.opNorm_le_traceNorm _)⟩

theorem no_rank_schedule_centered_sine (rank : ℕ → ℕ) (height : ℕ → ℝ)
    (h : ∀ k, 1 < height k) :
    ¬ ∀ m : ℕ, Tendsto (fun k => HilbertNuclear.traceNorm
      ((window m).comp ((unfoldedProjection (rank k) (height k) (h k) -
        UnitBand.projection 0).comp (window m)))) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_window_traceNorm_gap
  intro hall
  have hp : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨k, hk⟩ := ((hall m).eventually_lt_const hp).exists
  exact (not_lt_of_ge (hm (rank k) (height k) (h k))) hk

end RiemannResearch.RH.Pareto.MellinFrequency.MontgomeryBand
