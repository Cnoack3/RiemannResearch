import RiemannResearch.RH.MellinMontgomeryRankHeight
import RiemannResearch.RH.MellinModeOrthonormality
import RiemannResearch.Analysis.HilbertNuclearNorm
import RiemannResearch.Analysis.UnitBandProjection
import RiemannResearch.Analysis.FourierL1L2Plancherel
import RiemannResearch.Analysis.MellinLogStepContinuity
import RiemannResearch.RH.ResidueOrthonormalCoordinates
import RiemannResearch.RH.ThresholdHilbertSpace
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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

/-! ## Positive-band limit on the Montgomery chart

Draft against 5d06a4575036e1ab1ab70b11f641c9e02e70428f. The argument
uses the real orthonormal residue modes and the exact clipped log cells.
The window/weak/strong reduction uses only Hilbert space geometry.
-/

section LocalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {l : Filter ι}

/-- Weak convergence upgrades to norm convergence on each vector when the
approximants and the limit have the orthogonal-projection energy identity. -/
theorem strong_of_weak_projection_energy (P : ι → E →L[ℂ] E) (Q : E →L[ℂ] E)
    (hP : ∀ i x, ‖P i x‖ ^ 2 = (inner ℂ (P i x) x).re)
    (hQ : ∀ x, ‖Q x‖ ^ 2 = (inner ℂ (Q x) x).re)
    (hweak : ∀ x y, Tendsto (fun i => inner ℂ (P i x) y) l (𝓝 (inner ℂ (Q x) y)))
    (x : E) : Tendsto (fun i => P i x) l (𝓝 (Q x)) := by
  have h₁ : Tendsto (fun i => (inner ℂ (P i x) x).re) l (𝓝 (‖Q x‖ ^ 2)) := by
    rw [hQ x]
    exact (Complex.continuous_re.tendsto _).comp (hweak x x)
  have h₂ : Tendsto (fun i => (inner ℂ (P i x) (Q x)).re) l (𝓝 (‖Q x‖ ^ 2)) := by
    rw [← show (inner ℂ (Q x) (Q x)).re = ‖Q x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    exact (Complex.continuous_re.tendsto _).comp (hweak x (Q x))
  have h₃ : Tendsto (fun i => (inner ℂ (P i x) x).re -
      2 * (inner ℂ (P i x) (Q x)).re + ‖Q x‖ ^ 2) l
        (𝓝 (‖Q x‖ ^ 2 - 2 * ‖Q x‖ ^ 2 + ‖Q x‖ ^ 2)) :=
    (h₁.sub (tendsto_const_nhds.mul h₂)).add tendsto_const_nhds
  rw [show ‖Q x‖ ^ 2 - 2 * ‖Q x‖ ^ 2 + ‖Q x‖ ^ 2 = 0 by ring] at h₃
  have hsq (i : ι) : ‖P i x - Q x‖ ^ 2 =
      (inner ℂ (P i x) x).re - 2 * (inner ℂ (P i x) (Q x)).re + ‖Q x‖ ^ 2 := by
    calc
      ‖P i x - Q x‖ ^ 2 = ‖P i x‖ ^ 2 -
          2 * (inner ℂ (P i x) (Q x)).re + ‖Q x‖ ^ 2 :=
        norm_sub_sq (𝕜 := ℂ) (P i x) (Q x)
      _ = _ := by rw [hP i x]
  have hs : Tendsto (fun i => ‖P i x - Q x‖ ^ 2) l (𝓝 0) :=
    h₃.congr' (Filter.Eventually.of_forall fun i => (hsq i).symm)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hs.eventually_lt_const (sq_pos_of_pos hε)] with i hi
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hi

private theorem window_coefficient_bound (D W : E →L[ℂ] E)
    (hD : ∀ z, ‖D z‖ ≤ 2 * ‖z‖) (hW : ∀ z, ‖W z‖ ≤ ‖z‖)
    (hs : ∀ u v, inner ℂ (W u) v = inner ℂ u (W v)) (x y : E) :
    ‖inner ℂ (D x) y‖ ≤
      2 * ‖x - W x‖ * ‖y‖ + 2 * ‖x‖ * ‖y - W y‖ +
      ‖W.comp (D.comp W)‖ * ‖x‖ * ‖y‖ := by
  let C := W.comp (D.comp W)
  have hsplit : inner ℂ (D x) y = inner ℂ (D (x - W x)) y +
      inner ℂ (D (W x)) (y - W y) + inner ℂ (C x) y := by
    change _ = _ + _ + inner ℂ (W (D (W x))) y
    rw [map_sub, inner_sub_left, inner_sub_right, hs]
    abel
  rw [hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hD _).trans
          (mul_le_mul_of_nonneg_left (hW x) (by norm_num))) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (C.le_opNorm x) (norm_nonneg _))

/-- Two-sided local operator-norm convergence on exhaustive self-adjoint
contractions implies global convergence of matrix coefficients. -/
theorem weak_of_window_opNorm (P : ι → E →L[ℂ] E) (Q : E →L[ℂ] E)
    (W : ℕ → E →L[ℂ] E) (hP : ∀ i z, ‖P i z‖ ≤ ‖z‖) (hQ : ∀ z, ‖Q z‖ ≤ ‖z‖)
    (hW : ∀ m z, ‖W m z‖ ≤ ‖z‖)
    (hs : ∀ m u v, inner ℂ (W m u) v = inner ℂ u (W m v))
    (hexh : ∀ z, Tendsto (fun m => W m z) atTop (𝓝 z))
    (hlocal : ∀ m, Tendsto (fun i => ‖(W m).comp ((P i - Q).comp (W m))‖) l (𝓝 0))
    (x y : E) : Tendsto (fun i => inner ℂ (P i x) y) l (𝓝 (inner ℂ (Q x) y)) := by
  have htail (z : E) : Tendsto (fun m => ‖z - W m z‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := z)).sub (hexh z)).norm
  have hxy : Tendsto (fun m => 2 * ‖x - W m x‖ * ‖y‖ +
      (2 * ‖x‖) * ‖y - W m y‖) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul (htail x)).mul
      (tendsto_const_nhds (x := ‖y‖))).add
        ((tendsto_const_nhds (x := 2 * ‖x‖)).mul (htail y))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := (hxy.eventually_lt_const (half_pos hε)).exists
  have hc : Tendsto (fun i => ‖(W m).comp ((P i - Q).comp (W m))‖ * ‖x‖ * ‖y‖)
      l (𝓝 0) := by
    simpa using (((hlocal m).mul (tendsto_const_nhds (x := ‖x‖))).mul
      (tendsto_const_nhds (x := ‖y‖)))
  filter_upwards [hc.eventually_lt_const (half_pos hε)] with i hi
  have hd (z : E) : ‖(P i - Q) z‖ ≤ 2 * ‖z‖ := by
    change ‖P i z - Q z‖ ≤ 2 * ‖z‖
    calc
      ‖P i z - Q z‖ ≤ ‖P i z‖ + ‖Q z‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖z‖ := add_le_add (hP i z) (hQ z)
      _ = 2 * ‖z‖ := (two_mul _).symm
  have hb := window_coefficient_bound (P i - Q) (W m) hd (hW m) (hs m) x y
  rw [dist_eq_norm, ← inner_sub_left]
  exact hb.trans_lt (by linarith only [hm, hi])

end LocalConvergence

private theorem montgomery_window_symmetric (m : ℕ) (u v : UnitBand.Space) :
    inner ℂ (window m u) v = inner ℂ u (window m v) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [truncate_ae m u, truncate_ae m v] with x hu hv
  change window m u x = _ at hu
  change window m v x = _ at hv
  by_cases h : x ∈ box m <;> simp [hu, hv, h]

private theorem montgomery_window_tendsto (u : UnitBand.Space) :
    Tendsto (fun m => window m u) atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(window_error_tendsto u).eventually_lt_const (sq_pos_of_pos hε)] with m hm
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hm

private theorem band_projection_energy (c : ℝ) (u : UnitBand.Space) :
    ‖UnitBand.projection c u‖ ^ 2 = (inner ℂ (UnitBand.projection c u) u).re := by
  have hi : inner ℂ (UnitBand.projection c u) (UnitBand.projection c u) =
      inner ℂ (UnitBand.projection c u) u := by
    rw [← UnitBand.projection_symmetric, UnitBand.projection_idempotent]
  rw [← hi]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

private theorem band_projection_contracts (c : ℝ) (u : UnitBand.Space) :
    ‖UnitBand.projection c u‖ ≤ ‖u‖ := by
  rw [UnitBand.projection_apply]
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ) _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have hm : ‖UnitBand.multiplier c (𝓕⁻ u : UnitBand.Space)‖ ≤ ‖(𝓕⁻ u : UnitBand.Space)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [UnitBand.multiplier_apply_ae c (𝓕⁻ u : UnitBand.Space)] with v hv
    by_cases h : v ∈ UnitBand.band c <;> simp [hv, UnitBand.symbol, h]
  exact hm.trans_eq ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map u)

/-- The reduction uses the actual operators and the repository's extended
Hilbert nuclear norm, for any fixed translate of the unit band. -/
theorem strong_of_local_traceNorm_band {ι : Type*} {l : Filter ι}
    (n : ι → ℕ) (T : ι → ℝ) (hT : ∀ i, 1 < T i) (c : ℝ)
    (hlocal : ∀ m, Tendsto (fun i => HilbertNuclear.traceNorm
      ((window m).comp ((unfoldedProjection (n i) (T i) (hT i) -
        UnitBand.projection c).comp (window m)))) l (𝓝 0))
    (x : UnitBand.Space) : Tendsto (fun i => unfoldedProjection (n i) (T i) (hT i) x)
      l (𝓝 (UnitBand.projection c x)) := by
  let P := fun i => unfoldedProjection (n i) (T i) (hT i)
  let Q := UnitBand.projection c
  have hop (m : ℕ) : Tendsto (fun i => ‖(window m).comp ((P i - Q).comp (window m))‖)
      l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(hlocal m).eventually_lt_const (ENNReal.ofReal_pos.mpr hε)] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((HilbertNuclear.opNorm_le_traceNorm _).trans_lt hi)
  have hw := weak_of_window_opNorm P Q window
    (fun i => (modeSpace (n i) (T i) (hT i)).norm_starProjection_apply_le)
    (band_projection_contracts c) truncate_le montgomery_window_symmetric
    montgomery_window_tendsto hop
  exact strong_of_weak_projection_energy P Q
    (fun i z => ((modeSpace (n i) (T i) (hT i)).re_inner_starProjection_eq_normSq z).symm)
    (band_projection_energy c) hw x

section PositiveBandCells

private def bandInput : UnitBand.Space :=
  indicatorConstLp 2 (s := Icc (0 : ℝ) 1) measurableSet_Icc
    (by simp [Real.volume_Icc]) (1 : ℂ)

/-- The Fourier image of the unit indicator of the positive band. -/
def positiveBandProbe : UnitBand.Space := 𝓕 bandInput

theorem positiveBandProbe_norm : ‖positiveBandProbe‖ = 1 := by
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ) bandInput‖ = 1
  rw [LinearIsometryEquiv.norm_map]
  unfold bandInput
  rw [norm_indicatorConstLp (p := 2) (c := (1 : ℂ)) (by norm_num) (by norm_num), norm_one, one_mul,
    Real.volume_real_Icc_of_le zero_le_one] <;> simp

theorem positiveBandProjection_probe : UnitBand.projection (1 / 2) positiveBandProbe =
    positiveBandProbe := by
  apply (UnitBand.projection_fixed_iff _ _).mpr
  simp only [positiveBandProbe, FourierTransform.fourierInv_fourier_eq]
  have hband : UnitBand.band (1 / 2) = Icc (0 : ℝ) 1 := by norm_num [UnitBand.band]
  rw [hband]
  filter_upwards [show ⇑bandInput =ᵐ[volume] (Icc (0 : ℝ) 1).indicator
    (fun _ => (1 : ℂ)) from indicatorConstLp_coeFn] with v hv
  intro h
  simp [hv, h]

private def edge (T : ℝ) (k : ℕ) : ℝ := min (logBoundary k / Real.log T) 1
private def slope (T : ℝ) : ℂ := -criticalPoint T * (Real.log T : ℝ)
private def wave (T v : ℝ) : ℂ := Complex.exp (slope T * (v : ℂ))
private def raw (T : ℝ) (j : ℕ) (v : ℝ) : ℂ :=
  (Real.sqrt (Real.log T) : ℂ) * carrier T (Real.log T) (residueMode j) v

/-- Signed overlap with the normalized log cell at physical integer k+1,
cut off at the right edge of the positive unit band. -/
def positiveBandCellCoefficient (T : ℝ) (k : ℕ) : ℂ :=
  ((Real.sqrt (Real.log T) : ℂ) / (Real.sqrt (paretoWeight k) : ℂ)) *
    ((wave T (edge T (k+1)) - wave T (edge T k)) / slope T)

private theorem edge_zero (T : ℝ) : edge T 0 = 0 := by simp [edge]

private theorem edge_left {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k < ⌊T⌋₊) :
    edge T k = logBoundary k / Real.log T := by
  have h : ((k+1 : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  apply min_eq_left
  exact (div_le_one (Real.log_pos hT)).mpr
    (Real.log_le_log (by positivity) (h.trans (Nat.floor_le (by linarith))))

private theorem edge_last {T : ℝ} (hT : 1 < T) : edge T ⌊T⌋₊ = 1 := by
  apply min_eq_right
  apply (one_le_div (Real.log_pos hT)).mpr
  apply Real.log_le_log (by linarith)
  simpa using (Nat.lt_floor_add_one T).le

private theorem edge_mono {T : ℝ} (hT : 1 < T) (k : ℕ) : edge T k ≤ edge T (k+1) :=
  min_le_min (div_le_div_of_nonneg_right (logBoundary_lt_succ k).le (Real.log_pos hT).le) le_rfl

private theorem slope_ne {T : ℝ} (hT : 1 < T) : slope T ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (criticalPoint_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (Real.log_pos hT).ne')

private theorem wave_eq (T v : ℝ) : wave T v =
    Complex.exp (((-(T * Real.log T * v) : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-(Real.log T * v) / 2) : ℂ) := by
  unfold wave
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold slope criticalPoint
  push_cast
  ring

private theorem wave_norm (T v : ℝ) : ‖wave T v‖ = Real.exp (-(Real.log T * v) / 2) := by
  rw [wave_eq, norm_mul]
  simp [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem inv_mode_ae_raw (T : ℝ) (hT : 1 < T) (j : ℕ) :
    ⇑(𝓕⁻ (unfoldedMode T hT j) : UnitBand.Space) =ᵐ[volume] raw T j := by
  simp only [unfoldedMode, FourierTransform.fourierInv_smul, FourierTransform.fourierInv_fourier_eq]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (Real.log T) : ℂ)
    ((carrier_memLp T (Real.log_pos hT) (residueMode j)).toLp _),
    (carrier_memLp T (Real.log_pos hT) (residueMode j)).coeFn_toLp] with v hv hc
  rw [hv, Pi.smul_apply, hc] <;> rfl

private theorem raw_on_cell {T : ℝ} (hT : 1 < T) (j : ℕ) {k : ℕ} (hk : k < ⌊T⌋₊)
    {v : ℝ} (hv : v ∈ Ioo (edge T k) (edge T (k+1))) :
    raw T j v = wave T v * (((Real.sqrt (Real.log T) : ℂ) / (Real.sqrt (paretoWeight k) : ℂ)) *
      (residueMode j k : ℂ)) := by
  have hL := Real.log_pos hT
  have hl := hv.1
  rw [edge_left hT hk] at hl
  have hu : Real.log T * v ∈ Ioo (logBoundary k) (logBoundary (k+1)) := by
    constructor
    · simpa only [mul_comm] using (div_lt_iff₀ hL).mp hl
    · have hh := hv.2.trans_le (min_le_left (logBoundary (k+1) / Real.log T) 1)
      simpa only [mul_comm] using (lt_div_iff₀ hL).mp hh
  have step := logarithmicStep_eq_on_cell
    (fun k => (hilbertSequence (residueMode j) k : ℂ)) k hu
  simp only [raw, carrier, paretoMellinLogComplexProfile, mellinLogProfile, step,
    Complex.real_smul, hilbertSequence_succ, Complex.ofReal_div, wave_eq]
  ring

/-- Exact Fourier overlap, including the last clipped interval. The coordinate
of the real orthonormal mode is in the unweighted lp space. -/
private theorem probe_mode_signed_sum (T : ℝ) (hT : 1 < T) (j : ℕ) :
    inner ℂ positiveBandProbe (unfoldedMode T hT j) =
      ∑ k ∈ Finset.range ⌊T⌋₊, (residueMode j k : ℂ) * positiveBandCellCoefficient T k := by
  let u := unfoldedMode T hT j
  have hu : (𝓕 (𝓕⁻ u : UnitBand.Space) : UnitBand.Space) = u :=
    FourierTransform.fourier_fourierInv_eq _
  have hi : Integrable (raw T j) :=
    (carrier_integrable T (Real.log_pos hT) j).const_mul _
  calc
    inner ℂ positiveBandProbe u = inner ℂ bandInput (𝓕⁻ u : UnitBand.Space) := by
      unfold positiveBandProbe
      calc
        _ = inner ℂ (𝓕 bandInput : UnitBand.Space) (𝓕 (𝓕⁻ u : UnitBand.Space)) := by rw [hu]
        _ = _ := Lp.inner_fourier_eq _ _
    _ = ∫ v in Icc (0 : ℝ) 1, (𝓕⁻ u : UnitBand.Space) v :=
      L2.inner_indicatorConstLp_one _ _ _
    _ = ∫ v in (0 : ℝ)..1, raw T j v := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
      exact integral_congr_ae (ae_restrict_of_ae (inv_mode_ae_raw T hT j))
    _ = ∑ k ∈ Finset.range ⌊T⌋₊, ∫ v in edge T k..edge T (k+1), raw T j v := by
      simpa only [edge_zero, edge_last hT] using
        (intervalIntegral.sum_integral_adjacent_intervals (a := edge T) (n := ⌊T⌋₊)
          (fun _ _ => hi.intervalIntegrable)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [intervalIntegral.integral_congr_Ioo_of_le (edge_mono hT k)
        (fun v hv => raw_on_cell hT j (Finset.mem_range.mp hk) hv),
        intervalIntegral.integral_mul_const]
      simp only [positiveBandCellCoefficient, wave, integral_exp_mul_complex (slope_ne hT)]
      ring

private theorem cellCoefficient_sq_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k < ⌊T⌋₊) :
    ‖positiveBandCellCoefficient T k‖ ^ 2 ≤ 4 * ((k : ℝ) + 2) / (Real.log T * T ^ 2) := by
  have hL := Real.log_pos hT
  have ht : 0 < T := by linarith
  have hw := paretoWeight_pos k
  have hS := norm_pos_iff.mpr (criticalPoint_ne_zero T)
  have hts : T ≤ ‖criticalPoint T‖ := by
    have hi : (criticalPoint T).im = T := by simp [criticalPoint]
    simpa only [hi, abs_of_pos ht] using Complex.abs_im_le_norm (criticalPoint T)
  let d := wave T (edge T (k+1)) - wave T (edge T k)
  have hd : ‖d‖ ≤ 2 * Real.exp (-(Real.log T * edge T k) / 2) := by
    apply (norm_sub_le _ _).trans
    rw [wave_norm, wave_norm, two_mul]
    refine add_le_add ?_ le_rfl
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (edge_mono hT k) hL.le]
  have hb : Real.log T * edge T k = logBoundary k := by
    rw [edge_left hT hk]
    field_simp [hL.ne']
  have he : Real.exp (-(Real.log T * edge T k) / 2) ^ 2 = 1 / ((k : ℝ) + 1) := by
    rw [hb, pow_two, ← Real.exp_add, show -logBoundary k / 2 + -logBoundary k / 2 =
      -logBoundary k by ring, Real.exp_neg]
    simp [logBoundary, Real.exp_log (by positivity : 0 < (k : ℝ) + 1), one_div]
  have hd' : ‖d‖ ^ 2 ≤ 4 / ((k : ℝ) + 1) := by
    calc
      ‖d‖ ^ 2 ≤ (2 * Real.exp (-(Real.log T * edge T k) / 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = 4 / ((k : ℝ) + 1) := by
        rw [mul_pow, he] <;> norm_num [div_eq_mul_inv]
  have hs : ‖slope T‖ ^ 2 = ‖criticalPoint T‖ ^ 2 * Real.log T ^ 2 := by
    simp [slope, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hid : ‖positiveBandCellCoefficient T k‖ ^ 2 =
      ‖d‖ ^ 2 / (paretoWeight k * Real.log T * ‖criticalPoint T‖ ^ 2) := by
    simp only [positiveBandCellCoefficient, d, norm_mul, norm_div, mul_pow, div_pow, hs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hL.le, Real.sq_sqrt hw.le]
    field_simp [hL.ne', hw.ne', hS.ne'] <;> ring
  rw [hid]
  calc
    _ ≤ (4 / ((k : ℝ) + 1)) / (paretoWeight k * Real.log T * ‖criticalPoint T‖ ^ 2) :=
      div_le_div_of_nonneg_right hd' (by positivity)
    _ = 4 * ((k : ℝ) + 2) / (Real.log T * ‖criticalPoint T‖ ^ 2) := by
      unfold paretoWeight
      field_simp [hL.ne', hS.ne', (by positivity : (k : ℝ) + 1 ≠ 0),
        (by positivity : (k : ℝ) + 2 ≠ 0)] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hts 2) hL.le)

private theorem cellCoefficient_budget {T : ℝ} (hT : 1 < T) :
    ∑ k ∈ Finset.range ⌊T⌋₊, ‖positiveBandCellCoefficient T k‖ ^ 2 ≤ 8 / Real.log T := by
  have ht : 0 < T := by linarith
  have hL := Real.log_pos hT
  have hfloor := Nat.floor_le ht.le
  calc
    _ ≤ ∑ _k ∈ Finset.range ⌊T⌋₊, 4 * (T+1) / (Real.log T * T ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have h : ((k+1 : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk'
      apply (cellCoefficient_sq_le hT hk').trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast at h
      linarith
    _ = (⌊T⌋₊ : ℝ) * (4 * (T+1) / (Real.log T * T ^ 2)) := by simp
    _ ≤ T * (4 * (T+1) / (Real.log T * T ^ 2)) :=
      mul_le_mul_of_nonneg_right hfloor (by positivity)
    _ = (4 * (T+1) / T) / Real.log T := by field_simp [ht.ne', hL.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ ht).mpr (by linarith)) hL.le

private def realCoordinates (H : ℕ) (a : ℕ → ℝ) : ThresholdHilbert :=
  ∑ k ∈ Finset.range H, lp.single 2 k (a k)

private theorem realCoordinates_inner (H : ℕ) (a : ℕ → ℝ) (f : ThresholdHilbert) :
    inner ℝ f (realCoordinates H a) = ∑ k ∈ Finset.range H, f k * a k := by
  simp [realCoordinates, inner_sum, lp.inner_single_right, mul_comm]

private theorem realCoordinates_norm_sq (H : ℕ) (a : ℕ → ℝ) :
    ‖realCoordinates H a‖ ^ 2 = ∑ k ∈ Finset.range H, a k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, realCoordinates_inner]
  apply Finset.sum_congr rfl
  intro k hk
  have hcoord : realCoordinates H a k = a k := by
    simp only [realCoordinates, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single]
    calc
      (∑ i ∈ Finset.range H, (Pi.single i (a i) : ℕ → ℝ) k) =
          (Pi.single k (a k) : ℕ → ℝ) k := by
        apply Finset.sum_eq_single k
        · intro i _ hi
          exact Pi.single_eq_of_ne hi.symm _
        · intro hn
          exact (hn hk).elim
      _ = _ := Pi.single_eq_same _ _
  rw [hcoord, pow_two]

/-- Bessel on the real/imaginary coordinates avoids any factor of the
conductor rank, and does not require the real residue modes to be complete. -/
private theorem residue_coordinate_bessel (n H : ℕ) (a : ℕ → ℂ) :
    ∑ j : Fin n, ‖∑ k ∈ Finset.range H, (residueMode j.val k : ℂ) * a k‖ ^ 2 ≤
      ∑ k ∈ Finset.range H, ‖a k‖ ^ 2 := by
  let R := realCoordinates H (fun k => (a k).re)
  let I := realCoordinates H (fun k => (a k).im)
  let b (j : Fin n) := ∑ k ∈ Finset.range H, (residueMode j.val k : ℂ) * a k
  have hr (j : Fin n) : (b j).re = inner ℝ (residueMode j.val) R := by
    simp [b, R, realCoordinates_inner, Complex.re_sum, Complex.mul_re]
  have hi (j : Fin n) : (b j).im = inner ℝ (residueMode j.val) I := by
    simp [b, I, realCoordinates_inner, Complex.im_sum, Complex.mul_im]
  have split (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have ho := residueMode_orthonormal.comp (fun j : Fin n => j.val) (fun _ _ h => Fin.ext h)
  have hr' := ho.sum_inner_products_le (s := Finset.univ) R
  have hi' := ho.sum_inner_products_le (s := Finset.univ) I
  change (∑ j : Fin n, ‖b j‖ ^ 2) ≤ _
  simp only [Real.norm_eq_abs, sq_abs, Function.comp_apply] at hr' hi'
  simp only [split, hr, hi, Finset.sum_add_distrib]
  simpa only [R, I, realCoordinates_norm_sq] using add_le_add hr' hi'

private theorem projection_probe_energy (n : ℕ) (T : ℝ) (hT : 1 < T) :
    ‖unfoldedProjection n T hT positiveBandProbe‖ ^ 2 =
      ∑ j : Fin n, ‖inner ℂ positiveBandProbe (unfoldedMode T hT j.val)‖ ^ 2 := by
  let v := fun j : Fin n => unfoldedMode T hT j.val
  let b := fun j : Fin n => inner ℂ (v j) positiveBandProbe
  have ho : Orthonormal ℂ v := (unfoldedMode_orthonormal T hT).comp Fin.val
    (fun _ _ h => Fin.ext h)
  have hid := congrArg Complex.re (ho.inner_sum b b Finset.univ)
  have hsq (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    change (starRingEnd ℂ z * z).re = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hself (z : UnitBand.Space) : (inner ℂ z z).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  simp only [hself, Complex.re_sum, hsq] at hid
  rw [unfoldedProjection_apply]
  calc
    _ = ∑ j : Fin n, ‖b j‖ ^ 2 := hid
    _ = _ := Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => t ^ 2)
      (norm_inner_symm (𝕜 := ℂ) (v j) positiveBandProbe))

/-- Exact signed finite formula for the energy of the arithmetic projection
on the positive-band probe, including the clipped terminal cell. -/
theorem positiveBandProbe_energy_eq (n : ℕ) (T : ℝ) (hT : 1 < T) :
    ‖unfoldedProjection n T hT positiveBandProbe‖ ^ 2 =
      ∑ j : Fin n, ‖∑ k ∈ Finset.range ⌊T⌋₊, (residueMode j.val k : ℂ) *
        positiveBandCellCoefficient T k‖ ^ 2 := by
  simp only [projection_probe_energy, probe_mode_signed_sum]

/-- Quantitative failure on one fixed unit vector for every conductor rank. -/
theorem positiveBandProbe_energy_le (n : ℕ) (T : ℝ) (hT : 1 < T) :
    ‖unfoldedProjection n T hT positiveBandProbe‖ ^ 2 ≤ 8 / Real.log T := by
  rw [positiveBandProbe_energy_eq]
  exact (residue_coordinate_bessel n ⌊T⌋₊ (positiveBandCellCoefficient T)).trans
    (cellCoefficient_budget hT)

theorem no_rank_schedule_positive_band (rank : ℕ → ℕ) (height : ℕ → ℝ)
    (h : ∀ k, 1 < height k) (hh : Tendsto height atTop atTop) :
    ¬ ∀ m : ℕ, Tendsto (fun k => HilbertNuclear.traceNorm
      ((window m).comp ((unfoldedProjection (rank k) (height k) (h k) -
        UnitBand.projection (1 / 2)).comp (window m)))) atTop (𝓝 0) := by
  intro hloc
  have hs := strong_of_local_traceNorm_band rank height h (1 / 2) hloc positiveBandProbe
  rw [positiveBandProjection_probe] at hs
  have h₁ := hs.norm.pow 2
  rw [positiveBandProbe_norm, one_pow] at h₁
  have hlog : Tendsto (fun k => 8 / Real.log (height k)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hh)
  have h₀ : Tendsto
      (fun k => ‖unfoldedProjection (rank k) (height k) (h k) positiveBandProbe‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun k => positiveBandProbe_energy_le _ _ (h k)) hlog
  have bad : (1 : ℝ) = 0 := tendsto_nhds_unique h₁ h₀
  norm_num at bad

/-- A single bounded window works simultaneously for all ranks at all
sufficiently large real heights. -/
theorem exists_window_positive_band_traceNorm_gap :
    ∃ m : ℕ, ∀ᶠ T : ℝ in atTop, ∀ (hT : 1 < T) (n : ℕ),
      ENNReal.ofReal (1 / 2) ≤ HilbertNuclear.traceNorm
        ((window m).comp ((unfoldedProjection n T hT - UnitBand.projection (1 / 2)).comp
          (window m))) := by
  let w := positiveBandProbe
  have hw : ‖w‖ = 1 := positiveBandProbe_norm
  have htail : Tendsto (fun m => ‖window m w - w‖) atTop (𝓝 0) := by
    simpa using ((montgomery_window_tendsto w).sub (tendsto_const_nhds (x := w))).norm
  obtain ⟨m, hm⟩ := (htail.eventually_lt_const (by norm_num : (0 : ℝ) < 1/12)).exists
  refine ⟨m, ?_⟩
  have hlog : Tendsto (fun T : ℝ => 8 / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  filter_upwards [hlog.eventually_lt_const (by norm_num : (0 : ℝ) < (1/4)^2)] with T ht
  intro hT n
  let P := unfoldedProjection n T hT
  let S := UnitBand.projection (1/2)
  let W := window m
  let D := W.comp ((P - S).comp W)
  have hPw : ‖P w‖ < 1/4 := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
    ((positiveBandProbe_energy_le n T hT).trans_lt ht)
  have hs : S w = w := positiveBandProjection_probe
  have hP (v : UnitBand.Space) : ‖P v‖ ≤ ‖v‖ :=
    (modeSpace n T hT).norm_starProjection_apply_le v
  have hS (v : UnitBand.Space) : ‖S v‖ ≤ ‖v‖ :=
    band_projection_contracts (1 / 2) v
  have bound (v : UnitBand.Space) : ‖(P - S) v‖ ≤ 2 * ‖v‖ := by
    change ‖P v - S v‖ ≤ 2 * ‖v‖
    calc
      ‖P v - S v‖ ≤ ‖P v‖ + ‖S v‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + ‖v‖ := add_le_add (hP v) (hS v)
      _ = 2 * ‖v‖ := (two_mul _).symm
  have hW (v : UnitBand.Space) : ‖W v‖ ≤ ‖v‖ := truncate_le m v
  have hid : W w = W ((P - S) (W w - w)) + W (P w) - D w := by
    have hdiff : (P - S) w = P w - w := by
      change P w - S w = P w - w
      rw [hs]
    change W w = W ((P - S) (W w - w)) + W (P w) - W ((P - S) (W w))
    rw [map_sub (P - S), hdiff, map_sub W, map_sub W]
    abel
  have htri : ‖w‖ ≤ ‖W w‖ + ‖W w - w‖ := by
    calc
      _ = ‖W w - (W w - w)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hest : ‖W w‖ ≤ 2 * ‖W w-w‖ + ‖P w‖ + ‖D w‖ := by
    calc
      _ = ‖W ((P-S) (W w-w)) + W (P w) - D w‖ := congrArg norm hid
      _ ≤ ‖W ((P - S) (W w - w)) + W (P w)‖ + ‖D w‖ := norm_sub_le _ _
      _ ≤ (‖W ((P - S) (W w - w))‖ + ‖W (P w)‖) + ‖D w‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (2 * ‖W w - w‖ + ‖P w‖) + ‖D w‖ :=
        add_le_add (add_le_add ((hW _).trans (bound _)) (hW _)) le_rfl
  have hop : (1/2 : ℝ) ≤ ‖D‖ := by
    have hd := D.le_opNorm w
    rw [hw, mul_one] at hd
    change ‖W w - w‖ < 1/12 at hm
    linarith only [htri, hw, hm, hPw, hest, hd]
  exact (ENNReal.ofReal_le_ofReal hop).trans (HilbertNuclear.opNorm_le_traceNorm _)

end PositiveBandCells

end RiemannResearch.RH.Pareto.MellinFrequency.MontgomeryBand
