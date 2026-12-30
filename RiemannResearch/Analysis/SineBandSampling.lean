import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The sampling identity on every translate of the integer lattice

Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open MeasureTheory Set Real
namespace RiemannResearch.Analysis.SineSampling
def wave (x t : ℝ) := Complex.exp (↑(t * (π * x)) * Complex.I)

theorem wave_cont (x : ℝ) : Continuous (wave x) := by
  unfold wave
  fun_prop

theorem wave_norm (x t : ℝ) : ‖wave x t‖ = 1 := by
  rw [wave, Complex.norm_exp_ofReal_mul_I]

theorem wave_integral (x : ℝ) :
    (∫ t in (-1 : ℝ)..1, wave x t) = 2 * (Real.sinc (π * x) : ℂ) := by
  by_cases hx : π * x = 0
  · simp [wave,hx]
    norm_num
  unfold wave
  rw [intervalIntegral.integral_comp_mul_right (fun t : ℝ => Complex.exp (t * Complex.I)) hx,
    neg_one_mul, one_mul, integral_exp_mul_I_eq_sinc, Complex.real_smul]
  push_cast
  have hp : ((π * x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  push_cast at hp
  have hx0 : (x : ℂ) ≠ 0 := right_ne_zero_of_mul hp
  field_simp

theorem coeff (x : ℝ) (n : ℤ) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (wave x) n =
      (Real.sinc (π * (x - n)) : ℂ) := by
  rw [fourierCoeffOn_eq_integral]
  have h (t : ℝ) :
      fourier (-n) (t : AddCircle (1 - (-1 : ℝ))) • wave x t = wave (x - n) t := by
    rw [fourier_coe_apply, smul_eq_mul, wave, wave, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [wave_integral, Complex.real_smul]
  push_cast
  ring

theorem samples (x : ℝ) :
    HasSum (fun n : ℤ => Real.sinc (π * (x - n)) ^ 2) 1 := by
  have hf : MemLp (wave x) 2 (volume.restrict (Ioc (-1) 1)) :=
    MemLp.of_bound (wave_cont x).aestronglyMeasurable 1
      (ae_of_all _ fun t => (wave_norm x t).le)
  have h := hasSum_sq_fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) hf
  simp only [coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, wave_norm, one_pow,
    intervalIntegral.integral_const, smul_eq_mul] at h
  norm_num at h
  exact h

end RiemannResearch.Analysis.SineSampling

end

noncomputable section
open MeasureTheory Set Real
open scoped InnerProductSpace ComplexConjugate
namespace RiemannResearch.Analysis.SineSampling

abbrev bandMeasure := (volume : Measure ℝ).restrict (Ioc (-1) 1)
abbrev Ambient := Lp ℂ 2 bandMeasure

theorem wave_mem (x : ℝ) : MemLp (wave x) 2 bandMeasure :=
  MemLp.of_bound (wave_cont x).aestronglyMeasurable 1
    (ae_of_all _ fun t => (wave_norm x t).le)

def raw (x : ℝ) : Ambient := (wave_mem x).toLp _

theorem raw_inner (x y : ℝ) :
    ⟪raw x, raw y⟫_ℂ = 2 * (Real.sinc (π * (y - x)) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← wave_integral, intervalIntegral.integral_of_le (by norm_num)]
  refine integral_congr_ae ?_
  filter_upwards [(wave_mem x).coeFn_toLp, (wave_mem y).coeFn_toLp] with t hx hy
  rw [raw, raw, hx, hy, RCLike.inner_apply, wave, wave, wave, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

def feat (x : ℝ) : Ambient := (Real.sqrt 2)⁻¹ • raw x

theorem feat_inner (x y : ℝ) :
    ⟪feat x, feat y⟫_ℝ = Real.sinc (π * (x - y)) := by
  have he : ⟪raw y, raw x⟫_ℝ = (⟪raw y, raw x⟫_ℂ).re := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    exact integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (raw y) (raw x))
  rw [real_inner_comm, feat, feat, real_inner_smul_left, real_inner_smul_right, he, raw_inner]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [h]

abbrev band := (Submodule.span ℝ (Set.range feat)).topologicalClosure

def κ (x : ℝ) : band :=
  ⟨feat x, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self x))⟩

theorem gram (x y : ℝ) : ⟪κ x, κ y⟫_ℝ = Real.sinc (π * (x-y)) := feat_inner x y

end RiemannResearch.Analysis.SineSampling

end

noncomputable section
open MeasureTheory Set Real
open scoped InnerProductSpace
namespace RiemannResearch.Analysis.SineSampling

theorem norm_kernel (x : ℝ) : ‖κ x‖ = 1 := by
  have h := gram x x
  rw [real_inner_self_eq_norm_sq, sub_self, mul_zero, Real.sinc_zero] at h
  nlinarith [norm_nonneg (κ x)]

theorem kernel_total (u : band) (h : ∀ x, ⟪κ x, u⟫_ℝ = 0) : u = 0 := by
  let V : Submodule ℝ Ambient := (innerSL ℝ (u : Ambient)).ker
  have hle : Submodule.span ℝ (Set.range feat) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change ⟪u, κ x⟫_ℝ = 0
    rw [real_inner_comm, h]
  have hcl : band ≤ V := Submodule.topologicalClosure_minimal _ hle
    (ContinuousLinearMap.isClosed_ker _)
  have he : ⟪u,u⟫_ℝ = 0 := hcl u.property
  exact inner_self_eq_zero.mp he

def shift (t : ℝ) (n : ℤ) := κ (t + n)

theorem shift_orthonormal (t : ℝ) : Orthonormal ℝ (shift t) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [shift, shift, gram, add_sub_add_left_eq_sub]
  split
  · subst j; simp
  next h =>
    have hd : (i : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hd), mul_comm, ← Int.cast_sub,
      Real.sin_int_mul_pi, zero_div]

theorem shift_total (t : ℝ) :
    (Submodule.span ℝ (Set.range (shift t)))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun u hu => ?_
  change u = 0
  have hu' (n : ℤ) : ⟪shift t n,u⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span (mem_range_self n))
  apply kernel_total
  intro x
  by_cases h : u = 0
  · simp [h]
  let w : band := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hw' (n : ℤ) : ⟪shift t n,w⟫_ℝ = 0 := by
    unfold w
    rw [real_inner_smul_right, hu', mul_zero]
  let a := ⟪κ x,w⟫_ℝ
  have he (n : ℤ) : ⟪shift t n, κ x - a • w⟫_ℝ = Real.sinc (π * (x - t - n)) := by
    rw [inner_sub_right, real_inner_smul_right, hw', mul_zero, sub_zero, real_inner_comm,
      shift, gram, sub_add_eq_sub_sub]
  have hb := (shift_orthonormal t).tsum_inner_products_le (κ x - a • w)
  simp only [he, Real.norm_eq_abs, sq_abs, (samples (x-t)).tsum_eq] at hb
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_kernel, hw, Real.norm_eq_abs,
    mul_one, sq_abs] at hb
  have ha : a = 0 := by
    change (1:ℝ) ≤ 1 ^ 2 - 2 * (a * a) + a ^ 2 at hb
    nlinarith
  change ⟪κ x, ‖u‖⁻¹ • u⟫_ℝ = 0 at ha
  rw [real_inner_smul_right] at ha
  exact (mul_eq_zero.mp ha).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr h))

end RiemannResearch.Analysis.SineSampling

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace
namespace RiemannResearch.Analysis.SineSampling

theorem kernel_cont : Continuous κ := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have he (y : ℝ) : dist (κ y) (κ x) =
      Real.sqrt (1 ^ 2 - 2 * Real.sinc (π * (y - x)) + 1 ^ 2) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_kernel,
      norm_kernel, gram]
  simp_rw [he]
  have h : Continuous (fun y : ℝ => Real.sqrt (1 ^ 2 - 2 * Real.sinc (π * (y - x)) + 1 ^ 2)) :=
    (continuous_const.sub (continuous_const.mul
      (Real.continuous_sinc.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))) |>.add continuous_const).sqrt
  simpa [show (1 : ℝ) - 2 + 1 = 0 by norm_num] using h.tendsto x

theorem sample_sum (u : band) (t : ℝ) :
    HasSum (fun n : ℤ => ⟪κ (t + n),u⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
  let B := HilbertBasis.mkOfOrthogonalEqBot (shift_orthonormal t) (shift_total t)
  have h := B.hasSum_inner_mul_inner u u
  simp only [B, HilbertBasis.coe_mkOfOrthogonalEqBot, shift,
    real_inner_self_eq_norm_sq, ← real_inner_comm u, ← sq] at h
  exact h

def arc (n : ℤ) : Set ℝ := Ioc (n : ℝ) (1+n)

theorem arc_cover : (⋃ n, arc n) = univ := by
  apply eq_univ_of_forall
  intro x
  refine mem_iUnion.mpr ⟨⌈x⌉ - 1, ?_⟩
  simp only [arc, mem_Ioc, Int.cast_sub, Int.cast_one]
  constructor <;> linarith [Int.ceil_lt_add_one x, Int.le_ceil x]

theorem arc_disjoint : Pairwise (Function.onFun Disjoint arc) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  simp only [arc, mem_Ioc] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have he : (i : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt h
    linarith
  · have he : (j : ℝ) + 1 ≤ i := by exact_mod_cast Int.add_one_le_of_lt h
    linarith

theorem mass (u : band) : (∫ x, ⟪κ x,u⟫_ℝ ^ 2) = ‖u‖ ^ 2 := by
  let f (x : ℝ) := ⟪κ x,u⟫_ℝ ^ 2
  have hc : Continuous f := (kernel_cont.inner continuous_const).pow _
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hg (t : ℝ) : HasSum (fun n : ℤ => f (t + n)) (‖u‖ ^ 2) := sample_sum u t
  have hh : Integrable (fun t => ∑' n : ℤ, f (t+n)) μ := by
    simp_rw [fun t => (hg t).tsum_eq]
    exact integrable_const _
  have h : HasSum (fun n : ℤ => ∫ t, f (t+n) ∂μ) (∫ _t, ‖u‖ ^ 2 ∂μ) :=
    hasSum_integral_of_dominated_convergence (F := fun n : ℤ => fun t : ℝ => f (t+n))
      (f := fun _ => ‖u‖ ^ 2) (fun n : ℤ => fun t : ℝ => f (t+n))
      (fun _ => (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (fun _ => ae_of_all _ fun _ => (Real.norm_of_nonneg (sq_nonneg _)).le)
      (ae_of_all _ fun t => (hg t).summable) hh (ae_of_all _ hg)
  have he (n : ℤ) : (∫ t, f (t+n) ∂μ) = ∫ x in arc n, f x := by
    unfold μ arc
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_add_right, zero_add,
      intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ 1+n)]
  have hu : (∫ _t, ‖u‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by simp [μ]
  simp_rw [he, hu] at h
  have hi : IntegrableOn f (⋃ n, arc n) := by
    refine integrableOn_iUnion_of_summable_integral_norm (fun n => hc.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) ?_
    simp_rw [fun x => Real.norm_of_nonneg (show 0 ≤ f x from sq_nonneg _)]
    exact h.summable
  have hm := integral_iUnion (s := arc) (fun _ => measurableSet_Ioc) arc_disjoint hi
  rw [arc_cover, setIntegral_univ] at hm
  exact hm.trans h.tsum_eq

end RiemannResearch.Analysis.SineSampling

end
