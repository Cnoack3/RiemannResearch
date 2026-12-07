import RiemannResearch.RH.BurnolNymanProductGap
import RiemannResearch.RH.BurnolCayleyJensen
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-!
# Dilation, common zeros and the Nyman range in the half-line model

The equality of the Nyman image and every exhaustive Volterra intersection
gives the legal capacity formula. The proof constructs scalar isometric
multipliers from the translates of projected Laplace kernels. Exact common
orders leave a zero-free relative divisor. An exponential tail estimate,
autocorrelation and the Poisson formula reduce this divisor to a constant
phase. The final sections identify the normalized product and the physical
Mellin range. Saturation of the product at one remains separate.

The source for the invariant-subspace strategy and the formulas is J.-F. Burnol,
A note on Nyman's equivalent formulation of the Riemann Hypothesis,
Theorem 1.2, (2.3), and Lemma 2.4, https://arxiv.org/abs/math/9910055.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ENNReal
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman
set_option backward.isDefEq.respectTransparency false

/-! ## Changes of variables for the completed spaces -/

private abbrev L2on (I : Set ℝ) := Lp ℂ 2 (volume.restrict I)

private structure Chart (I J : Set ℝ) where
  D : Set ℝ
  measD : MeasurableSet D
  sub : D ⊆ J
  p : ℝ → ℝ
  w : ℝ → ℝ
  d : ℝ → ℝ
  measP : Measurable p
  measW : Measurable w
  deriv : ∀ t ∈ D, HasDerivWithinAt p (d t) D t
  inj : InjOn p D
  sq : ∀ t ∈ D, w t ^ 2 = |d t|
  image : (volume : Measure ℝ).restrict (p '' D) = volume.restrict I

namespace Chart
variable {I J : Set ℝ} (C : Chart I J)

private def push (f : ℝ → ℂ) : ℝ → ℂ := C.D.indicator fun t => (C.w t : ℂ) * f (C.p t)

private theorem push_add (f g : ℝ → ℂ) : C.push (f + g) = C.push f + C.push g := by
  ext t
  by_cases h : t ∈ C.D <;> simp [push, h, mul_add]

private theorem push_sub (f g : ℝ → ℂ) : C.push (f - g) = C.push f - C.push g := by
  ext t
  by_cases h : t ∈ C.D <;> simp [push, h, mul_sub]

private theorem push_smul (c : ℂ) (f : ℝ → ℂ) : C.push (c • f) = c • C.push f := by
  ext t
  by_cases h : t ∈ C.D <;> simp [push, h, mul_left_comm]

private theorem normSq_push (f : ℝ → ℂ) :
    (fun t => ‖C.push f t‖ ^ 2) = C.D.indicator (fun t => |C.d t| • ‖f (C.p t)‖ ^ 2) := by
  ext t
  by_cases ht : t ∈ C.D
  · simp [push, ht, mul_pow, C.sq t ht, sq_abs]
  · simp [push, ht]

private theorem restrict_eq : ((volume : Measure ℝ).restrict J).restrict C.D =
    volume.restrict C.D := by
  rw [Measure.restrict_restrict C.measD, inter_eq_left.mpr C.sub]

private theorem sq_integrable (f : ℝ → ℂ) (hf : IntegrableOn (fun t => ‖f t‖ ^ 2) I) :
    IntegrableOn (fun t => ‖C.push f t‖ ^ 2) J := by
  have hh := (integrableOn_image_iff_integrableOn_abs_deriv_smul C.measD C.deriv C.inj
    (fun t => ‖f t‖ ^ 2)).mp (by rwa [IntegrableOn, C.image])
  rw [C.normSq_push, IntegrableOn, integrable_indicator_iff C.measD, IntegrableOn, C.restrict_eq]
  exact hh

private theorem sq_int (f : ℝ → ℂ) :
    (∫ t in J, ‖C.push f t‖ ^ 2) = ∫ t in I, ‖f t‖ ^ 2 := by
  rw [C.normSq_push, integral_indicator C.measD, C.restrict_eq, ← C.image,
    integral_image_eq_integral_abs_deriv_smul C.measD C.deriv C.inj]

private theorem push_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict I] g) :
    C.push f =ᵐ[volume.restrict J] C.push g := by
  have hzero : (fun t => ‖(f - g) t‖ ^ 2) =ᵐ[volume.restrict I] 0 := by
    filter_upwards [h] with t ht
    simp [ht]
  have hi : IntegrableOn (fun t => ‖(f - g) t‖ ^ 2) I := (integrable_zero _ _ _).congr hzero.symm
  have hz : (∫ t in J, ‖C.push (f - g) t‖ ^ 2) = 0 := by
    rw [C.sq_int, integral_congr_ae hzero]
    exact integral_zero _ _
  have he := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) (C.sq_integrable _ hi)).mp hz
  rw [C.push_sub] at he
  filter_upwards [he] with t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))

private theorem push_mem (x : L2on I) : MemLp (C.push x) 2 (volume.restrict J) := by
  have hm : Measurable (C.push x) := ((Complex.measurable_ofReal.comp C.measW).mul
    ((Lp.stronglyMeasurable x).measurable.comp C.measP)).indicator C.measD
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    (C.sq_integrable _ ((memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)))

private def pushMap : L2on I →ₗ[ℂ] L2on J where
  toFun x := (C.push_mem x).toLp _
  map_add' x y := by
    apply Lp.ext
    have h := C.push_congr (Lp.coeFn_add x y)
    rw [C.push_add] at h
    exact ((C.push_mem (x + y)).coeFn_toLp.trans h).trans
      (((C.push_mem x).coeFn_toLp.add (C.push_mem y).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c x := by
    apply Lp.ext
    have h := C.push_congr (Lp.coeFn_smul c x)
    rw [C.push_smul] at h
    filter_upwards [(C.push_mem (c • x)).coeFn_toLp, h,
      Lp.coeFn_smul c ((C.push_mem x).toLp _), (C.push_mem x).coeFn_toLp] with t h₁ h₂ h₃ h₄
    change _ = (c • (C.push_mem x).toLp _) t
    rw [h₁, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄]

private theorem lp_sq {K : Set ℝ} (x : L2on K) : ‖x‖ ^ 2 = ∫ t in K, ‖x t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private def iso : L2on I →ₗᵢ[ℂ] L2on J where
  toLinearMap := C.pushMap
  norm_map' x := by
    have he : ‖C.pushMap x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [lp_sq, lp_sq, ← C.sq_int (x : ℝ → ℂ)]
      apply integral_congr_ae
      filter_upwards [(C.push_mem x).coeFn_toLp] with t ht
      rw [show C.pushMap x t = _ from ht]
    nlinarith [norm_nonneg (C.pushMap x), norm_nonneg x]

private theorem rep (x : L2on I) : ⇑(C.iso x) =ᵐ[volume.restrict J] C.push x :=
  (C.push_mem x).coeFn_toLp

end Chart

private def logChart : Chart (Ioc 0 1) (Ioi 0) where
  D := Ioi 0
  measD := measurableSet_Ioi
  sub := Subset.rfl
  p t := Real.exp (-t)
  d t := -Real.exp (-t)
  w t := Real.exp (-t / 2)
  measP := by fun_prop
  measW := by fun_prop
  deriv t _ := by simpa using ((hasDerivAt_id' t).neg.exp.hasDerivWithinAt (s := Ioi 0))
  inj := fun _ _ _ _ h => neg_injective (Real.exp_injective h)
  sq t _ := by
    rw [sq, ← Real.exp_add, abs_neg, abs_of_pos (Real.exp_pos _)]
    congr 1
    ring
  image := by
    have he : (fun t : ℝ => Real.exp (-t)) '' Ioi 0 = Ioo 0 1 := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
      · intro hx
        exact ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx.1 hx.2), by simp [Real.exp_log hx.1]⟩
    rw [he]
    exact restrict_Ioo_eq_restrict_Ioc

def logIsometry : Hilbert →ₗᵢ[ℂ] HalfLine := logChart.iso

theorem logIsometry_apply (x : Hilbert) : logIsometry x = logImage x := by
  have he : ⇑(logImage x) =ᵐ[halfLineMeasure]
      (fun t : ℝ => (Real.exp (-t / 2) : ℂ) * x (Real.exp (-t))) := by
    unfold logImage
    exact MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [logChart.rep x, he, ae_restrict_mem measurableSet_Ioi] with t h₁ h₂ ht
  rw [show logIsometry x t = _ from h₁, h₂]
  exact indicator_of_mem ht _

private def dilChart (b : ℝ) (hb : b ∈ Ioc (0 : ℝ) 1) : Chart (Ioc 0 1) (Ioc 0 1) where
  D := Ioc 0 b
  measD := measurableSet_Ioc
  sub := fun _ ht => ⟨ht.1, ht.2.trans hb.2⟩
  p t := t / b
  d _ := b⁻¹
  w _ := (Real.sqrt b)⁻¹
  measP := by fun_prop
  measW := measurable_const
  deriv t _ := by
    simpa using ((hasDerivAt_id' t).div_const b).hasDerivWithinAt (s := Ioc 0 b)
  inj := fun _ _ _ _ h => (div_left_inj' hb.1.ne').mp h
  sq _ _ := by rw [inv_pow, Real.sq_sqrt hb.1.le, abs_of_pos (inv_pos.mpr hb.1)]
  image := by
    congr 1
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨div_pos ht.1 hb.1, (div_le_one hb.1).mpr ht.2⟩
    · intro hx
      exact ⟨x * b, ⟨mul_pos hx.1 hb.1, by simpa using mul_le_mul_of_nonneg_right hx.2 hb.1.le⟩,
        mul_div_cancel_right₀ _ hb.1.ne'⟩

/-- The physical cutoff dilation, with no normalization built into the operator. -/
def dilation (b : ℝ) (hb : b ∈ Ioc (0 : ℝ) 1) : Hilbert →L[ℂ] Hilbert :=
  (Real.sqrt b : ℂ) • (dilChart b hb).iso.toContinuousLinearMap

theorem norm_dilation (b : ℝ) (hb : b ∈ Ioc (0 : ℝ) 1) (x : Hilbert) :
    ‖dilation b hb x‖ = Real.sqrt b * ‖x‖ := by
  change ‖(Real.sqrt b : ℂ) • (dilChart b hb).iso x‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg b),
    LinearIsometry.norm_map]

theorem dilation_rep (b : ℝ) (hb : b ∈ Ioc (0 : ℝ) 1) (x : Hilbert) {f : ℝ → ℂ}
    (hf : ⇑x =ᵐ[intervalMeasure] f) :
    ⇑(dilation b hb x) =ᵐ[intervalMeasure] fun t => if t ≤ b then f (t / b) else 0 := by
  let D := dilChart b hb
  have hh := (D.rep x).trans (D.push_congr hf)
  change ⇑((Real.sqrt b : ℂ) • D.iso x) =ᵐ[intervalMeasure] _
  filter_upwards [Lp.coeFn_smul (Real.sqrt b : ℂ) (D.iso x), hh, ae_restrict_mem measurableSet_Ioc]
    with t he h ht
  rw [he, Pi.smul_apply, smul_eq_mul, h]
  by_cases htb : t ≤ b <;>
    simp [Chart.push, D, dilChart, ht.1, htb, (Real.sqrt_pos.mpr hb.1).ne']

theorem generator_floor_form (a t : ℝ) :
    realGenerator a t = a * (⌊1 / t⌋ : ℤ) - (⌊a / t⌋ : ℤ) := by
  unfold realGenerator Int.fract
  ring

theorem dilation_generator {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) :
    dilation b hb (generator a) = generator (a * b) - (a : ℂ) • generator b := by
  apply Lp.ext
  filter_upwards [dilation_rep b hb _ (generator_ae a),
    Lp.coeFn_sub (generator (a * b)) ((a : ℂ) • generator b), Lp.coeFn_smul (a : ℂ) (generator b),
    generator_ae (a * b), generator_ae b] with t hd hsub hsm hprod hgen
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm
  rw [hd, hsub, hsm, hprod, hgen, ← generatorFunction_dilation]
  by_cases h : t ≤ b
  · rw [if_pos h]
  · rw [if_neg h, generatorFunction, realGenerator_eq_zero_of_one_lt ha.1.le ha.2.le
      ((one_lt_div hb.1).mpr (lt_of_not_ge h))]
    simp

theorem dilation_mem {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) {x : Hilbert} (hx : x ∈ closedSpace) :
    dilation b hb x ∈ closedSpace := by
  have H : closedSpace ≤ closedSpace.comap (dilation b hb).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro y ⟨a, rfl⟩
      change dilation b hb (generator a.val) ∈ closedSpace
      rw [dilation_generator a.property hb]
      have hab : a.val * b ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos a.property.1 hb.1,
        (by simpa using mul_le_mul_of_nonneg_left hb.2 a.property.1.le : a.val * b ≤ a.val)
          |>.trans_lt a.property.2⟩
      apply closedSpace.sub_mem (generator_mem_closedSpace hab)
      apply closedSpace.smul_mem
      rcases hb.2.lt_or_eq with h | h
      · exact generator_mem_closedSpace ⟨hb.1, h⟩
      · have he : generator 1 = 0 := by
          apply Lp.ext
          filter_upwards [generator_ae 1, Lp.coeFn_zero ℂ 2 intervalMeasure] with t h₁ h₂
          rw [h₁, show (0 : Hilbert) t = 0 from h₂]
          simp [generatorFunction, realGenerator]
        rw [h, he]
        exact closedSpace.zero_mem
    · exact closedSpace_isClosed.preimage (dilation b hb).continuous
  exact H hx

private def shiftChart (u : ℝ) (hu : 0 ≤ u) : Chart (Ioi 0) (Ioi 0) where
  D := Ioi u
  measD := measurableSet_Ioi
  sub := Ioi_subset_Ioi hu
  p t := t - u
  d _ := 1
  w _ := 1
  measP := by fun_prop
  measW := measurable_const
  deriv t _ := ((hasDerivAt_id' t).sub_const _).hasDerivWithinAt
  inj := fun _ _ _ _ h => sub_left_injective h
  sq _ _ := by norm_num
  image := by
    congr 1
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 0 < t - u
      exact sub_pos.mpr ht
    · intro hx
      exact ⟨x + u, lt_add_of_pos_left u hx, add_sub_cancel_right _ _⟩

/-- Right translation by u with zero extension on the missing initial segment. -/
def causalShift (u : ℝ) (hu : 0 ≤ u) : HalfLine →ₗᵢ[ℂ] HalfLine := (shiftChart u hu).iso

theorem causalShift_rep (u : ℝ) (hu : 0 ≤ u) (x : HalfLine) {f : ℝ → ℂ}
    (hf : ⇑x =ᵐ[halfLineMeasure] f) :
    ⇑(causalShift u hu x) =ᵐ[halfLineMeasure] fun t => if u < t then f (t - u) else 0 := by
  let C := shiftChart u hu
  filter_upwards [(C.rep x).trans (C.push_congr hf)] with t ht
  rw [show causalShift u hu x t = _ from ht]
  by_cases h : u < t <;> simp [Chart.push, C, shiftChart, h]

theorem causalShift_zero (x : HalfLine) : causalShift 0 le_rfl x = x := by
  apply Lp.ext
  filter_upwards [causalShift_rep 0 le_rfl x (.refl _ _), ae_restrict_mem measurableSet_Ioi]
    with t he ht
  simpa [show 0 < t from ht] using he

theorem causalShift_add (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (x : HalfLine) :
    causalShift (u + v) (add_nonneg hu hv) x = causalShift u hu (causalShift v hv x) := by
  apply Lp.ext
  filter_upwards [causalShift_rep (u + v) _ x (.refl _ _),
    causalShift_rep u hu _ (causalShift_rep v hv x (.refl _ _))] with t h₁ h₂
  rw [h₁, h₂]
  by_cases h : u + v < t
  · simp [h, show u < t by linarith, show v < t - u by linarith, sub_sub]
  · simp [h, show ¬ v < t - u by linarith]

theorem log_rep (x : Hilbert) {f : ℝ → ℂ} (hf : ⇑x =ᵐ[intervalMeasure] f) :
    ⇑(logIsometry x) =ᵐ[halfLineMeasure] fun t => (Real.exp (-t / 2) : ℂ) * f (Real.exp (-t)) := by
  filter_upwards [(logChart.rep x).trans (logChart.push_congr hf),
    ae_restrict_mem measurableSet_Ioi]
    with t he ht
  exact he.trans (indicator_of_mem ht _)

theorem log_dilation (b : ℝ) (hb : b ∈ Ioc (0 : ℝ) 1) (x : Hilbert) :
    logImage (dilation b hb x) = (Real.sqrt b : ℂ) •
      causalShift (-Real.log b) (neg_nonneg.mpr (Real.log_nonpos hb.1.le hb.2)) (logImage x) := by
  let u := -Real.log b
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hb.1.le hb.2)
  have hb' : Real.exp (-u) = b := by simp [u, Real.exp_log hb.1]
  have hs : Real.exp (-u / 2) = Real.sqrt b := by
    have : Real.exp (-u / 2) ^ 2 = b := by
      rw [sq, ← Real.exp_add, show -u / 2 + -u / 2 = -u by ring, hb']
    nlinarith [Real.sq_sqrt hb.1.le, Real.sqrt_nonneg b, Real.exp_pos (-u / 2)]
  simp only [← logIsometry_apply]
  change logIsometry _ = _ • causalShift u hu (logIsometry x)
  apply Lp.ext
  filter_upwards [log_rep _ (dilation_rep b hb x (.refl _ _)),
    Lp.coeFn_smul (Real.sqrt b : ℂ) (causalShift u hu (logIsometry x)),
    causalShift_rep u hu _ (log_rep x (.refl _ _)),
      (Set.countable_singleton u).ae_notMem halfLineMeasure]
    with t h₁ h₂ h₃ hne
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃]
  change t ≠ u at hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : b < Real.exp (-t) := hb' ▸ Real.exp_lt_exp.mpr (neg_lt_neg h)
    simp [hh.not_ge, h.not_gt]
  · have hh : Real.exp (-t) ≤ b := hb' ▸ (Real.exp_lt_exp.mpr (neg_lt_neg h)).le
    rw [if_pos hh, if_pos h]
    have he : Real.exp (-(t - u)) = Real.exp (-t) / b := by
      rw [show -(t - u) = -t - -u by ring, Real.exp_sub, hb']
    have hw : Real.exp (-t / 2) = Real.sqrt b * Real.exp (-(t - u) / 2) := by
      rw [← hs, ← Real.exp_add]
      congr 1
      ring
    rw [he, hw, Complex.ofReal_mul, mul_assoc]

def nymanImage : Submodule ℂ HalfLine := closedSpace.map logIsometry.toLinearMap

theorem mem_nymanImage (v : HalfLine) : v ∈ nymanImage ↔ ∃ x ∈ closedSpace, logImage x = v := by
  change (∃ x ∈ closedSpace, logIsometry x = v) ↔ _
  simp only [logIsometry_apply]

theorem nymanImage_closed : IsClosed (nymanImage : Set HalfLine) :=
  logIsometry.isometry.isClosedEmbedding.isClosedMap _ closedSpace_isClosed

theorem causalShift_mem_nymanImage (u : ℝ) (hu : 0 ≤ u) {v : HalfLine} (hv : v ∈ nymanImage) :
    causalShift u hu v ∈ nymanImage := by
  obtain ⟨x, hx, rfl⟩ := (mem_nymanImage v).mp hv
  let b := Real.exp (-u)
  have hb : b ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩
  have hmem := (mem_nymanImage _).mpr ⟨_, dilation_mem hb hx, rfl⟩
  rw [log_dilation b hb x] at hmem
  simp only [show -Real.log b = u by simp [b]] at hmem
  have hn : (Real.sqrt b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb.1).ne'
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using
    nymanImage.smul_mem (Real.sqrt b : ℂ)⁻¹ hmem

/-! ## The physical Mellin symbol, with its removable point -/

private theorem halfplane_connected (b : ℝ) : IsPreconnected {s : ℂ | b < s.re} :=
  ((convex_Ioi b).linear_preimage Complex.reCLM.toLinearMap).isPreconnected

private theorem numerator_analytic {a : ℝ} (ha : 0 < a) (s : ℂ) :
    AnalyticAt ℂ (nymanNumerator a) s := by
  unfold nymanNumerator
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]
  exact analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).cexp)

private theorem numerator_deriv {a : ℝ} (ha : 0 < a) :
    HasDerivAt (nymanNumerator a) (-(a : ℂ) * Real.log a) 1 := by
  unfold nymanNumerator
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]
  have h := (((hasDerivAt_id' (1 : ℂ)).const_mul (Complex.log (a : ℂ))).cexp).const_sub (a : ℂ)
  simpa only [mul_one, Complex.exp_log (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.ofReal_log ha.le, neg_mul] using h

theorem intervalMellin_analytic {s : ℂ} (hs : 1 / 2 < s.re) (x : Hilbert) :
    AnalyticAt ℂ (intervalMellin x) s := by
  have hp : 0 < (s - 1 / 2).re := by simpa using sub_pos.mpr hs
  have he : intervalMellin x = laplaceTransform (logImage x) ∘ (fun t : ℂ => t - 1 / 2) := by
    funext t
    simp [logImage_laplace]
  rw [he]
  have h : AnalyticAt ℂ (laplaceTransform (logImage x)) (s - 1 / 2) := laplace_analytic _ ⟨_, hp⟩
  exact h.comp (f := fun t : ℂ => t - 1 / 2) (analyticAt_id.sub analyticAt_const)

private theorem generator_strip {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s.re < 1) :
    intervalMellin (generator a) s = nymanMellinSymbol a s := by
  rw [← generator_interval_mellin ha hs hs1, intervalMellin]
  apply integral_congr_ae
  filter_upwards [generator_ae a] with t ht
  rw [ht]

private theorem generator_strip_germ {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s.re < 1) :
    intervalMellin (generator a) =ᶠ[𝓝 s] nymanMellinSymbol a := by
  filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds hs hs1)] with z hz
  exact generator_strip ha hz.1 hz.2

private theorem ne_zero_pos_re {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  rintro rfl
  simp at hs

/-- The physical integral is analytic across every finite boundary point. -/
theorem generator_mellin_analytic {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {s : ℂ}
    (hs : 0 < s.re) : AnalyticAt ℂ (intervalMellin (generator a)) s := by
  by_cases h : s.re < 1
  · have hs1 : s ≠ 1 := by rintro rfl; simp at h
    have hsym : AnalyticAt ℂ (nymanMellinSymbol a) s :=
      ((numerator_analytic ha.1 s).div analyticAt_id (ne_zero_pos_re hs)).mul
        (analyticAt_riemannZeta hs1)
    exact hsym.congr (generator_strip_germ ha hs h).symm
  · exact intervalMellin_analytic (by linarith) _

/-- The analytic identity after multiplication by s-1, valid through the pole. -/
theorem generator_mellin_cleared {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {s : ℂ} (hs : 0 < s.re) :
    (s - 1) * intervalMellin (generator a) s = nymanNumerator a s * regularZetaRatio s := by
  let H := {s : ℂ | 0 < s.re}
  have h₁ : AnalyticOnNhd ℂ (fun s => (s - 1) * intervalMellin (generator a) s) H :=
    fun z hz => (analyticAt_id.sub analyticAt_const).mul (generator_mellin_analytic ha hz)
  have h₂ : AnalyticOnNhd ℂ (fun s => nymanNumerator a s * regularZetaRatio s) H :=
    fun z hz => (numerator_analytic ha.1 z).mul (analyticAt_regularZetaRatio (ne_zero_pos_re hz))
  have he : (fun s => (s - 1) * intervalMellin (generator a) s) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun s => nymanNumerator a s * regularZetaRatio s) := by
    have hh : (1 / 2 : ℂ).re ∈ Ioo (0 : ℝ) 1 := by norm_num
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds hh.1 hh.2)]
      with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simpa using hz.2
    rw [regularZetaRatio_eq hz.1 hz1, generator_strip ha hz.1 hz.2, nymanMellinSymbol]
    ring
  exact h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (halfplane_connected 0)
    (show (1 / 2 : ℂ) ∈ H by norm_num [H]) he hs

theorem generator_mellin_ne_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    intervalMellin (generator a) s = nymanMellinSymbol a s := by
  have he := generator_mellin_cleared ha hs
  rw [regularZetaRatio_eq hs hs1] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs1)
  rw [he, nymanMellinSymbol]
  ring

theorem generator_mellin_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    intervalMellin (generator a) 1 = -(a : ℂ) * Real.log a := by
  have he : (fun s => (s - 1) * intervalMellin (generator a) s) =ᶠ[𝓝 (1 : ℂ)]
      (fun s => nymanNumerator a s * regularZetaRatio s) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (Ioi_mem_nhds (by norm_num : 0 < (1 : ℂ).re))] with s hs
    exact generator_mellin_cleared ha hs
  have hl := ((hasDerivAt_id' (1 : ℂ)).sub_const 1).mul
    (generator_mellin_analytic ha (s := 1) (by norm_num)).differentiableAt.hasDerivAt
  have hr := (numerator_deriv ha.1).mul
    (analyticAt_regularZetaRatio one_ne_zero).differentiableAt.hasDerivAt
  have eq := hl.unique (hr.congr_of_eventuallyEq he)
  simpa [nymanNumerator] using eq

theorem generator_mellin_one_ne_zero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    intervalMellin (generator a) 1 ≠ 0 := by
  rw [generator_mellin_one ha]
  exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha.1.ne'))
    (Complex.ofReal_ne_zero.mpr (Real.log_neg ha.1 ha.2).ne)

theorem generator_mellin_order_finite {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {s : ℂ}
    (hs : 0 < s.re) : analyticOrderAt (intervalMellin (generator a)) s ≠ ⊤ := by
  have h : AnalyticOnNhd ℂ (intervalMellin (generator a)) {s : ℂ | 0 < s.re} :=
    fun _ hz => generator_mellin_analytic ha hz
  have h1 : 0 < (1 : ℂ).re := by norm_num
  apply h.analyticOrderAt_ne_top_of_isPreconnected (halfplane_connected 0) h1 hs
  rw [(h 1 h1).analyticOrderAt_eq_zero.mpr (generator_mellin_one_ne_zero ha)]
  simp

theorem generator_mellin_order_strip {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s.re < 1) :
    analyticOrderAt (intervalMellin (generator a)) s = analyticOrderAt riemannZeta s :=
  (analyticOrderAt_congr (generator_strip_germ ha hs hs1)).trans
    (symbol_order_left_of_one ha.1 ha.2 hs1 (ne_zero_pos_re hs))

/-- On Re s ≥ 1 at least one physical generator is nonzero, even on the
line carrying the extra lattice of zeros of a fixed numerator. -/
theorem exists_generator_nonzero_right {s : ℂ} (hs : 1 ≤ s.re) :
    ∃ a ∈ Ioo (0 : ℝ) 1, intervalMellin (generator a) s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s
    have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    exact ⟨_, ha, generator_mellin_one_ne_zero ha⟩
  · obtain ⟨a, h₀, h₁, h⟩ := exists_nymanNumerator_ne_zero hs1
    refine ⟨a, ⟨h₀, h₁⟩, ?_⟩
    have hpos := zero_lt_one.trans_le hs
    rw [generator_mellin_ne_one ⟨h₀, h₁⟩ hpos hs1, nymanMellinSymbol]
    exact mul_ne_zero (div_ne_zero h (ne_zero_pos_re hpos)) (riemannZeta_ne_zero_of_one_le_re hs)

theorem common_orders {s : ℂ} (hs : 1 / 2 < s.re) :
    IsLeast ((fun x : Hilbert => analyticOrderAt (intervalMellin x) s) ''
      (closedSpace : Set Hilbert))
      (if s.re < 1 then analyticOrderAt riemannZeta s else 0) := by
  split_ifs with h
  · exact isLeast_closedSpace_mellin_orders hs h
  · obtain ⟨a, ha, hv⟩ := exists_generator_nonzero_right (le_of_not_gt h)
    exact ⟨⟨generator a, generator_mem_closedSpace ha,
      (intervalMellin_analytic hs _).analyticOrderAt_eq_zero.mpr hv⟩,
      fun _ _ => zero_le⟩

theorem laplace_order_logImage (x : Hilbert) (z : ℂ) :
    analyticOrderAt (laplaceTransform (logImage x)) z =
      analyticOrderAt (intervalMellin x) (z + 1 / 2) := by
  let g := fun z : ℂ => z + 1 / 2
  have ha : AnalyticAt ℂ g z := analyticAt_id.add analyticAt_const
  have hn : deriv g z ≠ 0 := by rw [((hasDerivAt_id' z).add_const (1 / 2)).deriv]; exact one_ne_zero
  rw [show laplaceTransform (logImage x) = intervalMellin x ∘ g from funext (logImage_laplace x),
    analyticOrderAt_comp_of_deriv_ne_zero ha hn]

private theorem mem_right_half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num

theorem zeroMult_eq_analyticOrder (ρ : RightZero) :
    (Zeta23.zeroMult ρ : ℕ∞) = analyticOrderAt riemannZeta ρ := by
  have h := generator_mellin_order_finite mem_right_half ρ.property.1.2.1
  rw [generator_mellin_order_strip mem_right_half ρ.property.1.2.1 ρ.property.1.2.2] at h
  change ((analyticOrderAt riemannZeta ρ).toNat : ℕ∞) = _
  exact ENat.natCast_toNat h

private theorem count_le_prefix {F : ℕ → Finset RightZero} {ρ : RightZero} (n : ℕ) (h : ρ ∈ F n) :
    Zeta23.zeroMult ρ ≤ (zeroPrefix F n).count (zeroParameter ρ) := by
  classical
  have aux (l : List RightZero) (hl : ρ ∈ l) :
      Zeta23.zeroMult ρ ≤ (zeroList l).count (zeroParameter ρ) := by
    induction l with
    | nil => simp at hl
    | cons r l ih =>
      change _ ≤ (List.replicate _ _ ++ zeroList l).count _
      rw [List.count_append]
      rcases List.mem_cons.mp hl with rfl | hl
      · simp
      · exact (ih hl).trans (Nat.le_add_left _ _)
  induction n with
  | zero => exact aux _ (Finset.mem_toList.mpr h)
  | succ n ih =>
    rw [zeroPrefix, List.count_append]
    by_cases hn : ρ ∈ F n
    · exact (ih hn).trans (Nat.le_add_right _ _)
    · exact (aux _ (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨h, hn⟩))).trans
        (Nat.le_add_left _ _)

theorem order_of_mem_intersection {F : ℕ → Finset RightZero} (hex : Tendsto F atTop atTop)
    {v : HalfLine} (hv : v ∈ intersectionRange F) (ρ : RightZero) :
    analyticOrderAt riemannZeta ρ ≤ analyticOrderAt (laplaceTransform v) (zeroParameter ρ).val := by
  classical
  obtain ⟨n, hn⟩ := (hex.eventually (eventually_ge_atTop ({ρ} : Finset RightZero))).exists
  have h := count_le_prefix n (hn (Finset.mem_singleton_self ρ))
  rw [← zeroMult_eq_analyticOrder]
  refine le_trans (show (Zeta23.zeroMult ρ : ℕ∞) ≤ ((zeroPrefix F n).count (zeroParameter ρ) : ℕ∞)
    by exact_mod_cast h) ?_
  exact (mem_productRange_iff_order _ _).mp ((Submodule.mem_iInf _).mp hv n) _

/-- For each interior parameter, a Nyman generator has order no larger
than the order forced by membership in an exhaustive tower. -/
theorem generator_order_le_of_mem_intersection {F : ℕ → Finset RightZero}
    (hex : Tendsto F atTop atTop)
    {v : HalfLine} (hv : v ∈ intersectionRange F) (z : RightParameter) :
    ∃ a ∈ Ioo (0 : ℝ) 1, analyticOrderAt (laplaceTransform (logImage (generator a))) z.val ≤
      analyticOrderAt (laplaceTransform v) z.val := by
  let s := z.val + 1 / 2
  have hs : 1 / 2 < s.re := by simp [s, z.property]
  have hpos : 0 < s.re := by linarith
  by_cases h : s.re < 1
  · refine ⟨_, mem_right_half, ?_⟩
    rw [laplace_order_logImage, generator_mellin_order_strip mem_right_half hpos h]
    by_cases hz : riemannZeta s = 0
    · let ρ : RightZero := ⟨s, ⟨hz, hpos, h⟩, hs⟩
      simpa [ρ, zeroParameter, s] using order_of_mem_intersection hex hv ρ
    · have h1 : s ≠ 1 := by intro he; simp [he] at h
      rw [(analyticAt_riemannZeta h1).analyticOrderAt_eq_zero.mpr hz]
      exact zero_le
  · obtain ⟨a, ha, hne⟩ := exists_generator_nonzero_right (le_of_not_gt h)
    refine ⟨a, ha, ?_⟩
    rw [laplace_order_logImage, (intervalMellin_analytic hs _).analyticOrderAt_eq_zero.mpr hne]
    exact zero_le

/-! ## Causal shifts and total Laplace kernels -/

open scoped FourierTransform SchwartzMap

/-- Laplace evaluation vector at an interior half-plane point. -/
def evaluationVector (z : RightParameter) : HalfLine := (laplace_mem z).toLp _

private theorem wave_rep (z : RightParameter) : ⇑(evaluationVector z) =ᵐ[halfLineMeasure]
    fun t : ℝ => conj (Complex.exp (-(z.val * t))) := (laplace_mem z).coeFn_toLp

/-- Pairing against the evaluation vector gives the Laplace transform. -/
theorem inner_evaluationVector (z : RightParameter) (x : HalfLine) :
    inner ℂ (evaluationVector z) x = laplaceTransform x z.val := (laplaceTransform_eq_eval x z).symm

private theorem lap_integrable (x : HalfLine) (z : RightParameter) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(z.val * t)) * x t) (Ioi 0) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (evaluationVector z) x).congr
  filter_upwards [wave_rep z] with t ht
  simp [ht, RCLike.inner_apply, mul_comm]

/-- The Cauchy kernel is the Laplace transform of an evaluation vector. -/
theorem laplace_evaluationVector (z p : RightParameter) :
    laplaceTransform (evaluationVector p) z.val = (z.val + conj p.val)⁻¹ := by
  have hneg : (-(z.val + conj p.val)).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.conj_re]
    linarith [z.property, p.property]
  have h : laplaceTransform (evaluationVector p) z.val =
      ∫ t : ℝ in Ioi 0, Complex.exp (-(z.val + conj p.val) * t) := by
    apply integral_congr_ae
    filter_upwards [wave_rep p] with t ht
    rw [ht, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_neg, map_mul, Complex.conj_ofReal]
    congr 1
    ring
  rw [h, integral_exp_mul_complex_Ioi hneg]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

private theorem wave_nonzero (p : RightParameter) : evaluationVector p ≠ 0 := by
  have h : p.val + conj p.val ≠ 0 := by
    apply ne_zero_pos_re
    simpa using add_pos p.property p.property
  have he := laplace_evaluationVector p p
  intro h0
  rw [← inner_evaluationVector, h0, inner_zero_right] at he
  exact inv_ne_zero h he.symm

private theorem sub_integral (f : ℝ → ℂ) (u : ℝ) (hu : 0 ≤ u) :
    (∫ t in Ioi u, f (t - u)) = ∫ t in Ioi 0, f t := by
  let C := shiftChart u hu
  have h := integral_image_eq_integral_abs_deriv_smul C.measD C.deriv C.inj f
  rw [C.image] at h
  simpa [C, shiftChart] using h.symm

theorem laplace_shift (x : HalfLine) (z : ℂ) (u : ℝ) (hu : 0 ≤ u) :
    laplaceTransform (causalShift u hu x) z = Complex.exp (-(z * u)) * laplaceTransform x z := by
  let f : ℝ → ℂ := fun t => Complex.exp (-(z * t)) * x t
  have h : laplaceTransform (causalShift u hu x) z = ∫ t in Ioi 0,
      (Ioi u).indicator (fun t : ℝ => Complex.exp (-(z * u)) * f (t - u)) t := by
    apply integral_congr_ae
    filter_upwards [causalShift_rep u hu x (.refl _ _)] with t ht
    rw [ht]
    by_cases h : u < t
    · rw [indicator_of_mem (show t ∈ Ioi u from h), if_pos h]
      simp only [f, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_sub]
      congr 2
      ring
    · simp [h]
  rw [h, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hu), integral_const_mul, sub_integral f u hu]
  rfl

private theorem tail_zero {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    (h : ∀ u : ℝ, 0 ≤ u → (∫ t in Ioi u, f t) = 0) : ∀ᵐ t ∂halfLineMeasure, f t = 0 := by
  let g := (Ioi (0 : ℝ)).indicator f
  have hi : Integrable g := hf.integrable_indicator measurableSet_Ioi
  have he (t : ℝ) (ht : 0 < t) : (∫ u in 0..t, g u) = 0 := by
    rw [intervalIntegral.integral_of_le ht.le]
    have he := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := t))
      measurableSet_Ioi (hf.mono_set (fun _ hx => hx.1)) (hf.mono_set (Ioi_subset_Ioi ht.le))
    rw [Ioc_union_Ioi_eq_Ioi ht.le, h 0 le_rfl, h t ht.le, add_zero] at he
    rw [← setIntegral_congr_fun measurableSet_Ioc (show EqOn f g (Ioc 0 t) from
      fun _ hx => (indicator_of_mem (show _ ∈ Ioi (0 : ℝ) from hx.1) f).symm), ← he]
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable)] with t ht hd
  have hloc : (fun t => ∫ u in 0..t, g u) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact he u hu
  simpa [g, ht] using (hd 0).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hloc)

private abbrev orbit (v : HalfLine) (u : NNReal) := causalShift u u.property v

private theorem orbit_total (p : RightParameter) (x : HalfLine)
    (h : ∀ u, inner ℂ (orbit (evaluationVector p) u) x = 0) : x = 0 := by
  let f := fun t : ℝ => Complex.exp (-(p.val * t)) * x t
  have he (u : ℝ) (hu : 0 ≤ u) :
      inner ℂ (orbit (evaluationVector p) ⟨u, hu⟩) x = Complex.exp (p.val * u) * ∫ t in Ioi u, f t := by
    rw [L2.inner_def, ← integral_const_mul]
    have hr := (shiftChart u hu).restrict_eq
    change halfLineMeasure.restrict (Ioi u) = volume.restrict (Ioi u) at hr
    rw [← hr, ← integral_indicator (μ := halfLineMeasure) (s := Ioi u) measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [causalShift_rep u hu _ (wave_rep p)] with t ht
    rw [show orbit (evaluationVector p) ⟨u, hu⟩ t = _ from ht]
    by_cases h : u < t
    · rw [indicator_of_mem (show t ∈ Ioi u from h), if_pos h]
      simp only [RCLike.inner_apply, RCLike.conj_conj, f, ← mul_assoc, ← Complex.exp_add]
      rw [mul_comm (x t)]
      congr 2
      push_cast
      ring
    · simp [h]
  have hh := tail_zero (lap_integrable x p) (fun u hu =>
    (mul_eq_zero.mp ((he u hu).symm.trans (h _))).resolve_left (Complex.exp_ne_zero _))
  apply Lp.ext
  filter_upwards [hh, Lp.coeFn_zero ℂ 2 halfLineMeasure] with t ht h0
  exact ((mul_eq_zero.mp ht).resolve_left (Complex.exp_ne_zero _)).trans h0.symm

private theorem fourier_total {f : ℝ → ℂ} (hf : Integrable f) (h : ∀ t, 𝓕 f t = 0) :
    ∀ᵐ t, f t = 0 := by
  have hh (g : 𝓢(ℝ, ℂ)) : (∫ t, f t * g t) = 0 := by
    have he := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf
        (𝓕⁻ g).integrable
    let G : 𝓢(ℝ, ℂ) := 𝓕⁻ g
    have eq : (∫ t, 𝓕 f t * G t) = ∫ t, f t * 𝓕 (G : ℝ → ℂ) t := by
      simpa using! he
    simp only [h, zero_mul, integral_zero, ← SchwartzMap.fourier_coe, G,
      FourierTransform.fourier_fourierInv_eq] at eq
    exact eq.symm
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hgc
  let G := fun t => (g t : ℂ)
  have hc : HasCompactSupport G := hgc.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) G := Complex.ofRealCLM.contDiff.comp hg
  simpa [G, Complex.real_smul, mul_comm] using hh (hc.toSchwartzMap hd)

theorem laplace_total (x : HalfLine) (h : ∀ z : RightParameter, laplaceTransform x z.val = 0) :
    x = 0 := by
  let f := (Ioi (0 : ℝ)).indicator fun t : ℝ => Complex.exp (-((1 : ℂ) * t)) * x t
  have hi : Integrable f :=
    (lap_integrable x ⟨1, by norm_num⟩).integrable_indicator measurableSet_Ioi
  have hf (w : ℝ) : 𝓕 f w = 0 := by
    let z : ℂ := 1 + (2 * Real.pi * w : ℝ) * Complex.I
    have hp : 0 < z.re := by simp [z]
    rw [Real.fourier_real_eq_integral_exp_smul, ← h ⟨z, hp⟩]
    unfold laplaceTransform halfLineMeasure
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact .of_forall fun t => by
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp only [f, indicator_of_mem ht, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, z]
        congr 2
        push_cast
        ring
      · simp [f, ht]
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae (fourier_total hi hf), ae_restrict_mem measurableSet_Ioi,
    Lp.coeFn_zero ℂ 2 halfLineMeasure] with t ht hm h0
  rw [show f t = _ from indicator_of_mem hm _] at ht
  exact ((mul_eq_zero.mp ht).resolve_left (Complex.exp_ne_zero _)).trans h0.symm

private theorem lap_ext {x y : HalfLine} (h : ∀ z : RightParameter,
    laplaceTransform x z.val = laplaceTransform y z.val) : x = y := by
  apply sub_eq_zero.mp
  apply laplace_total
  intro z
  rw [← inner_evaluationVector, inner_sub_right, inner_evaluationVector, inner_evaluationVector, h, sub_self]

/-! ## Scalar Beurling--Lax in the time domain

The positive translates of a projected evaluation kernel have the same
Gram matrix (after scaling) as the translates of the original kernel.
A second orthogonal invariant summand is impossible because the two
isometric Laplace multipliers commute.
-/

private abbrev lin (v : HalfLine) := Finsupp.linearCombination ℂ (orbit v)

private theorem lin_dense (p : RightParameter) : DenseRange (lin (evaluationVector p)) := by
  let K := (lin (evaluationVector p)).range
  have hk : Kᗮ = ⊥ := by
    apply bot_unique
    intro x hx
    change x = 0
    apply orbit_total p
    intro u
    apply hx
    exact ⟨Finsupp.single u 1, by simp [lin]⟩
  have hh : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hk, Submodule.bot_orthogonal_eq_top]
  intro x
  change x ∈ K.topologicalClosure
  rw [hh]
  exact Submodule.mem_top

private theorem gram_norm {x y : HalfLine}
    (h : ∀ u v, inner ℂ (orbit x u) (orbit x v) = inner ℂ (orbit y u) (orbit y v))
    (b : NNReal →₀ ℂ) : ‖lin x b‖ = ‖lin y b‖ := by
  classical
  have he : inner ℂ (lin x b) (lin x b) = inner ℂ (lin y b) (lin y b) := by
    simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  have hh : ‖lin x b‖ ^ 2 = ‖lin y b‖ ^ 2 := by exact_mod_cast he
  nlinarith [norm_nonneg (lin x b), norm_nonneg (lin y b)]

private theorem orbit_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : RightParameter)
    (A B : HalfLine →L[ℂ] E) (h : ∀ u, A (orbit (evaluationVector p) u) = B (orbit (evaluationVector p) u)) :
    A = B := by
  have hd := lin_dense p
  change Dense (↑(lin (evaluationVector p)).range : Set HalfLine) at hd
  rw [Finsupp.range_linearCombination] at hd
  exact ContinuousLinearMap.ext_on hd (by rintro _ ⟨u, rfl⟩; exact h u)

private theorem gram_iso (p : RightParameter) (v : HalfLine)
    (h : ∀ u w, inner ℂ (orbit v u) (orbit v w) = inner ℂ (orbit (evaluationVector p) u) (orbit (evaluationVector p) w)) :
    ∃ T : HalfLine →ₗᵢ[ℂ] HalfLine, ∀ u, T (orbit (evaluationVector p) u) = orbit v u := by
  let A := (lin v).extendOfNorm (lin (evaluationVector p))
  have he (b) : A (lin (evaluationVector p) b) = lin v b := LinearMap.extendOfNorm_eq (lin_dense p)
    ⟨1, fun b => by rw [one_mul, gram_norm h b]⟩ b
  let T : HalfLine →ₗᵢ[ℂ] HalfLine := { A.toLinearMap with
    norm_map' := fun x => (lin_dense p).induction_on (p := fun x => ‖A x‖ = ‖x‖) x
      (isClosed_eq A.continuous.norm continuous_norm) (fun b => by rw [he, gram_norm h b]) }
  refine ⟨T, fun u => ?_⟩
  change A _ = _
  simpa [lin] using he (Finsupp.single u 1)

private theorem orbit_add (v : HalfLine) (u w : NNReal) :
    orbit v (u + w) = orbit (orbit v w) u := causalShift_add _ _ _ _ _

private theorem orbit_inner (x y : HalfLine) (u w : NNReal) (h : u ≤ w) :
    inner ℂ (orbit x u) (orbit y w) = inner ℂ x (orbit y (w - u)) := by
  have he := orbit_add y u (w - u)
  rw [add_tsub_cancel_of_le h] at he
  rw [he]
  exact (causalShift u u.property).inner_map_map _ _

def ShiftInvariant (M : Submodule ℂ HalfLine) : Prop :=
  ∀ (u : ℝ) (hu : 0 ≤ u) (x : HalfLine), x ∈ M → causalShift u hu x ∈ M

private theorem proj_shift (M : Submodule ℂ HalfLine) [M.HasOrthogonalProjection]
    (hi : ShiftInvariant M) (p : RightParameter) {x : HalfLine} (hx : x ∈ M) (u : NNReal) :
    inner ℂ (M.starProjection (evaluationVector p)) (orbit x u) =
      Complex.exp (-(p.val * (u : ℝ))) * inner ℂ (M.starProjection (evaluationVector p)) x := by
  have eq (y : HalfLine) (hy : y ∈ M) : inner ℂ (M.starProjection (evaluationVector p)) y =
      laplaceTransform y p.val := by
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hy, inner_evaluationVector]
  rw [eq _ (hi _ _ x hx), eq x hx]
  exact laplace_shift _ _ _ _

/-- An isometric scalar multiplier in the Laplace realization. -/
structure Multiplier where
  op : HalfLine →ₗᵢ[ℂ] HalfLine
  symbol : ℂ → ℂ
  analytic : ∀ z : RightParameter, AnalyticAt ℂ symbol z.val
  eval : ∀ x (z : RightParameter), laplaceTransform (op x) z.val = symbol z.val *
    laplaceTransform x z.val

private theorem op_shift (T : Multiplier) (u : ℝ) (hu : 0 ≤ u) (x : HalfLine) :
    T.op (causalShift u hu x) = causalShift u hu (T.op x) := by
  apply lap_ext
  intro z
  rw [T.eval, laplace_shift, laplace_shift, T.eval]
  ring

private theorem mult_comm (T Q : Multiplier) (x : HalfLine) : T.op (Q.op x) = Q.op (T.op x) := by
  apply lap_ext
  intro z
  rw [T.eval, Q.eval, Q.eval, T.eval]
  ring

private theorem model_of_orbit (T : HalfLine →ₗᵢ[ℂ] HalfLine) (p : RightParameter) (v : HalfLine)
    (ht : ∀ u, T (orbit (evaluationVector p) u) = orbit v u) : ∃ Q : Multiplier, Q.op = T := by
  let f := fun z : ℂ => (z + conj p.val) * laplaceTransform v z
  refine ⟨⟨T, f, fun z => (analyticAt_id.add analyticAt_const).mul (laplace_analytic v z), ?_⟩, rfl⟩
  intro x z
  have hn : z.val + conj p.val ≠ 0 :=
    ne_zero_pos_re (by simpa using add_pos z.property p.property)
  have he := orbit_ext p ((laplaceEval z).comp T.toContinuousLinearMap) (f z.val • laplaceEval z)
    (by
      intro u
      change laplaceEval z (T _) = f z.val * laplaceEval z _
      rw [ht, ← laplaceTransform_eq_eval, ← laplaceTransform_eq_eval,
        laplace_shift, laplace_shift, laplace_evaluationVector]
      dsimp [f]
      field_simp)
  simp only [laplaceTransform_eq_eval]
  exact DFunLike.congr_fun he x

private theorem cyclic_multiplier (M : Submodule ℂ HalfLine) (hc : IsClosed (M : Set HalfLine))
    (hi : ShiftInvariant M) (hM : ∃ x ∈ M, x ≠ 0) :
    ∃ Q : Multiplier, Q.op.toLinearMap.range ≤ M ∧
      ShiftInvariant (M ⊓ Q.op.toLinearMap.rangeᗮ) := by
  let : CompleteSpace M := hc.completeSpace_coe
  obtain ⟨x, hx, hne⟩ := hM
  have hex : ∃ p : RightParameter, laplaceTransform x p.val ≠ 0 := by
    by_contra! hh
    exact hne (laplace_total x hh)
  obtain ⟨p, hp⟩ := hex
  let k := M.starProjection (evaluationVector p)
  have hk : k ∈ M := M.starProjection_apply_mem _
  have hkn : k ≠ 0 := by
    intro he
    apply hp
    rw [← inner_evaluationVector, ← Submodule.starProjection_eq_self_iff.mpr hx,
      ← M.inner_starProjection_left_eq_right,
        show M.starProjection (evaluationVector p) = 0 from he, inner_zero_left]
  let c := (‖evaluationVector p‖ / ‖k‖ : ℝ)
  let v := (c : ℂ) • k
  have hv : v ∈ M := M.smul_mem _ hk
  have hnorm : ‖v‖ = ‖evaluationVector p‖ := by
    rw [show v = (c : ℂ) • k from rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hkn)
  have hproj (y : HalfLine) (hy : y ∈ M) (u : NNReal) :
      inner ℂ v (orbit y u) = Complex.exp (-(p.val * (u : ℝ))) * inner ℂ v y := by
    dsimp only [v, k]
    rw [inner_smul_left, inner_smul_left, proj_shift M hi p hy]
    ring
  have gram (u w : NNReal) : inner ℂ (orbit v u) (orbit v w) =
      inner ℂ (orbit (evaluationVector p) u) (orbit (evaluationVector p) w) := by
    wlog h : u ≤ w generalizing u w
    · rw [← inner_conj_symm, this w u (le_of_not_ge h), inner_conj_symm]
    rw [orbit_inner v v u w h, orbit_inner _ _ u w h, hproj v hv,
      inner_evaluationVector, laplace_shift, ← inner_evaluationVector, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hnorm]
  obtain ⟨T, ht⟩ := gram_iso p v gram
  obtain ⟨Q, rfl⟩ := model_of_orbit T p v ht
  have qle : Q.op.toLinearMap.range ≤ M := by
    rintro _ ⟨y, rfl⟩
    refine (lin_dense p).induction_on (p := fun y => Q.op y ∈ M) y
      (hc.preimage Q.op.continuous) ?_
    intro b
    classical
    simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, ht]
    exact M.sum_mem fun u _ => M.smul_mem _ (hi _ _ v hv)
  refine ⟨Q, qle, ?_⟩
  intro t ht₀ y hy
  obtain ⟨hy, ho⟩ := hy
  let w : NNReal := ⟨t, ht₀⟩
  have hv0 (u) : inner ℂ (orbit v u) y = 0 := ho _ ⟨_, ht u⟩
  have hvy : inner ℂ v y = 0 := by simpa [orbit, causalShift_zero] using hv0 0
  have hh (u : NNReal) : inner ℂ (orbit v u) (orbit y w) = 0 := by
    rcases le_total u w with h | h
    · rw [orbit_inner v y u w h, hproj y hy, hvy, mul_zero]
    · rw [← inner_conj_symm, orbit_inner y v w u h, inner_conj_symm, hv0]
  refine ⟨hi _ _ y hy, ?_⟩
  rintro _ ⟨a, rfl⟩
  have he := orbit_ext p ((innerSL ℂ (orbit y w)).comp Q.op.toContinuousLinearMap) 0 (by
    intro u
    change inner ℂ _ (Q.op _) = 0
    rw [ht, ← inner_conj_symm, hh, map_zero])
  rw [← inner_conj_symm, show inner ℂ (causalShift t ht₀ y) (Q.op.toLinearMap a) = 0
    from DFunLike.congr_fun he a, map_zero]

theorem beurling_lax (M : Submodule ℂ HalfLine) (hc : IsClosed (M : Set HalfLine))
    (hi : ShiftInvariant M) (hM : ∃ x ∈ M, x ≠ 0) :
    ∃ Q : Multiplier, Q.op.toLinearMap.range = M := by
  obtain ⟨Q, hq, hi'⟩ := cyclic_multiplier M hc hi hM
  let K := Q.op.toLinearMap.range
  let : CompleteSpace K := Q.op.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have hzero (y : HalfLine) (hy : y ∈ M ⊓ Kᗮ) : y = 0 := by
    by_contra hn
    obtain ⟨T, ht, _⟩ := cyclic_multiplier (M ⊓ Kᗮ) (hc.inter K.isClosed_orthogonal) hi' ⟨y, hy, hn⟩
    have h := (ht ⟨Q.op y, rfl⟩).2
    have h' : T.op (Q.op y) ∈ K := ⟨T.op y, mult_comm Q T y⟩
    have hz := inner_self_eq_zero.mp (h _ h')
    change T.op (Q.op y) = 0 at hz
    exact hn (Q.op.injective (T.op.injective (by simpa using hz)))
  refine ⟨Q, le_antisymm hq ?_⟩
  intro y hy
  have hk := K.starProjection_apply_mem y
  have h := hzero (y - K.starProjection y)
    ⟨M.sub_mem hy (hq hk), K.sub_starProjection_mem_orthogonal y⟩
  rwa [← sub_eq_zero.mp h] at hk

/-! ## Continuation of the preimage of a physical generator

A causal isometry cannot decrease the energy in a final interval. This
passes exponential decay in squared integral from a function to its preimage.
-/

private def backChart (u : ℝ) : Chart (Ioi u) (Ioi 0) where
  D := Ioi 0
  measD := measurableSet_Ioi
  sub := Subset.rfl
  p t := t + u
  d _ := 1
  w _ := 1
  measP := by fun_prop
  measW := measurable_const
  deriv t _ := ((hasDerivAt_id' t).add_const _).hasDerivWithinAt
  inj := fun _ _ _ _ h => add_right_cancel h
  sq _ _ := by norm_num
  image := by
    congr 1
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact lt_add_of_pos_left u ht
    · intro hx
      exact ⟨x - u, show 0 < x - u from sub_pos.mpr hx, sub_add_cancel _ _⟩

private theorem mem_tail (x : HalfLine) {u : ℝ} (hu : 0 ≤ u) :
    MemLp (⇑x) 2 (volume.restrict (Ioi u)) :=
  (Lp.memLp x).mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hu) le_rfl)

private def back (x : HalfLine) {u : ℝ} (hu : 0 ≤ u) :=
  (backChart u).iso ((mem_tail x hu).toLp _)

private theorem back_rep (x : HalfLine) {u : ℝ} (hu : 0 ≤ u) :
    ⇑(back x hu) =ᵐ[halfLineMeasure] fun t => x (t + u) := by
  let C := backChart u
  have h := (C.rep _).trans (C.push_congr (mem_tail x hu).coeFn_toLp)
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with t ht hm
  rw [show back x hu t = _ from ht]
  simp [Chart.push, C, backChart, hm]

private theorem back_sq (x : HalfLine) {u : ℝ} (hu : 0 ≤ u) :
    ‖back x hu‖ ^ 2 = ∫ t in Ioi u, ‖x t‖ ^ 2 := by
  rw [back, LinearIsometry.norm_map, Chart.lp_sq]
  apply integral_congr_ae
  filter_upwards [(mem_tail x hu).coeFn_toLp] with t ht
  rw [ht]

private theorem inner_shift (x y : HalfLine) {u : ℝ} (hu : 0 ≤ u) :
    inner ℂ (causalShift u hu x) y = inner ℂ x (back y hu) := by
  have h₁ : inner ℂ (causalShift u hu x) y = ∫ t in Ioi u, inner ℂ (x (t - u)) (y t) := by
    rw [L2.inner_def]
    have hr := (shiftChart u hu).restrict_eq
    change halfLineMeasure.restrict (Ioi u) = volume.restrict (Ioi u) at hr
    rw [← hr, ← integral_indicator (μ := halfLineMeasure) (s := Ioi u) measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [causalShift_rep u hu x (.refl _ _)] with t ht
    by_cases h : u < t <;> simp [ht, h]
  have h₂ : inner ℂ x (back y hu) = ∫ t in Ioi 0, inner ℂ (x t) (y (t + u)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [back_rep y hu] with t ht
    rw [ht]
  rw [h₁, h₂, ← sub_integral (fun t => inner ℂ (x t) (y (t + u))) u hu]
  simp

theorem multiplier_tail (T : Multiplier) (x : HalfLine) (u : ℝ) (hu : 0 ≤ u) :
    (∫ t in Ioi u, ‖x t‖ ^ 2) ≤ ∫ t in Ioi u, ‖T.op x t‖ ^ 2 := by
  let v := back x hu
  have h : inner ℂ v v = inner ℂ (T.op v) (back (T.op x) hu) := by
    rw [← inner_shift v x hu, ← T.op.inner_map_map (causalShift u hu v) x, op_shift, inner_shift]
  have hb := norm_inner_le_norm (𝕜 := ℂ) (T.op v) (back (T.op x) hu)
  rw [← h, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, T.op.norm_map] at hb
  rw [← back_sq x hu, ← back_sq (T.op x) hu]
  change ‖v‖ ^ 2 ≤ _
  nlinarith [sq_nonneg (‖v‖ - ‖back (T.op x) hu‖)]

private def seed : HalfLine := logImage (generator (1 / 2))

private theorem seed_mem : seed ∈ nymanImage :=
  (mem_nymanImage _).mpr ⟨_, generator_mem_closedSpace mem_right_half, rfl⟩

private theorem seed_value : laplaceTransform seed (1 / 2) ≠ 0 := by
  rw [seed, logImage_laplace, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring]
  exact generator_mellin_one_ne_zero mem_right_half

private theorem seed_ne_zero : seed ≠ 0 := by
  intro h
  apply seed_value
  rw [← inner_evaluationVector ⟨1 / 2, by norm_num⟩, h, inner_zero_right]

private theorem seed_bound : ∀ᵐ t ∂halfLineMeasure, ‖seed t‖ ^ 2 ≤ 4 * Real.exp (-t) := by
  have h := log_rep _ (generator_ae (1 / 2))
  rw [logIsometry_apply] at h
  filter_upwards [h] with t ht
  have hb := generatorFunction_norm_le (1 / 2) (Real.exp (-t))
  have hh : ‖generatorFunction (1 / 2) (Real.exp (-t))‖ ^ 2 ≤ 4 := by
    norm_num at hb
    nlinarith [norm_nonneg (generatorFunction (1 / 2) (Real.exp (-t)))]
  rw [seed, ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    show Real.exp (-t / 2) ^ 2 = Real.exp (-t) by rw [sq, ← Real.exp_add]; congr 1; ring]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hh (Real.exp_pos (-t)).le

private theorem seed_tail (u : ℝ) (hu : 0 ≤ u) :
    (∫ t in Ioi u, ‖seed t‖ ^ 2) ≤ 4 * Real.exp (-u) := by
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) u).const_mul 4
  have h := ae_mono (Measure.restrict_mono (Ioi_subset_Ioi hu) le_rfl) seed_bound
  calc
    _ ≤ ∫ t in Ioi u, 4 * Real.exp ((-1) * t) := integral_mono_of_nonneg
      (.of_forall fun _ => sq_nonneg _) hi (by filter_upwards [h] with t ht; simpa using ht)
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]; simp

private def tilted (x : HalfLine) (t : ℝ) := (Real.exp (t / 4) : ℂ) * x t

private theorem tilt_mem (x : HalfLine)
    (hx : ∀ u : ℝ, 0 ≤ u → (∫ t in Ioi u, ‖x t‖ ^ 2) ≤ 4 * Real.exp (-u)) :
    MemLp (tilted x) 2 halfLineMeasure := by
  let s := fun n : ℕ => Ioc (n : ℝ) (n + 1)
  let f := fun t => ‖tilted x t‖ ^ 2
  have hm : Measurable (tilted x) :=
    (by fun_prop : Measurable (fun t : ℝ => (Real.exp (t / 4) : ℂ))).mul
      (Lp.stronglyMeasurable x).measurable
  have hf : Measurable f := hm.norm.pow_const _
  have hb (n : ℕ) : ∀ᵐ t ∂volume.restrict (s n),
    ‖f t‖ ≤ Real.exp (((n : ℝ) + 1) / 2) * ‖x t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change |‖tilted x t‖ ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    simp only [tilted, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow]
    rw [sq (Real.exp _), ← Real.exp_add]
    gcongr
    linarith [ht.2]
  have hi (n : ℕ) : IntegrableOn (fun t => ‖x t‖ ^ 2) (Ioi (n : ℝ)) :=
    (memLp_two_iff_integrable_sq_norm (mem_tail x (Nat.cast_nonneg n)).1).mp
      (mem_tail x (Nat.cast_nonneg n))
  have hs (n) : s n ⊆ Ioi (n : ℝ) := fun _ ht => ht.1
  have hu : ⋃ n, s n = Ioi 0 := by
    ext t
    constructor
    · rintro ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact (Nat.cast_nonneg n).trans_lt hn.1
    · intro ht
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (show 0 < t from ht)).ne'
      have h₁ := Nat.le_ceil t
      have h₂ := Nat.ceil_lt_add_one (show 0 ≤ t from le_of_lt ht)
      rw [hn, Nat.cast_succ] at h₁ h₂
      exact mem_iUnion.mpr ⟨n, by constructor <;> linarith⟩
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  change IntegrableOn f (Ioi 0)
  rw [← hu]
  apply integrableOn_iUnion_of_summable_integral_norm (fun n =>
    (((hi n).mono_set (hs n)).const_mul _).mono' hf.aestronglyMeasurable (hb n))
  let r := Real.exp (-(1 / 2))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _
    ((summable_geometric_of_norm_lt_one hr).mul_left (4 * Real.exp (1 / 2)))
  intro n
  calc
    _ ≤ ∫ t in s n, Real.exp (((n : ℝ) + 1) / 2) * ‖x t‖ ^ 2 :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        (((hi n).mono_set (hs n)).const_mul _) (hb n)
    _ ≤ Real.exp (((n : ℝ) + 1) / 2) * (4 * Real.exp (-(n : ℝ))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        ((setIntegral_mono_set (hi n) (.of_forall fun _ => sq_nonneg _)
          (.of_forall (hs n))).trans (hx _ (Nat.cast_nonneg n))) (Real.exp_pos _).le
    _ = _ := by
      dsimp [r]
      rw [← Real.exp_nat_mul, mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

private theorem tilt_lap (x : HalfLine) (hx : MemLp (tilted x) 2 halfLineMeasure) (z : ℂ) :
    laplaceTransform x z = laplaceTransform (hx.toLp _) (z + 1 / 4) := by
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp] with t ht
  rw [ht, tilted, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem tilt_analytic (x : HalfLine) (hx : MemLp (tilted x) 2 halfLineMeasure) :
    AnalyticOnNhd ℂ (laplaceTransform x) {z | -(1 / 4 : ℝ) < z.re} := by
  intro z hz
  have hp : 0 < (z + 1 / 4).re := by simp; linarith [show -(1 / 4 : ℝ) < z.re from hz]
  have ha : AnalyticAt ℂ (laplaceTransform (hx.toLp _)) (z + 1 / 4) := laplace_analytic _ ⟨_, hp⟩
  rw [show laplaceTransform x = laplaceTransform (hx.toLp _) ∘ (fun z => z + 1 / 4)
    from funext (tilt_lap x hx)]
  exact ha.comp (f := fun z : ℂ => z + 1 / 4) (analyticAt_id.add analyticAt_const)

private theorem tilt_integrable (x : HalfLine) (hx : MemLp (tilted x) 2 halfLineMeasure) :
    Integrable (⇑x) halfLineMeasure := by
  apply (lap_integrable (hx.toLp _) ⟨1 / 4, by norm_num⟩).congr
  filter_upwards [hx.coeFn_toLp] with t ht
  rw [ht, tilted, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  rw [show -((1 / 4 : ℂ) * t) + ↑(t / 4) = 0 by push_cast; ring, Complex.exp_zero, one_mul]

/-! ## Equality of boundary moduli by autocorrelation -/

open scoped Convolution

private def ext0 (x : HalfLine) := (Ioi (0 : ℝ)).indicator (x : ℝ → ℂ)
private def reflect (f : ℝ → ℂ) (t : ℝ) := conj (f (-t))
private def autocorr (x : HalfLine) := ext0 x ⋆[ContinuousLinearMap.mul ℂ ℂ] reflect (ext0 x)

private theorem autocorr_pos (x : HalfLine) (u : ℝ) (hu : 0 ≤ u) :
    autocorr x u = inner ℂ (causalShift u hu x) x := by
  have he : autocorr x u = ∫ t in Ioi 0, x t * conj (ext0 x (t - u)) := by
    rw [autocorr, convolution_mul, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact .of_forall fun t => by
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [reflect, ext0, ht]
  rw [he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [causalShift_rep u hu x (.refl _ _)] with t ht
  by_cases h : u < t <;> simp [ext0, ht, RCLike.inner_apply, h]

private theorem autocorr_neg (x : HalfLine) (u : ℝ) : autocorr x (-u) = conj (autocorr x u) := by
  simp only [autocorr, convolution_mul, reflect, neg_sub]
  rw [← integral_conj, ← integral_sub_right_eq_self (fun t => ext0 x t * conj (ext0 x (t - -u))) u]
  simp [mul_comm]

private theorem autocorr_op (T : Multiplier) (x : HalfLine) : autocorr (T.op x) = autocorr x := by
  have h (u : ℝ) (hu : 0 ≤ u) : autocorr (T.op x) u = autocorr x u := by
    rw [autocorr_pos _ u hu, autocorr_pos _ u hu, ← op_shift, T.op.inner_map_map]
  funext u
  by_cases hu : 0 ≤ u
  · exact h u hu
  · have eq := h (-u) (by linarith)
    rw [autocorr_neg, autocorr_neg] at eq
    simpa using congrArg (starRingEnd ℂ) eq

private theorem reflect_fourier (f : ℝ → ℂ) (w : ℝ) : 𝓕 (reflect f) w = conj (𝓕 f w) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, reflect, smul_eq_mul]
  rw [← integral_neg_eq_self, ← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun t => by simp [← Complex.exp_conj, map_ofNat]

private theorem corr_fourier {x : HalfLine} (hx : Integrable (⇑x) halfLineMeasure) (w : ℝ) :
    𝓕 (autocorr x) w = (‖𝓕 (ext0 x) w‖ : ℂ) ^ 2 := by
  have h : Integrable (ext0 x) :=
    (show IntegrableOn (⇑x) (Ioi 0) volume from hx).integrable_indicator measurableSet_Ioi
  have hr : Integrable (reflect (ext0 x)) := by
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp h.comp_neg
  rw [autocorr, Real.fourier_mul_convolution_eq h hr, reflect_fourier, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem lap_boundary (x : HalfLine) (z : ℂ) (hz : z.re = 0) :
    laplaceTransform x z = 𝓕 (ext0 x) (z.im / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, laplaceTransform,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact .of_forall fun t => by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [ext0, indicator_of_mem ht, smul_eq_mul]
      rw [show -2 * Real.pi * t * (z.im / (2 * Real.pi)) = -(z.im * t) by field_simp]
      have he : (z.im : ℂ) * Complex.I = z := by simpa [hz] using Complex.re_add_im z
      rw [Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, mul_right_comm, he]
    · simp [ext0, ht]

theorem boundary_moduli (T : Multiplier) (x : HalfLine)
    (hx : Integrable (⇑x) halfLineMeasure) (hy : Integrable (⇑(T.op x)) halfLineMeasure)
    (z : ℂ) (hz : z.re = 0) :
    ‖laplaceTransform (T.op x) z‖ = ‖laplaceTransform x z‖ := by
  let w := z.im / (2 * Real.pi)
  have he : (‖𝓕 (ext0 (T.op x)) w‖ : ℂ) ^ 2 = (‖𝓕 (ext0 x) w‖ : ℂ) ^ 2 := by
    rw [← corr_fourier hy, ← corr_fourier hx, autocorr_op]
  have h : ‖𝓕 (ext0 (T.op x)) w‖ ^ 2 = ‖𝓕 (ext0 x) w‖ ^ 2 := by exact_mod_cast he
  rw [lap_boundary _ _ hz, lap_boundary _ _ hz]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem cancel_norm_germ {f g : ℂ → ℂ} {p : ℂ} (hp : p.re = 0)
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (n : ℕ)
    (he : ∀ᶠ z in 𝓝 p, z.re = 0 → ‖(z - p) ^ n * f z‖ = ‖(z - p) ^ n * g z‖) :
    ‖f p‖ = ‖g p‖ := by
  let path := fun t : ℝ => p + t * Complex.I
  have ht : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hc : Continuous path := by unfold path; fun_prop
    simpa [path] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have eq : (fun t => ‖f (path t)‖) =ᶠ[𝓝[>] (0 : ℝ)] fun t => ‖g (path t)‖ := by
    filter_upwards [ht.eventually he, self_mem_nhdsWithin] with t h ht
    have h' := h (by simp [path, hp])
    have hn : path t - p ≠ 0 := by
      simp [path, show t ≠ 0 from (show 0 < t from ht).ne']
    rw [norm_mul, norm_mul] at h'
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (pow_ne_zero _ hn)) h'
  exact tendsto_nhds_unique ((hf.norm.tendsto.comp ht).congr' eq) (hg.norm.tendsto.comp ht)

private theorem factor_down {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p)
    (hn : analyticOrderAt f p ≠ ⊤) {n : ℕ} (h : n ≤ analyticOrderNatAt f p) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ (n = analyticOrderNatAt f p → g p ≠ 0) ∧
      f =ᶠ[𝓝 p] (fun z => (z - p) ^ n * g z) := by
  obtain ⟨g, hg, hg0, he⟩ := hf.analyticOrderAt_ne_top.mp hn
  refine ⟨fun z => (z - p) ^ (analyticOrderNatAt f p - n) * g z,
    ((analyticAt_id.sub analyticAt_const).pow _).mul hg, ?_, ?_⟩
  · intro heq
    simp [heq, hg0]
  · filter_upwards [he] with z hz
    rw [hz, smul_eq_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

/-- At every finite boundary point, the multiplier of an isometric
divisor of the seed has a nonvanishing holomorphic continuation of modulus
one at the point. Common boundary zeros are cancelled locally. -/
theorem boundary_continuation (T : Multiplier) (x : HalfLine)
    (he : T.op x = logImage (generator (1 / 2)))
    (p : ℂ) (hp : p.re = 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ ‖H p‖ = 1 ∧ ∀ᶠ z in 𝓝 p, 0 < z.re → T.symbol z = H z := by
  change T.op x = seed at he
  have hy := tilt_mem seed seed_tail
  have hx := tilt_mem x (fun u hu =>
    (multiplier_tail T x u hu).trans (by rw [he]; exact seed_tail u hu))
  let a := laplaceTransform seed
  let b := laplaceTransform x
  have h₁ := tilt_analytic seed hy
  have h₂ := tilt_analytic x hx
  have hq : -(1 / 4 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hmem : -(1 / 4 : ℝ) < p.re := by rw [hp]; norm_num
  have hq' : b (1 / 2) ≠ 0 := by
    intro h
    apply seed_value
    rw [← he, T.eval x ⟨1 / 2, by norm_num⟩, show laplaceTransform x (1 / 2) = 0 from h, mul_zero]
  have hfin (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f {z | -(1 / 4 : ℝ) < z.re}) (hf1 : f (1 / 2) ≠ 0) :
      analyticOrderAt f p ≠ ⊤ := by
    apply hf.analyticOrderAt_ne_top_of_isPreconnected (halfplane_connected _) hq hmem
    rw [(hf _ hq).analyticOrderAt_eq_zero.mpr hf1]
    simp
  let n := min (analyticOrderNatAt a p) (analyticOrderNatAt b p)
  obtain ⟨f, hf, hf0, hef⟩ :=
    factor_down (h₁ p hmem) (hfin a h₁ seed_value) (n := n) (min_le_left _ _)
  obtain ⟨g, hg, hg0, heg⟩ := factor_down (h₂ p hmem) (hfin b h₂ hq') (n := n) (min_le_right _ _)
  have hbnd : ‖f p‖ = ‖g p‖ := by
    apply cancel_norm_germ hp hf.continuousAt hg.continuousAt n
    filter_upwards [hef, heg] with z h₃ h₄ hz
    rw [← h₃, ← h₄, ← he]
    exact boundary_moduli T x (tilt_integrable x hx)
      (by rw [he]; exact tilt_integrable seed hy) z hz
  have hn : g p ≠ 0 := by
    rcases le_total (analyticOrderNatAt a p) (analyticOrderNatAt b p) with h | h
    · exact norm_ne_zero_iff.mp (hbnd ▸ norm_ne_zero_iff.mpr (hf0 (min_eq_left h)))
    · exact hg0 (min_eq_right h)
  refine ⟨f / g, hf.div hg hn, by simp [hbnd, hn], ?_⟩
  filter_upwards [hef, heg, hg.continuousAt.eventually_ne hn] with z h₃ h₄ hg' hz
  have hn' : z - p ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h, hp] at hz; exact lt_irrefl 0 hz)
  apply (eq_div_iff hg').mpr
  apply mul_left_cancel₀ (pow_ne_zero n hn')
  rw [mul_left_comm, ← h₃, ← h₄, ← T.eval x ⟨z, hz⟩, he]

/-! ## A positive harmonic function with one exceptional boundary point -/

open Metric InnerProductSpace

private theorem choose_circle (P : ℂ → Prop) (h : ∀ p : ℂ, ‖p‖ = 1 → ∀ᶠ z in 𝓝 p, P z)
    {b : ℝ} (hb : b < 1) : ∃ r, b < r ∧ r < 1 ∧ ∀ z, ‖z‖ = r → P z := by
  let K := closedBall (0 : ℂ) 1 ∩ (interior {z | P z})ᶜ
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right isOpen_interior.isClosed_compl
  have hlt (p : ℂ) (hp : p ∈ K) : ‖p‖ < 1 :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp hp.1)
      (fun e => hp.2 (mem_interior_iff_mem_nhds.mpr (h p e)))
  obtain ⟨B, hB, hbound⟩ : ∃ B : ℝ, B < 1 ∧ ∀ p ∈ K, ‖p‖ ≤ B := by
    rcases K.eq_empty_or_nonempty with he | he
    · exact ⟨0, zero_lt_one, by simp [he]⟩
    · obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn he continuous_norm.continuousOn
      exact ⟨_, hlt p hp, fun _ hx => hm hx⟩
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hb hB)
  refine ⟨r, (le_max_left _ _).trans_lt hr, hr', fun z hz => ?_⟩
  by_contra hn
  have hK : z ∈ K := ⟨mem_closedBall_zero_iff.mpr (hz ▸ hr'.le), fun hx => hn (interior_subset hx)⟩
  have := hbound z hK
  linarith [le_max_right b B]

private theorem poisson_cont (w p : ℂ) (h : ‖w‖ < ‖p‖) : ContinuousAt (poissonKernel 0 w) p := by
  have hn : p - w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ h)
  unfold poissonKernel
  simp only [sub_zero]
  have hden : ‖p - w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  fun_prop

/-- Concentration of the radial Poisson averages at the only exceptional
boundary point. The statement allows arbitrary growth there. -/
theorem harmonic_one_point (f : ℂ → ℝ) (hf : ∀ z, ‖z‖ < 1 → HarmonicAt f z)
    (hpos : ∀ z, ‖z‖ < 1 → 0 ≤ f z)
    (hb : ∀ p : ℂ, ‖p‖ = 1 → p ≠ 1 → Tendsto f (𝓝[{z | ‖z‖ < 1}] p) (𝓝 0))
    (w : ℂ) (hw : ‖w‖ < 1) : f w = poissonKernel 0 w 1 * f 0 := by
  let P := poissonKernel 0 w
  have h0 := hpos 0 (by simp)
  have aux (a : ℝ) : a * P 1 * f 0 ≤ a * f w := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let ε := δ / (1 + f 0)
    have hε : 0 < ε := div_pos hδ (by linarith)
    have hid : ε * (1 + f 0) = δ := div_mul_cancel₀ _ (by linarith)
    let c := a * P 1 - ε
    have hnear (p : ℂ) (hp : ‖p‖ = 1) :
        ∀ᶠ z in 𝓝 p, ‖z‖ < 1 → c * f z ≤ a * (P z * f z) + ε := by
      have hc : ContinuousAt P p := poisson_cont w p (hp ▸ hw)
      by_cases h : p = 1
      · subst p
        have hl : c < a * P 1 := sub_lt_self _ hε
        filter_upwards [(hc.tendsto.const_mul a).eventually_const_lt hl] with z hz hnorm
        nlinarith [mul_le_mul_of_nonneg_right hz.le (hpos z hnorm)]
      · have hl := hb p hp h
        have he : Tendsto (fun z => (c - a * P z) * f z) (𝓝[{z | ‖z‖ < 1}] p) (𝓝 0) := by
          simpa using (((tendsto_const_nhds (x := c)).sub
            ((hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul a)).mul hl)
        have hev := eventually_nhdsWithin_iff.mp (he.eventually_lt_const hε)
        filter_upwards [hev] with z hz hnorm
        nlinarith [hz hnorm]
    obtain ⟨r, hr, hr1, hc⟩ := choose_circle _ hnear hw
    have hpr : 0 < r := (norm_nonneg _).trans_lt hr
    have hh : HarmonicOnNhd f (closedBall 0 r) :=
      fun z hz => hf z ((mem_closedBall_zero_iff.mp hz).trans_lt hr1)
    have hmean : Real.circleAverage f 0 r = f 0 := by
      apply HarmonicOnNhd.circleAverage_eq
      rwa [abs_of_pos hpr]
    have hpo : Real.circleAverage (P • f) 0 r = f w :=
      hh.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hr)
    have norm_eq {z : ℂ} (hz : z ∈ sphere 0 |r|) : ‖z‖ = r := by
      simpa [abs_of_pos hpr] using hz
    have hfc : ContinuousOn f (sphere 0 |r|) := fun z hz =>
      (hf z ((norm_eq hz).trans_lt hr1)).1.continuousAt.continuousWithinAt
    have hpc : ContinuousOn P (sphere 0 |r|) := fun z hz =>
      (poisson_cont w z ((norm_eq hz) ▸ hr)).continuousWithinAt
    have hleft : CircleIntegrable (c • f) 0 r := (continuousOn_const.smul hfc).circleIntegrable'
    have hmid : CircleIntegrable (a • (P • f)) 0 r :=
      (continuousOn_const.smul (hpc.smul hfc)).circleIntegrable'
    have hconst : CircleIntegrable (fun _ => ε) 0 r := continuousOn_const.circleIntegrable'
    have hi := Real.circleAverage_mono hleft (hmid.add hconst)
      (fun z hz => hc z (norm_eq hz) ((norm_eq hz).trans_lt hr1))
    rw [Real.circleAverage_add hmid hconst, Real.circleAverage_const,
      Real.circleAverage_smul, Real.circleAverage_smul, hmean, hpo] at hi
    change c * f 0 ≤ a * f w + ε at hi
    dsimp [c] at hi
    nlinarith
  have h₁ := aux 1
  have h₂ := aux (-1)
  change f w = P 1 * f 0
  linarith

/-! ## Classification of the possible zero-free residual divisor -/

private theorem symbol_bound (T : Multiplier) (z : RightParameter) : ‖T.symbol z.val‖ ≤ 1 := by
  have hb := norm_inner_le_norm (𝕜 := ℂ) (evaluationVector z) (T.op (evaluationVector z))
  rw [inner_evaluationVector, T.eval, ← inner_evaluationVector, inner_self_eq_norm_sq_to_K, norm_mul, norm_pow,
    RCLike.norm_ofReal, abs_norm, T.op.norm_map, ← sq] at hb
  exact (mul_le_iff_le_one_left (sq_pos_of_pos (norm_pos_iff.mpr (wave_nonzero z)))).mp hb

private def phi (w : ℂ) : ℂ := cayley w - 1 / 2

private theorem phi_analytic {w : ℂ} (hw : w ≠ 1) : AnalyticAt ℂ phi w :=
  ((analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr hw.symm)).sub analyticAt_const

private theorem phi_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (phi w).re := by
  simpa [phi] using sub_pos.mpr (cayley_re_gt_half hw)

private theorem poisson_phi {w : ℂ} (hw : w ≠ 1) : poissonKernel 0 w 1 = 2 * (phi w).re := by
  have hn := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hw.symm)).ne'
  rw [poissonKernel_def, sub_zero, sub_zero, norm_one, one_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, phi, Complex.sub_re, cayley_re]
  norm_num
  field_simp
  rw [normSq_one_sub]
  ring

private theorem phi_boundary {w : ℂ} (hw : ‖w‖ = 1) (hw' : w ≠ 1) : (phi w).re = 0 := by
  have h := poisson_phi hw'
  simp [poissonKernel, hw] at h
  linarith

private theorem phi_surj (z : RightParameter) : ∃ w : ℂ, ‖w‖ < 1 ∧ phi w = z.val := by
  let s := z.val + 1 / 2
  have hs : 1 / 2 < s.re := by simp [s, z.property]
  refine ⟨diskCoordinate s, ?_, ?_⟩
  · have h := factorSq_lt_one hs
    rw [← factor_sq, ← norm_diskCoordinate] at h
    nlinarith
  · rw [phi, cayley_diskCoordinate (ne_zero_pos_re (by linarith))]
    simp [s]

/-- A zero-free isometric divisor with analytic continuation and unit
modulus at every finite boundary point can only have the modulus of a delay. -/
theorem zero_free_modulus (T : Multiplier) (hn : ∀ z : RightParameter, T.symbol z.val ≠ 0)
    (hbd : ∀ p : ℂ, p.re = 0 → ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ ‖H p‖ = 1 ∧
      ∀ᶠ z in 𝓝 p, 0 < z.re → T.symbol z = H z) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ z : RightParameter, ‖T.symbol z.val‖ = Real.exp (-(τ * z.val.re)) := by
  let f := fun w : ℂ => -Real.log ‖T.symbol (phi w)‖
  have hf (w : ℂ) (hw : ‖w‖ < 1) : HarmonicAt f w := by
    let z : RightParameter := ⟨phi w, phi_pos hw⟩
    have ha : AnalyticAt ℂ T.symbol (phi w) := T.analytic z
    have h := ha.comp (phi_analytic (ne_one_of_norm_lt_one hw))
    exact (h.harmonicAt_log_norm (hn z)).neg
  have hpos (w : ℂ) (hw : ‖w‖ < 1) : 0 ≤ f w :=
    neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (symbol_bound T ⟨phi w, phi_pos hw⟩))
  have hb (w : ℂ) (hw : ‖w‖ = 1) (hw' : w ≠ 1) : Tendsto f (𝓝[{z | ‖z‖ < 1}] w) (𝓝 0) := by
    obtain ⟨H, hH, he, h⟩ := hbd (phi w) (phi_boundary hw hw')
    have hc := (phi_analytic hw').continuousAt
    let F := fun z => -Real.log ‖H (phi z)‖
    have hl : Tendsto F (𝓝[{z | ‖z‖ < 1}] w) (𝓝 0) := by
      have eq : F w = 0 := by simp [F, he]
      have ht : ContinuousAt F w := ((hH.continuousAt.comp hc).norm.log (by simp [he])).neg
      rw [← eq]
      exact ht.tendsto.mono_left nhdsWithin_le_nhds
    apply hl.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hc.eventually h),
      self_mem_nhdsWithin] with z hz hm
    change -Real.log ‖H (phi z)‖ = -Real.log ‖T.symbol (phi z)‖
    rw [hz (phi_pos hm)]
  refine ⟨2 * f 0, mul_nonneg (by norm_num) (hpos 0 (by simp)), fun z => ?_⟩
  obtain ⟨w, hw, he⟩ := phi_surj z
  have h := harmonic_one_point f hf hpos hb w hw
  rw [poisson_phi (ne_one_of_norm_lt_one hw), he] at h
  have hlog : Real.log ‖T.symbol z.val‖ = -(2 * f 0 * z.val.re) := by
    change -Real.log ‖T.symbol (phi w)‖ = _ at h
    rw [he] at h
    linarith
  rw [← hlog, Real.exp_log (norm_pos_iff.mpr (hn z))]

private theorem bound_lap (x : HalfLine) (hx : Integrable (⇑x) halfLineMeasure)
    (z : RightParameter) :
    ‖laplaceTransform x z.val‖ ≤ ∫ t, ‖x t‖ ∂halfLineMeasure := by
  apply norm_integral_le_of_norm_le hx.norm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp]
  have he : (-(z.val * t)).re ≤ 0 := by
    simpa [Complex.mul_re] using mul_nonneg z.property.le (show 0 < t from ht).le
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr he)

private theorem delay_eq_zero (T : Multiplier) (x : HalfLine) (he : T.op x = seed) {τ : ℝ}
    (hτ : 0 ≤ τ) (hd : ∀ z : RightParameter,
      ‖T.symbol z.val‖ = Real.exp (-(τ * z.val.re))) : τ = 0 := by
  by_contra hn
  have hpos := lt_of_le_of_ne hτ (Ne.symm hn)
  have hx := tilt_integrable x (tilt_mem x (fun u hu =>
    (multiplier_tail T x u hu).trans (by rw [he]; exact seed_tail u hu)))
  let C := ∫ t, ‖x t‖ ∂halfLineMeasure
  apply symbol_no_positive_delay mem_right_half.1 mem_right_half.2 hpos (C * Real.exp (τ / 2))
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
  let z : RightParameter := ⟨(σ : ℂ) - 1 / 2, by simp; linarith⟩
  have hr : z.val.re = σ - 1 / 2 := by simp [z]
  have hs : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  have eq : nymanMellinSymbol (1 / 2) (σ : ℂ) = laplaceTransform seed z.val := by
    rw [seed, logImage_laplace, show z.val + 1 / 2 = (σ : ℂ) by simp [z],
      generator_mellin_ne_one mem_right_half (by simpa using zero_lt_one.trans hσ) hs]
  rw [eq, ← he, T.eval, norm_mul, hd z, hr]
  calc
    _ ≤ Real.exp (-(τ * (σ - 1 / 2))) * C :=
      mul_le_mul_of_nonneg_left (bound_lap x hx z) (Real.exp_pos _).le
    _ = _ := by rw [show -(τ * (σ - 1 / 2)) = τ / 2 + -(τ * σ) by ring, Real.exp_add]; ring

private theorem symbol_const (T : Multiplier) (h : ∀ z : RightParameter, ‖T.symbol z.val‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, T.op x = c • x := by
  let p : RightParameter := ⟨1, by norm_num⟩
  let c := T.symbol p.val
  have hc : ‖c‖ = 1 := h p
  have hv : T.op (evaluationVector p) = c • evaluationVector p := by
    let v := evaluationVector p
    have hcross : inner ℂ v (T.op v) = c * inner ℂ v v := by rw [inner_evaluationVector, T.eval, ← inner_evaluationVector]
    have hs : conj c * c = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    have h₁ : inner ℂ (c • v) (T.op v) = inner ℂ v v := by
      rw [inner_smul_left, hcross, ← mul_assoc, hs, one_mul]
    have h₂ : inner ℂ (T.op v) (c • v) = inner ℂ v v := by
      rw [← inner_conj_symm, h₁, inner_conj_symm]
    have h₃ : inner ℂ (c • v) (c • v) = inner ℂ v v := by
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, hs, one_mul]
    apply sub_eq_zero.mp
    have he : inner ℂ (T.op v - c • v) (T.op v - c • v) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h₁, h₂, h₃, T.op.inner_map_map]
      simp
    exact inner_self_eq_zero.mp he
  refine ⟨c, hc, fun x => ?_⟩
  have eq := orbit_ext p T.op.toContinuousLinearMap (c • ContinuousLinearMap.id ℂ HalfLine) (by
    intro u
    change T.op (causalShift _ _ _) = c • causalShift _ _ _
    rw [op_shift, hv, map_smul])
  exact DFunLike.congr_fun eq x

/-- A zero-free isometric Laplace multiplier dividing even this single
physical generator is a constant phase. This excludes all nonconstant
singular inner divisors, including a delay at infinity. -/
theorem singular_divisor_constant (T : Multiplier) (hn : ∀ z : RightParameter, T.symbol z.val ≠ 0)
    (hdiv : logImage (generator (1 / 2)) ∈ T.op.toLinearMap.range) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (∀ z : RightParameter, T.symbol z.val = c) ∧ ∀ x, T.op x = c • x := by
  obtain ⟨x, he⟩ := hdiv
  obtain ⟨τ, hτ, hd⟩ := zero_free_modulus T hn (boundary_continuation T x he)
  rw [delay_eq_zero T x he hτ hd] at hd
  simp only [zero_mul, neg_zero, Real.exp_zero] at hd
  obtain ⟨c, hc, h⟩ := symbol_const T hd
  refine ⟨c, hc, fun z => ?_, h⟩
  have eq := T.eval (evaluationVector z) z
  rw [h, ← inner_evaluationVector, inner_smul_right, ← inner_evaluationVector] at eq
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr (wave_nonzero z)) eq.symm

/-! ## Comparison with the exhaustive Volterra tower -/

private theorem op_order (T : Multiplier) (x : HalfLine) (z : RightParameter) :
    analyticOrderAt (laplaceTransform (T.op x)) z.val =
      analyticOrderAt T.symbol z.val + analyticOrderAt (laplaceTransform x) z.val := by
  have he : laplaceTransform (T.op x) =ᶠ[𝓝 z.val] T.symbol * laplaceTransform x := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds z.property)]
      with w hw
    exact T.eval x ⟨w, hw⟩
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (T.analytic z) (laplace_analytic x z)]

private theorem op_wave_order (T : Multiplier) (z : RightParameter) :
    analyticOrderAt (laplaceTransform (T.op (evaluationVector z))) z.val = analyticOrderAt T.symbol z.val := by
  have h : laplaceTransform (evaluationVector z) z.val ≠ 0 := by
    rw [← inner_evaluationVector]
    exact inner_self_ne_zero.mpr (wave_nonzero z)
  rw [op_order, (laplace_analytic (evaluationVector z) z).analyticOrderAt_eq_zero.mpr h, add_zero]

private theorem intersection_invariant (F : ℕ → Finset RightZero) :
    ShiftInvariant (intersectionRange F) := by
  intro u hu x hx
  simp only [intersectionRange, prefixRange, Submodule.mem_iInf, mem_productRange_iff_order] at hx ⊢
  intro n z
  let H := fun w : ℂ => Complex.exp (-(w * u))
  have ha : AnalyticAt ℂ H z.val := ((analyticAt_id.mul analyticAt_const).neg).cexp
  rw [show laplaceTransform (causalShift u hu x) = H * laplaceTransform x from
    funext fun w => laplace_shift x w u hu, analyticOrderAt_mul ha (laplace_analytic x z),
    ha.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _), zero_add]
  exact hx n z

private theorem nyman_le {F : ℕ → Finset RightZero} (hF : Monotone F) :
    nymanImage ≤ intersectionRange F := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_nymanImage _).mp hx
  exact logImage_mem_intersection hF hy

/-- Pull back the Nyman image through a multiplier for the tower. The
resulting relative multiplier has no interior zero, since any extra order
would contradict the sharp common generator order at that parameter. -/
private theorem relative_zero_free {F : ℕ → Finset RightZero} (hex : Tendsto F atTop atTop)
    (U V : Multiplier) (hU : U.op.toLinearMap.range = intersectionRange F)
    (hUV : ∀ x ∈ nymanImage, ∃ y, U.op (V.op y) = x) (z : RightParameter) : V.symbol z.val ≠ 0 := by
  have hv : U.op (evaluationVector z) ∈ intersectionRange F :=
    hU ▸ (show _ ∈ U.op.toLinearMap.range from ⟨_, rfl⟩)
  obtain ⟨a, ha, hord⟩ := generator_order_le_of_mem_intersection hex hv z
  have hg : logImage (generator a) ∈ nymanImage :=
    (mem_nymanImage _).mpr ⟨_, generator_mem_closedSpace ha, rfl⟩
  obtain ⟨y, hy⟩ := hUV _ hg
  have hne : analyticOrderAt (laplaceTransform (logImage (generator a))) z.val ≠ ⊤ := by
    rw [laplace_order_logImage]
    apply generator_mellin_order_finite ha
    simp
    linarith [z.property]
  rw [← hy, op_order] at hne
  have hu : analyticOrderAt U.symbol z.val ≠ ⊤ := fun h => hne (by simp [h])
  rw [op_wave_order, ← hy, op_order, op_order] at hord
  have hle : analyticOrderAt U.symbol z.val + analyticOrderAt V.symbol z.val ≤
      analyticOrderAt U.symbol z.val + 0 := by
    rw [add_zero]
    exact (add_le_add_right le_self_add _).trans hord
  exact (V.analytic z).analyticOrderAt_eq_zero.mp (bot_unique
    ((ENat.add_le_add_iff_left hu).mp hle))

/-- Hardy reverse inclusion in the concrete Laplace model. No hypothesis on
the location or simplicity of zeta zeros occurs. -/
theorem intersection_le_nymanImage {F : ℕ → Finset RightZero} (hF : Monotone F)
    (hex : Tendsto F atTop atTop) :
    intersectionRange F ≤ nymanImage := by
  let W := intersectionRange F
  have hc : IsClosed (W : Set HalfLine) := by
    change IsClosed (↑(⨅ n, prefixRange F n) : Set HalfLine)
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun n =>
      (productOperator (zeroPrefix F n)).isometry.isClosedEmbedding.isClosed_range
  obtain ⟨U, hU⟩ := beurling_lax W hc (intersection_invariant F)
    ⟨seed, nyman_le hF seed_mem, seed_ne_zero⟩
  let N := nymanImage.comap U.op.toLinearMap
  have hn : IsClosed (N : Set HalfLine) := nymanImage_closed.preimage U.op.continuous
  have hinv : ShiftInvariant N := by
    intro u hu x hx
    change U.op _ ∈ nymanImage
    rw [op_shift]
    exact causalShift_mem_nymanImage u hu hx
  have hpre (x : HalfLine) (hx : x ∈ nymanImage) : ∃ y ∈ N, U.op y = x := by
    have hm : x ∈ W := nyman_le hF hx
    rw [← hU] at hm
    obtain ⟨y, rfl⟩ := hm
    exact ⟨y, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := hpre seed seed_mem
  have hy0 : y ≠ 0 := by rintro rfl; exact seed_ne_zero (he.symm.trans (map_zero _))
  obtain ⟨V, hV⟩ := beurling_lax N hn hinv ⟨y, hy, hy0⟩
  have hUV (x : HalfLine) (hx : x ∈ nymanImage) : ∃ v, U.op (V.op v) = x := by
    obtain ⟨t, ht, he⟩ := hpre x hx
    rw [← hV] at ht
    obtain ⟨v, rfl⟩ := ht
    exact ⟨v, he⟩
  have hs : seed ∈ V.op.toLinearMap.range := by
    obtain ⟨v, hv⟩ := hUV _ seed_mem
    exact ⟨U.op v, (mult_comm V U v).trans hv⟩
  obtain ⟨c, hc', _, hv⟩ := singular_divisor_constant V (relative_zero_free hex U V hU hUV) hs
  have hcn : c ≠ 0 := by intro h; simp [h] at hc'
  intro x hx
  change x ∈ W at hx
  rw [← hU] at hx
  obtain ⟨v, rfl⟩ := hx
  change v ∈ N
  rw [← hV]
  refine ⟨c⁻¹ • v, ?_⟩
  change V.op _ = _
  rw [hv, smul_smul, mul_inv_cancel₀ hcn, one_smul]

theorem nymanImage_eq_intersection {F : ℕ → Finset RightZero} (hF : Monotone F)
    (hex : Tendsto F atTop atTop) :
    nymanImage = intersectionRange F :=
  le_antisymm (nyman_le hF) (intersection_le_nymanImage hF hex)

open RiemannResearch.RH.Pareto.PrimePowerSchur

/-- Burnol's product formula in the normalization of the legal tail capacity. -/
theorem capacity_eq_product : (⨆ K, normalizedLegalTailMeanCapacity K) = productSq := by
  obtain ⟨F, hF, hex⟩ := exists_exhaustive_zero_tower
  apply (capacity_eq_product_iff hF hex).mpr
  apply (mem_nymanImage _).mp
  exact intersection_le_nymanImage hF hex ((intersectionRange F).starProjection_apply_mem _)

/-- Both inclusions expressed in the terms of the original tower. -/
theorem mem_intersection_iff_logImage {F : ℕ → Finset RightZero}
    (hF : Monotone F) (hex : Tendsto F atTop atTop) (v : HalfLine) :
    v ∈ intersectionRange F ↔ ∃ x ∈ closedSpace, logImage x = v := by
  rw [← nymanImage_eq_intersection hF hex, mem_nymanImage]

/-- The scalar formula expanded over distinct complex zeros, including both
signs of the ordinate, with twice the analytic order as exponent. -/
theorem capacity_eq_zero_tprod :
    (⨆ K, normalizedLegalTailMeanCapacity K) =
      ∏' ρ : RightZero, ‖(1 - (ρ : ℂ)) / (ρ : ℂ)‖ ^ (2 * Zeta23.zeroMult ρ) := by
  rw [capacity_eq_product, ← tprod_weightedFactorSq]
  apply tprod_congr
  intro ρ
  rw [weightedFactorSq, ← factor_sq, pow_mul]
  rfl

theorem nyman_projection_energy : ‖closedSpace.starProjection unitVector‖ ^ 2 = productSq := by
  rw [← normalizedLegalTailMeanCapacity_iSup_eq_nymanProjection, capacity_eq_product]

theorem nyman_projection_eq_tower {F : ℕ → Finset RightZero} (hF : Monotone F)
    (hex : Tendsto F atTop atTop) :
    logImage (closedSpace.starProjection unitVector) =
      (intersectionRange F).starProjection kernel := by
  have h := product_capacity_gap hF hex
  rw [capacity_eq_product, sub_self] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))).symm

/-! ## Burnol's normalized Blaschke function and projection vector

Finite subsets of all actual right zeros are directed by inclusion. The
normalized factors at s=1 are positive. Convergence of the finite physical
projections gives the unconditional product on the full open half-plane.
-/

private def center : RightParameter := ⟨1 / 2, by norm_num⟩

private theorem wave_center : evaluationVector center = kernel := by
  apply Lp.ext
  filter_upwards [wave_rep center, kernelCore.property.2.coeFn_toLp] with t h₁ h₂
  rw [h₁, show kernel t = unitInput t from h₂, ← Complex.exp_conj]
  unfold center unitInput
  simp only [map_neg, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

private theorem lap_kernel (z : RightParameter) :
    laplaceTransform kernel z.val = (z.val + 1 / 2)⁻¹ := by
  rw [← wave_center, laplace_evaluationVector]
  simp [center, map_ofNat]

instance : CompleteSpace nymanImage := nymanImage_closed.completeSpace_coe

theorem image_projection :
    nymanImage.starProjection kernel = logImage (closedSpace.starProjection unitVector) := by
  obtain ⟨F, hF, hex⟩ := exists_exhaustive_zero_tower
  simp only [nymanImage_eq_intersection hF hex, nyman_projection_eq_tower hF hex]

private theorem image_energy : ‖nymanImage.starProjection kernel‖ ^ 2 = productSq := by
  rw [image_projection, ← logIsometry_apply, logIsometry.norm_map, nyman_projection_energy]

theorem burnol_projection_norm : ‖closedSpace.starProjection unitVector‖ = product := by
  rw [product_eq_sqrt, ← nyman_projection_energy, Real.sqrt_sq (norm_nonneg _)]

private theorem image_le_finite (G : Finset RightZero) : nymanImage ≤ finiteZeroRange G := by
  let F : ℕ → Finset RightZero := fun _ => G
  intro v hv
  have h := nyman_le (F := F) monotone_const hv
  exact (Submodule.mem_iInf _).mp h 0

theorem finite_projection_tendsto : Tendsto (fun G : Finset RightZero =>
    (finiteZeroRange G).starProjection kernel)
    atTop (𝓝 (nymanImage.starProjection kernel)) := by
  have h (G : Finset RightZero) :
      ‖(finiteZeroRange G).starProjection kernel - nymanImage.starProjection kernel‖ ^ 2 =
        finiteProductSq G - productSq := by
    have he := RiemannResearch.Analysis.NestedProjectionEnergy.captured_energy_eq_add_gap
      (image_le_finite G) kernel
    rw [image_energy, finiteZeroRange_projection_energy] at he
    linarith
  have hl := tendsto_finiteProductSq.sub_const productSq
  rw [sub_self] at hl
  rw [Metric.tendsto_nhds]
  intro ε hp
  filter_upwards [hl.eventually_lt_const (sq_pos_of_pos hp)] with G hG
  rw [dist_eq_norm]
  rw [← h] at hG
  exact (sq_lt_sq₀ (norm_nonneg _) hp.le).mp hG

private def value (l : List RightParameter) (z : RightParameter) :=
  (l.map fun a => (z.val - a.val) / (z.val + conj a.val)).prod

private theorem lap_product (l : List RightParameter) (z : RightParameter) (x : HalfLine) :
    laplaceEval z (productOperator l x) = value l z * laplaceEval z x := by
  induction l with
  | nil => simp [productOperator, value]
  | cons a l ih =>
    change laplaceEval z (halfLineFactor _ _ (productOperator l x)) = _
    rw [laplaceEval_factor, ih]
    simp [value, mul_assoc]

private theorem factor_value (ρ : RightZero) (z : RightParameter) :
    (z.val - (zeroParameter ρ).val) / (z.val + conj (zeroParameter ρ).val) =
      halfPlaneFactor ρ (z.val + 1 / 2) := by
  unfold zeroParameter halfPlaneFactor
  simp only [map_sub, map_div₀, map_one, map_ofNat, Complex.star_def]
  congr 1 <;> ring

private theorem list_value (l : List RightZero) (z : RightParameter) :
    value (zeroList l) z =
      (l.map fun ρ : RightZero => halfPlaneFactor ρ (z.val + 1 / 2) ^ Zeta23.zeroMult ρ).prod := by
  induction l with
  | nil => simp [value, zeroList]
  | cons ρ l ih =>
    change value (List.replicate _ _ ++ zeroList l) z = _
    have ha (a b : List RightParameter) : value (a ++ b) z = value a z * value b z := by
      simp [value]
    rw [ha, ih]
    simp [value, factor_value]

private theorem finite_value (G : Finset RightZero) (z : RightParameter) :
    value (zeroList G.toList) z = ∏ ρ ∈ G,
      halfPlaneFactor ρ (z.val + 1 / 2) ^ Zeta23.zeroMult ρ := by
  rw [list_value, Finset.prod_map_toList]

private theorem factor_normalization (ρ : RightZero) (s : ℂ) :
    conj (halfPlaneFactor ρ 1) * halfPlaneFactor ρ s = (Burnol.factor ρ : ℂ) *
      normalizedFactor ρ s := by
  have hn : halfPlaneFactor ρ 1 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_halfPlaneFactor_one]; exact factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ))
  have h := Complex.mul_conj (halfPlaneFactor ρ 1)
  rw [Complex.normSq_eq_norm_sq, norm_halfPlaneFactor_one, Complex.ofReal_pow] at h
  unfold normalizedFactor
  field_simp
  linear_combination halfPlaneFactor ρ s * h

/-- Burnol's product normalized positively at s=1. Every distinct complex
zero occurs with its analytic multiplicity. -/
def blaschke (s : ℂ) : ℂ := ∏' ρ : RightZero, normalizedFactor ρ s ^ Zeta23.zeroMult ρ

private theorem finite_lap (G : Finset RightZero) (z : RightParameter) :
    (z.val + 1 / 2) * laplaceEval z ((finiteZeroRange G).starProjection kernel) =
      ((∏ ρ ∈ G, weightedFactor ρ : ℝ) : ℂ) *
      (∏ ρ ∈ G, normalizedFactor ρ (z.val + 1 / 2) ^ Zeta23.zeroMult ρ) := by
  let l := zeroList G.toList
  change _ * laplaceEval z ((productRange l).starProjection kernel) = _
  rw [productRange_projection, lap_product, map_smul, ← laplaceTransform_eq_eval, lap_kernel]
  have he : productValue l = value l center := rfl
  have hn : z.val + 1 / 2 ≠ 0 := ne_zero_pos_re (by simp; linarith [z.property])
  rw [he, smul_eq_mul, show (z.val + 1 / 2) * (value l z * (conj (value l center) *
    (z.val + 1 / 2)⁻¹)) =
    conj (value l center) * value l z by
      calc
        _ = ((z.val + 1 / 2) * (z.val + 1 / 2)⁻¹) * (conj (value l center) * value l z) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]]
  dsimp only [l]
  rw [finite_value, finite_value, show center.val + 1 / 2 = 1 by norm_num [center]]
  simp only [map_prod, map_pow, weightedFactor, Complex.ofReal_prod,
    Complex.ofReal_pow, ← Finset.prod_mul_distrib,
    ← mul_pow, factor_normalization]

private theorem normalized_hasProd (z : RightParameter) :
    HasProd (fun ρ : RightZero => normalizedFactor ρ (z.val + 1 / 2) ^ Zeta23.zeroMult ρ)
      ((z.val + 1 / 2) * laplaceEval z (nymanImage.starProjection kernel) / (product : ℂ)) := by
  classical
  have hn : (product : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr product_pos.ne'
  have h₁ := ((laplaceEval z).continuous.tendsto _).comp finite_projection_tendsto
  have h₂ := (Complex.continuous_ofReal.tendsto product).comp hasProd_weightedFactor
  have h := (h₁.const_mul (z.val + 1 / 2)).div h₂ hn
  change Tendsto (fun G : Finset RightZero => ∏ ρ ∈ G,
    normalizedFactor ρ (z.val + 1 / 2) ^ Zeta23.zeroMult ρ)
    atTop _
  apply h.congr'
  exact .of_forall fun G => by
    have hp : ((∏ ρ ∈ G, weightedFactor ρ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Finset.prod_pos (fun ρ _ => weightedFactor_pos ρ)).ne'
    change ((z.val + 1 / 2) * laplaceEval z ((finiteZeroRange G).starProjection kernel)) / _ = _
    rw [finite_lap]
    exact mul_div_cancel_left₀ _ hp

private theorem blaschke_value (z : RightParameter) :
    blaschke (z.val + 1 / 2) = (z.val + 1 / 2) * laplaceEval z
      (nymanImage.starProjection kernel) / (product : ℂ) :=
  (normalized_hasProd z).tprod_eq

theorem blaschke_hasProd {s : ℂ} (hs : 1 / 2 < s.re) :
    HasProd (fun ρ : RightZero => normalizedFactor ρ s ^ Zeta23.zeroMult ρ) (blaschke s) := by
  let z : RightParameter := ⟨s - 1 / 2, by simpa using sub_pos.mpr hs⟩
  have h := (normalized_hasProd z).multipliable.hasProd
  simpa [z, blaschke] using h

theorem blaschke_one : blaschke 1 = (product : ℂ) := by
  have h := (Complex.continuous_ofReal.tendsto product).comp hasProd_weightedFactor
  have hh : HasProd (fun ρ : RightZero => normalizedFactor ρ 1 ^ Zeta23.zeroMult ρ)
    (product : ℂ) := by
    change Tendsto (fun G : Finset RightZero => ∏ ρ ∈ G,
      normalizedFactor ρ 1 ^ Zeta23.zeroMult ρ) atTop _
    apply h.congr'
    exact .of_forall fun G => by
      change ((∏ ρ ∈ G, weightedFactor ρ : ℝ) : ℂ) = _
      push_cast
      apply Finset.prod_congr rfl
      intro ρ _
      simp [weightedFactor, normalizedFactor_one (rightZero_ne_zero ρ) (rightZero_ne_one ρ)]
  exact hh.tprod_eq

/-- Burnol's Lemma 2.4 in the physical Mellin model. -/
theorem burnol_projection_mellin {s : ℂ} (hs : 1 / 2 < s.re) :
    intervalMellin (closedSpace.starProjection unitVector) s = blaschke 1 * blaschke s / s := by
  let z : RightParameter := ⟨s - 1 / 2, by simpa using sub_pos.mpr hs⟩
  have hn : s ≠ 0 := ne_zero_pos_re (by linarith)
  have hb : (product : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr product_pos.ne'
  have eq := blaschke_value z
  rw [image_projection, ← laplaceTransform_eq_eval, logImage_laplace,
    show z.val + 1 / 2 = s by simp [z]] at eq
  rw [blaschke_one, eq]
  field_simp

/-! ## The actual normalized Hardy multiplier -/

private theorem multiplier_projection (T : Multiplier) (hT : T.op.toLinearMap.range = nymanImage) :
    nymanImage.starProjection kernel = T.op (conj (T.symbol center.val) • kernel) := by
  let : CompleteSpace T.op.toLinearMap.range :=
    T.op.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have he := RiemannResearch.Analysis.InnerMultiplierProjection.projection_eq_of_reproducing
    T.op kernel (conj (T.symbol center.val)) (by
      intro x
      rw [inner_smul_left, RCLike.conj_conj, ← wave_center, inner_evaluationVector, inner_evaluationVector, T.eval])
  simpa only [hT] using he

private def rotate (T : Multiplier) (c : ℂ) (hc : ‖c‖ = 1) : Multiplier where
  op := { (c • T.op.toLinearMap) with
    norm_map' := fun x => by change ‖c • T.op x‖ = _; rw [norm_smul, T.op.norm_map, hc, one_mul] }
  symbol z := c * T.symbol z
  analytic z := analyticAt_const.mul (T.analytic z)
  eval x z := by
    change laplaceTransform (c • T.op x) z.val = _
    rw [laplaceTransform_eq_eval, map_smul, smul_eq_mul, ← laplaceTransform_eq_eval,
      T.eval, mul_assoc]

/-- Multiplication by the normalized infinite product is an isometry
onto the completed Nyman image in the Laplace model of Hardy space. -/
theorem blaschke_isometric_multiplier :
    ∃ T : Multiplier, T.op.toLinearMap.range = nymanImage ∧
      ∀ z : RightParameter, T.symbol z.val = blaschke (z.val + 1 / 2) := by
  obtain ⟨T, hT⟩ := beurling_lax nymanImage nymanImage_closed (fun u hu _ hx =>
    causalShift_mem_nymanImage u hu hx)
    ⟨seed, seed_mem, seed_ne_zero⟩
  have he := multiplier_projection T hT
  let d := conj (T.symbol center.val)
  have hd : ‖d‖ = product := by
    have h := image_energy
    rw [he, T.op.norm_map, norm_smul, kernel_norm, mul_one, ← product_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) product_pos.le).mp h
  let c := d / (product : ℂ)
  have hc : ‖c‖ = 1 := by simp [c, hd, abs_of_pos product_pos, product_pos.ne']
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  refine ⟨rotate T c hc, ?_, ?_⟩
  · rw [← hT]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨c • y, map_smul T.op c y⟩
    · rintro ⟨y, rfl⟩
      refine ⟨c⁻¹ • y, ?_⟩
      change c • T.op (c⁻¹ • y) = T.op y
      rw [map_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  · intro z
    have hq : z.val + 1 / 2 ≠ 0 := ne_zero_pos_re (by simp; linarith [z.property])
    rw [blaschke_value, he, map_smul, map_smul, smul_eq_mul,
      ← laplaceTransform_eq_eval, T.eval, lap_kernel]
    change c * T.symbol z.val = _
    dsimp only [c, d]
    generalize z.val + 1 / 2 = t at hq ⊢
    field_simp

private theorem blaschke_germ (T : Multiplier)
    (ht : ∀ z : RightParameter, T.symbol z.val = blaschke (z.val + 1 / 2)) (z : RightParameter) :
    T.symbol =ᶠ[𝓝 z.val] blaschke ∘ (fun w : ℂ => w + 1 / 2) := by
  filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds z.property)] with w hw
  exact ht ⟨w, hw⟩

/-- The normalized zero product is a contractive multiplier in the open half-plane. -/
theorem blaschke_norm_le_one {s : ℂ} (hs : 1 / 2 < s.re) : ‖blaschke s‖ ≤ 1 := by
  obtain ⟨T, _, ht⟩ := blaschke_isometric_multiplier
  let z : RightParameter := ⟨s - 1 / 2, by simpa using sub_pos.mpr hs⟩
  have h := symbol_bound T z
  rw [ht z] at h
  simpa only [z, sub_add_cancel] using h

theorem blaschke_analytic {s : ℂ} (hs : 1 / 2 < s.re) : AnalyticAt ℂ blaschke s := by
  obtain ⟨T, _, ht⟩ := blaschke_isometric_multiplier
  have ha : AnalyticAt ℂ T.symbol (s - 1 / 2) :=
    T.analytic ⟨s - 1 / 2, by simpa using sub_pos.mpr hs⟩
  apply (ha.comp (f := fun w : ℂ => w - 1 / 2) (analyticAt_id.sub analyticAt_const)).congr
  filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds hs)] with w hw
  simpa using ht ⟨w - 1 / 2, by simpa using sub_pos.mpr hw⟩

/-- The normalized infinite product has a unit-modulus analytic
continuation through every finite point of the critical line. -/
theorem blaschke_boundary_continuation (p : ℂ) (hp : p.re = 1 / 2) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ ‖H p‖ = 1 ∧
      ∀ᶠ s in 𝓝 p, 1 / 2 < s.re → blaschke s = H s := by
  obtain ⟨T, hT, ht⟩ := blaschke_isometric_multiplier
  have hm : seed ∈ T.op.toLinearMap.range := by rw [hT]; exact seed_mem
  obtain ⟨x, hx⟩ := hm
  let g := fun s : ℂ => s - 1 / 2
  have ha : AnalyticAt ℂ g p := analyticAt_id.sub analyticAt_const
  obtain ⟨F, hf, hv, he⟩ := boundary_continuation T x hx (g p) (by simp [g, hp])
  refine ⟨F ∘ g, hf.comp ha, hv, ?_⟩
  filter_upwards [ha.continuousAt.eventually he] with s h hs
  have hz : 0 < (g s).re := by simpa [g] using sub_pos.mpr hs
  have eq : T.symbol (g s) = blaschke s := by simpa [g] using ht ⟨g s, hz⟩
  exact eq.symm.trans (h hz)

theorem blaschke_order {s : ℂ} (hs : 1 / 2 < s.re) :
    analyticOrderAt blaschke s = if s.re < 1 then analyticOrderAt riemannZeta s else 0 := by
  obtain ⟨T, hT, ht⟩ := blaschke_isometric_multiplier
  let z : RightParameter := ⟨s - 1 / 2, by simpa using sub_pos.mpr hs⟩
  have he : z.val + 1 / 2 = s := by simp [z]
  have hO : analyticOrderAt T.symbol z.val = analyticOrderAt blaschke s := by
    let g := fun w : ℂ => w + 1 / 2
    have ha : AnalyticAt ℂ g z.val := analyticAt_id.add analyticAt_const
    have hn : deriv g z.val ≠ 0 := by
      rw [((hasDerivAt_id' z.val).add_const (1 / 2)).deriv]
      exact one_ne_zero
    rw [analyticOrderAt_congr (blaschke_germ T ht z), analyticOrderAt_comp_of_deriv_ne_zero ha hn,
      show g z.val = s from he]
  have hf (x : Hilbert) :
      analyticOrderAt (intervalMellin x) s =
        analyticOrderAt (laplaceTransform (logImage x)) z.val := by
    rw [laplace_order_logImage, he]
  have h := common_orders hs
  rw [← hO]
  apply le_antisymm
  · obtain ⟨x, hx, hv⟩ := h.1
    have hm := (mem_nymanImage _).mpr ⟨x, hx, rfl⟩
    rw [← hT] at hm
    obtain ⟨v, hv'⟩ := hm
    change T.op v = logImage x at hv'
    change analyticOrderAt (intervalMellin x) s = _ at hv
    rw [← hv, hf, ← hv', op_order]
    exact le_self_add
  · have hm : T.op (evaluationVector z) ∈ nymanImage := hT ▸ (show _ ∈ T.op.toLinearMap.range from ⟨_, rfl⟩)
    obtain ⟨x, hx, he⟩ := (mem_nymanImage _).mp hm
    apply h.2
    exact ⟨x, hx, by change analyticOrderAt (intervalMellin x) s = _; rw [hf, he, op_wave_order]⟩

theorem blaschke_order_rightZero (ρ : RightZero) :
    analyticOrderAt blaschke ρ = (Zeta23.zeroMult ρ : ℕ∞) := by
  rw [blaschke_order ρ.property.2, if_pos ρ.property.1.2.2, zeroMult_eq_analyticOrder]

/-- Exact two-sided Hardy range in the Paley--Wiener realization. The
pointwise identity uses the original Mellin variable s and Laplace
variable s-1/2. The map on half-line L² is isometric. -/
theorem hardy_range :
    ∃ U : HalfLine →ₗᵢ[ℂ] HalfLine, U.toLinearMap.range = nymanImage ∧
      ∀ x (s : ℂ), 1 / 2 < s.re →
        laplaceTransform (U x) (s - 1 / 2) = blaschke s * laplaceTransform x (s - 1 / 2) := by
  obtain ⟨T, hT, ht⟩ := blaschke_isometric_multiplier
  refine ⟨T.op, hT, fun x s hs => ?_⟩
  let z : RightParameter := ⟨s - 1 / 2, by simpa using sub_pos.mpr hs⟩
  change laplaceTransform (T.op x) z.val = _
  rw [T.eval, ht, show z.val + 1 / 2 = s by simp [z]]

/-! ## The Hardy range on the physical interval -/

theorem logImage_unitVector : logImage unitVector = kernel := by
  have hr := log_rep _ unitVector_ae
  rw [logIsometry_apply] at hr
  apply Lp.ext
  filter_upwards [hr, kernelCore.property.2.coeFn_toLp] with t h₁ h₂
  rw [h₁, show kernel t = unitInput t from h₂]
  simp [unitInput, Complex.ofReal_exp, neg_div]

theorem logIsometry_surjective : Function.Surjective logIsometry := by
  let K := logIsometry.toLinearMap.range
  have hc : IsClosed (K : Set HalfLine) := logIsometry.isometry.isClosedEmbedding.isClosed_range
  have hm (t : NNReal) : orbit (evaluationVector center) t ∈ K := by
    let b := Real.exp (-(t : ℝ))
    have hb : b ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property)⟩
    have h : logImage (dilation b hb unitVector) ∈ K := ⟨_, logIsometry_apply _⟩
    rw [log_dilation, logImage_unitVector, ← wave_center] at h
    simp only [show -Real.log b = (t : ℝ) by simp [b]] at h
    have hn : (Real.sqrt b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb.1).ne'
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using K.smul_mem (Real.sqrt b : ℂ)⁻¹ h
  intro x
  change x ∈ K
  refine (lin_dense center).induction_on x hc ?_
  intro b
  classical
  simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum]
  exact K.sum_mem fun u _ => K.smul_mem _ (hm u)

private theorem intervalMellin_ext {x y : Hilbert}
    (h : ∀ s : ℂ, 1 / 2 < s.re → intervalMellin x s = intervalMellin y s) : x = y := by
  apply logIsometry.injective
  rw [logIsometry_apply, logIsometry_apply]
  exact lap_ext fun z => by rw [logImage_laplace, logImage_laplace, h _ (by simp [z.property])]

/-- The full closed span consists exactly of functions whose Mellin transforms
are the normalized zero product times a physical interval Mellin transform. -/
theorem physical_hardy_range (x : Hilbert) : x ∈ closedSpace ↔
    ∃ y : Hilbert, ∀ s : ℂ, 1 / 2 < s.re →
      intervalMellin x s = blaschke s * intervalMellin y s := by
  obtain ⟨T, hT, ht⟩ := hardy_range
  have he (x y : Hilbert) (hp : T (logImage y) = logImage x) (s : ℂ) (hs : 1 / 2 < s.re) :
      intervalMellin x s = blaschke s * intervalMellin y s := by
    have h := ht (logImage y) s hs
    rwa [hp, logImage_laplace, logImage_laplace, sub_add_cancel] at h
  constructor
  · intro hx
    have hm := (mem_nymanImage _).mpr ⟨x, hx, rfl⟩
    rw [← hT] at hm
    obtain ⟨v, hv⟩ := hm
    obtain ⟨y, rfl⟩ := logIsometry_surjective v
    rw [logIsometry_apply] at hv
    exact ⟨y, he x y hv⟩
  · rintro ⟨y, hy⟩
    have hm : T (logImage y) ∈ nymanImage := hT ▸ (show _ ∈ T.toLinearMap.range from ⟨_, rfl⟩)
    obtain ⟨v, hv, hv'⟩ := (mem_nymanImage _).mp hm
    have h : x = v := intervalMellin_ext (fun s hs => (hy s hs).trans (he v y hv'.symm s hs).symm)
    rwa [h]

end RiemannResearch.RH.Burnol.Volterra.NymanRange

/-! ## Kernel axiom audits -/

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.logIsometry_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.logIsometry_apply

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.norm_dilation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.norm_dilation

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.dilation_rep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.dilation_rep

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_floor_form'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_floor_form

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.dilation_generator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.dilation_generator

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.dilation_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.dilation_mem

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.causalShift_rep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.causalShift_rep

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.causalShift_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.causalShift_zero

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.causalShift_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.causalShift_add

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.log_dilation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.log_dilation

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.mem_nymanImage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.mem_nymanImage

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.nymanImage_closed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.nymanImage_closed

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.causalShift_mem_nymanImage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.causalShift_mem_nymanImage

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.intervalMellin_analytic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.intervalMellin_analytic

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_analytic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_analytic

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_cleared'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_cleared

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_ne_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_ne_one

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_one

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_one_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_one_ne_zero

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_order_finite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_order_finite

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_order_strip'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_mellin_order_strip

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.exists_generator_nonzero_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.exists_generator_nonzero_right

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.common_orders'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.common_orders

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.laplace_order_logImage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.laplace_order_logImage

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.zeroMult_eq_analyticOrder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.zeroMult_eq_analyticOrder

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.order_of_mem_intersection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.order_of_mem_intersection

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_order_le_of_mem_intersection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.generator_order_le_of_mem_intersection

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.laplace_shift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.laplace_shift

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.laplace_total'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.laplace_total

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.beurling_lax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.beurling_lax

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.multiplier_tail'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.multiplier_tail

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.boundary_moduli'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.boundary_moduli

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.boundary_continuation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.boundary_continuation

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.harmonic_one_point'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.harmonic_one_point

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.zero_free_modulus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.zero_free_modulus

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.singular_divisor_constant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.singular_divisor_constant

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.intersection_le_nymanImage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.intersection_le_nymanImage

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.nymanImage_eq_intersection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.nymanImage_eq_intersection

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.capacity_eq_product'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.capacity_eq_product

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.mem_intersection_iff_logImage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.mem_intersection_iff_logImage

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.capacity_eq_zero_tprod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.capacity_eq_zero_tprod

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.nyman_projection_energy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.nyman_projection_energy

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.nyman_projection_eq_tower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.nyman_projection_eq_tower

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.image_projection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.image_projection

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.burnol_projection_norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.burnol_projection_norm

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.finite_projection_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.finite_projection_tendsto

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_hasProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_hasProd

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_one

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.burnol_projection_mellin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.burnol_projection_mellin

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_isometric_multiplier'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_isometric_multiplier

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_analytic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_analytic

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_boundary_continuation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_boundary_continuation

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_order'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_order

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_order_rightZero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.blaschke_order_rightZero

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.hardy_range'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.hardy_range

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.logImage_unitVector'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.logImage_unitVector

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.logIsometry_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.logIsometry_surjective

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.physical_hardy_range'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.physical_hardy_range

/--
info: 'RiemannResearch.RH.Burnol.Volterra.logImage_mem_intersection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.logImage_mem_intersection

/--
info: 'RiemannResearch.RH.Burnol.Volterra.product_capacity_gap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.product_capacity_gap

/--
info: 'RiemannResearch.RH.Burnol.Volterra.capacity_eq_product_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.capacity_eq_product_iff

/--
info: 'RiemannResearch.RH.Burnol.productSq_eq_one_iff_rh'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.productSq_eq_one_iff_rh
