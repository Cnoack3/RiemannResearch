import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# The actual Ford–Zaharescu primitive and its nonconstant modes

Ford–Zaharescu, *On the distribution of imaginary parts of zeros of the
Riemann zeta function*, https://arxiv.org/abs/math/0405459, (1.3)–(1.6)
and Theorem 4 for the normalization and the test problem. The argument uses
the repository's unconditional fixed-frequency limits. The cut at y counts
[0,y) and the height cut is inclusive. All sums use analytic multiplicity.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate GeneralFrequencyFMZ
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
abbrev C₁ := AddCircle (1 : ℝ)

def point (α T : ℝ) (i : Copies T) : ℝ := Int.fract (α * copyOrdinate T i)

theorem point_mem (α T : ℝ) (i : Copies T) : point α T i ∈ Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

def starCount (α T y : ℝ) : ℝ := ∑ i : Copies T, if point α T i < y then 1 else 0

def M (α T y : ℝ) : ℝ := (starCount α T y - (Ncount 0 T : ℝ) * y) / T

def reading (α T : ℝ) (h : ℝ → ℂ) : ℂ :=
  ((∑ i : Copies T, h (point α T i)) - (Ncount 0 T : ℂ) * ∫ y, h y ∂unitMeasure) / T

def pair (F : ℝ → ℝ) (f : ℝ → ℂ) : ℂ := ∫ y, (F y : ℂ) * f y ∂unitMeasure

def wave (n : ℤ) (t : ℝ) := fourier n (t : C₁)

theorem wave_cont (n : ℤ) : Continuous (wave n) :=
  (fourier n).continuous.comp (AddCircle.continuous_mk' 1)

theorem meas_M (α T : ℝ) : Measurable (M α T) := by
  unfold M starCount
  apply Measurable.div_const
  apply Measurable.sub _ (measurable_const.mul measurable_id)
  exact Finset.measurable_fun_sum _ (fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

theorem starCount_le (α T y : ℝ) : 0 ≤ starCount α T y ∧ starCount α T y ≤ (Ncount 0 T : ℝ) := by
  unfold starCount
  constructor
  · exact Finset.sum_nonneg (fun i _ => by split <;> norm_num)
  · calc
      _ ≤ ∑ _ : Copies T, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by split <;> norm_num)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,card_copies]; simp

theorem abs_M (α T y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    |M α T y| ≤ (Ncount 0 T : ℝ) / |T| := by
  have hn : 0 ≤ (Ncount 0 T : ℝ) := by positivity
  obtain ⟨hl,hr⟩ := starCount_le α T y
  rw [M,abs_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by
    linarith [mul_le_of_le_one_right hn hy.2],by linarith [mul_nonneg hn hy.1]⟩) (abs_nonneg T)

theorem int_pair {F : ℝ → ℝ} (hm : Measurable F) {B : ℝ}
    (hb : ∀ y ∈ Icc (0 : ℝ) 1, |F y| ≤ B) {f : ℝ → ℂ} (hf : Integrable f unitMeasure) :
    Integrable (fun y => (F y : ℂ) * f y) unitMeasure := by
  refine (hf.norm.const_mul B).mono'
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
    with y hy
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb y (Ioc_subset_Icc_self hy)) (norm_nonneg _)

theorem int_M (α T : ℝ) : Integrable (M α T) unitMeasure := by
  refine (integrable_const ((Ncount 0 T : ℝ) / |T|)).mono'
    (meas_M α T).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
    with y hy
  exact abs_M α T y (Ioc_subset_Icc_self hy)

theorem pair_eq (α T : ℝ) {f : ℝ → ℂ} (hf : Integrable f unitMeasure) :
    pair (M α T) f =
      ((∑ i : Copies T, ∫ y in point α T i..1, f y) -
        (Ncount 0 T : ℂ) * ∫ y, (y : ℂ) * f y ∂unitMeasure) / T := by
  let v := fun (i : Copies T) => (Ioi (point α T i)).indicator f
  have hvi (i : Copies T) : Integrable (v i) unitMeasure := hf.indicator measurableSet_Ioi
  have hy : Integrable (fun y : ℝ => (y : ℂ) * f y) unitMeasure :=
    int_pair measurable_id (B:=1) (fun x hx => by simpa [abs_of_nonneg hx.1] using hx.2) hf
  have he (y : ℝ) : (M α T y : ℂ) * f y =
      ((∑ i : Copies T, v i y) - (Ncount 0 T : ℂ) * ((y : ℂ) * f y)) / T := by
    have hs : (starCount α T y : ℂ) * f y = ∑ i : Copies T, v i y := by
      rw [starCount,Complex.ofReal_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : point α T i < y <;> simp [v,hi]
    rw [← hs,M]
    push_cast
    ring
  unfold pair
  simp_rw [he]
  rw [integral_div,integral_sub (integrable_finsetSum _ (fun i _ => hvi i))
    (hy.const_mul _),integral_finsetSum _ (fun i _ => hvi i),integral_const_mul]
  have hv (i : Copies T) : (∫ y, v i y ∂unitMeasure) = ∫ y in point α T i..1, f y := by
    rw [intervalIntegral.integral_of_le (point_mem α T i).2]
    unfold v unitMeasure
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_comm,Ioc_inter_Ioi,max_eq_right (point_mem α T i).1]
  simp_rw [hv]

theorem wave_moment (n m : ℤ) :
    (∫ y, wave n y * wave m y ∂unitMeasure) = if -n = m then 1 else 0 := by
  have h := fourierCoeff_eq_intervalIntegral (T:=1) (fourier m) (-n) 0
  rw [fourierCoeff_fourier] at h
  simpa [wave, Pi.single_apply, intervalIntegral.integral_of_le zero_le_one,
    unitMeasure,smul_eq_mul] using h.symm

theorem wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

theorem int_wave (n : ℤ) :
    (∫ y, wave n y ∂unitMeasure) = if n = 0 then 1 else 0 := by
  simpa [wave_zero] using wave_moment n 0

theorem wave_fract (n : ℤ) (x : ℝ) : wave n (Int.fract x) = wave n x := by
  simp only [wave,AddCircle.coe_fract]

def omega (α : ℝ) (n : ℤ) := 2 * Real.pi * (n : ℝ) * α
def rate (n : ℤ) : ℂ := 2 * Real.pi * Complex.I * (n : ℂ)

theorem reading_wave {α : ℝ} (ha : 0 < α) (T : ℝ) (n : ℤ) :
    reading α T (wave n) = ordinateMode T (omega α n) := by
  have he (x : ℝ) : wave n (Int.fract (α*x)) = ZeroOrdinate.phase (omega α n) x := by
    rw [wave_fract,wave,fourier_coe_apply,ZeroOrdinate.phase]
    congr 1
    unfold omega
    push_cast
    ring
  have ho : omega α n = 0 ↔ n = 0 := by
    simp [omega,ha.ne',Real.pi_ne_zero]
  rw [reading,ordinateMode_eq,ordinateSum,sum_eq_copies,int_wave]
  simp only [point,copyOrdinate,he,ho]
  split <;> simp

theorem rate_ne {n : ℤ} (hn : n ≠ 0) : rate n ≠ 0 := by
  simp [rate,Complex.I_ne_zero,Real.pi_ne_zero,hn]

theorem wave_ac (n : ℤ) (x : ℝ) : HasDerivAt (wave n) (rate n * wave n x) x := by
  unfold wave
  simpa only [rate,Complex.ofReal_one,div_one] using hasDerivAt_fourier (T:=1) n x

theorem wave_ends (n : ℤ) : wave n 1 = wave n 0 := by
  simp [wave,AddCircle.coe_period]

theorem primitive_wave (α T : ℝ) (n : ℤ) :
    rate n * pair (M α T) (wave n) = -reading α T (wave n) := by
  let D := fun x => rate n * wave n x
  have hd : Continuous D := continuous_const.mul (wave_cont n)
  have h1 (x : ℝ) : rate n * (∫ y in x..1, wave n y) = wave n 1 - wave n x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => wave_ac n y)
      (hd.intervalIntegrable _ _)
  have h2 : rate n * (∫ y, (y : ℂ) * wave n y ∂unitMeasure) =
      wave n 1 - ∫ y, wave n y ∂unitMeasure := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u:=fun x : ℝ => (x : ℂ)) (u':=fun _ => (1 : ℂ))
      (v:=wave n) (v':=D) (a:=(0 : ℝ)) (b:=1)
      (fun x _ => Complex.ofRealCLM.hasDerivAt)
      (fun x _ => wave_ac n x) intervalIntegrable_const (hd.intervalIntegrable _ _)
    simp only [D,intervalIntegral.integral_of_le zero_le_one,Complex.ofReal_one,one_mul,
      Complex.ofReal_zero,zero_mul,sub_zero] at h
    rw [← h,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun _ => by ring))
  rw [pair_eq α T ((wave_cont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    ← mul_div_assoc,mul_sub,Finset.mul_sum, mul_left_comm (rate n) (Ncount 0 T : ℂ), h2]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib,reading]
  simp only [Finset.sum_const,Finset.card_univ,card_copies,nsmul_eq_mul]
  ring

theorem reading_ac (α T : ℝ) {h : ℝ → ℝ} (hh : AbsolutelyContinuousOnInterval h 0 1) :
    reading α T (fun x => (h x : ℂ)) =
      -pair (M α T) (fun x => ((deriv h x : ℝ) : ℂ)) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    hh.intervalIntegrable_deriv
  have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hy := hid.integral_mul_deriv_eq_deriv_mul hh
  simp only [deriv_id'',one_mul,zero_mul,sub_zero,
    intervalIntegral.integral_of_le zero_le_one] at hy
  have hp (i : Copies T) : (∫ y in point α T i..1, deriv h y) = h 1 - h (point α T i) := by
    apply AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
    apply hh.mono
    rw [uIcc_of_le (point_mem α T i).2,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left (point_mem α T i).1
  rw [reading,pair_eq α T (f:=fun x => ((deriv h x : ℝ) : ℂ)) hi.ofReal]
  simp_rw [intervalIntegral.integral_ofReal,hp,Complex.ofReal_sub,← Complex.ofReal_mul]
  rw [integral_complex_ofReal,integral_complex_ofReal]
  unfold unitMeasure
  rw [hy,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card_copies,nsmul_eq_mul]
  push_cast
  ring

end RiemannResearch.Analysis.FZInterval
