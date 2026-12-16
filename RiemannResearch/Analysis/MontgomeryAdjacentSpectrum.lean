import RiemannResearch.Analysis.MontgomeryAdjacentPrimitive
import RiemannResearch.Analysis.MontgomeryAdjacentReverse
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.MontgomeryDyadicWidthCriterion
import RiemannResearch.Analysis.ZeroSumFilter
import RiemannResearch.Analysis.PositiveGapFourierTruncation
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# A one-sided bounded-frequency test of the actual ordinate sum

The three nested width primitives smooth the two corners, and the extra
dyadic difference cancels the leading Fourier term. Above the cutoff
the actual signed contribution has the favorable sign. The small-width
primitive controls its absolute mass with a cubic gain in the cutoff.
The finitely truncated arithmetic comparison remains open.
-/
noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate

namespace AdjacentSmooth
open MarkedFourierTail TentFourierInversion PositiveGapFourierTruncation
open TentSpectralPairing (transform_sinc)

def freq (ξ : ℝ) := 2*Real.pi*ξ

def cubic (r ξ : ℝ) := P3 (fun s => tentTransform s ξ) r

theorem cubic_zero (r : ℝ) : cubic r 0 = r^5/60 := by
  simpa only [cubic,tentTransform,if_true] using P3_sq r

private theorem integrate_step {f g : ℝ → ℝ} (hf : Continuous f) (h0 : g 0 = 0)
    (h : ∀ x, HasDerivAt g (f x) x) : P f = g := by
  funext r
  rw [P,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=g)
    (fun x _ => h x) (hf.intervalIntegrable 0 r),h0,sub_zero]

theorem cubic_formula {ξ : ℝ} (hξ : ξ ≠ 0) (r : ℝ) :
    cubic r ξ = r^3/(3*freq ξ^2) - 2*r/freq ξ^4 +
      2*Real.sin (freq ξ*r)/freq ξ^5 := by
  let w := freq ξ
  have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
  have e : (fun s => tentTransform s ξ) =
      fun s => (2-2*Real.cos (w*s))/w^2 := by
    funext s
    rw [tentTransform,if_neg hξ,div_pow,Real.sin_sq_eq_half_sub,
      show 2*(Real.pi*s*ξ) = w*s by unfold w freq; ring]
    rw [show w^2 = 4*(Real.pi*ξ)^2 by unfold w freq; ring]
    ring
  have ds (x : ℝ) : HasDerivAt (fun u => Real.sin (w*u)) (Real.cos (w*x)*w) x := by
    simpa using ((hasDerivAt_id' x).const_mul w).sin
  have dc (x : ℝ) : HasDerivAt (fun u => Real.cos (w*u)) (-Real.sin (w*x)*w) x := by
    simpa using ((hasDerivAt_id' x).const_mul w).cos
  have a : P (fun s => (2-2*Real.cos (w*s))/w^2) =
      fun s => 2*s/w^2 - 2*Real.sin (w*s)/w^3 := by
    refine integrate_step (by fun_prop) (by simp) fun x => ?_
    convert (((hasDerivAt_id' x).const_mul 2).div_const (w^2)).sub
      (((ds x).const_mul 2).div_const (w^3)) using 1
    all_goals first | rfl | field_simp [hw]
  have b : P (fun s => 2*s/w^2 - 2*Real.sin (w*s)/w^3) =
      fun s => s^2/w^2 - (2-2*Real.cos (w*s))/w^4 := by
    refine integrate_step (by fun_prop) (by simp) fun x => ?_
    convert (((hasDerivAt_id' x).pow 2).div_const (w^2)).sub
      ((((dc x).const_mul 2).const_sub 2).div_const (w^4)) using 1
    all_goals first | rfl | (field_simp [hw]; ring)
  have c : P (fun s => s^2/w^2 - (2-2*Real.cos (w*s))/w^4) =
      fun s => s^3/(3*w^2) - 2*s/w^4 + 2*Real.sin (w*s)/w^5 := by
    refine integrate_step (by fun_prop) (by simp) fun x => ?_
    convert ((((hasDerivAt_id' x).pow 3).div_const (3*w^2)).sub
      (((hasDerivAt_id' x).const_mul 2).div_const (w^4))).add
      (((ds x).const_mul 2).div_const (w^5)) using 1
    all_goals first | rfl | (field_simp [hw]; ring)
  rw [cubic,P3,e,a,b,c]

def multiplier (r ξ : ℝ) := cubic (4*r) ξ - 20*cubic (2*r) ξ + 96*cubic r ξ

theorem multiplier_zero (r : ℝ) : multiplier r 0 = 8*r^5 := by
  rw [multiplier,cubic_zero,cubic_zero,cubic_zero]
  ring

theorem multiplier_eq {ξ : ℝ} (hξ : ξ ≠ 0) (r : ℝ) :
    multiplier r ξ =
    (2 / freq ξ^4) * (-60*r + (Real.sin (freq ξ*(4*r)) -
      20*Real.sin (freq ξ*(2*r)) + 96*Real.sin (freq ξ*r))/freq ξ) := by
  have hw : freq ξ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
  rw [multiplier,cubic_formula hξ,cubic_formula hξ,cubic_formula hξ]
  field_simp
  ring

theorem multiplier_tail {r ξ : ℝ} (hr : 0 < r) (h : 2 ≤ |freq ξ| * r) :
    -(240*r/freq ξ^4) ≤ multiplier r ξ ∧ multiplier r ξ ≤ 0 := by
  have hw : 0 < |freq ξ| := pos_of_mul_pos_left (by linarith only [h] :
    0 < |freq ξ| * r) hr.le
  have hx : ξ ≠ 0 := by intro he; simp [freq,he] at hw
  let z := Real.sin (freq ξ*(4*r)) - 20*Real.sin (freq ξ*(2*r)) + 96*Real.sin (freq ξ*r)
  have hz : |z| ≤ 117 := by
    unfold z
    apply abs_le.mpr
    constructor <;> linarith only [Real.neg_one_le_sin (freq ξ*(4*r)),
      Real.sin_le_one (freq ξ*(4*r)),Real.neg_one_le_sin (freq ξ*(2*r)),
      Real.sin_le_one (freq ξ*(2*r)),Real.neg_one_le_sin (freq ξ*r),Real.sin_le_one (freq ξ*r)]
  have hd : |z/freq ξ| ≤ 60*r := by
    rw [abs_div,div_le_iff₀ hw]
    linarith only [hz,h]
  have hn : 0 ≤ 2/freq ξ^4 := by positivity
  rw [multiplier_eq hx]
  have h1 := (abs_le.mp hd).1
  have h2 := (abs_le.mp hd).2
  unfold z at h1 h2
  constructor
  · rw [show -(240*r/freq ξ^4) = 2/freq ξ^4 * (-(120*r)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [h1]) hn
  · exact mul_nonpos_of_nonneg_of_nonpos hn (by linarith only [h2])

theorem cubic_nonneg {r : ℝ} (hr : 0 ≤ r) (ξ : ℝ) : 0 ≤ cubic r ξ := by
  have hc : Continuous (fun s => tentTransform s ξ) := by
    simp_rw [transform_sinc]
    fun_prop
  have h := P3_le (f:=fun _ => 0) continuous_const hc hr fun s _ => tentTransform_nonneg s ξ
  simpa only [cubic,P3_const,mul_zero,zero_div] using h

theorem cubic_lower {q ξ : ℝ} (hq : 0 < q) (h : 6 ≤ |freq ξ| * q) :
    q^3/(4*freq ξ^2) ≤ cubic q ξ := by
  have hw : 0 < |freq ξ| := pos_of_mul_pos_left
    (by linarith only [h] : 0 < |freq ξ| * q) hq.le
  have hx : ξ ≠ 0 := by intro he; simp [freq,he] at hw
  have hs : |Real.sin (freq ξ*q) / freq ξ| ≤ q/6 := by
    rw [abs_div,div_le_iff₀ hw]
    linarith only [Real.abs_sin_le_one (freq ξ*q),h]
  have he : 36 ≤ freq ξ^2*q^2 := by
    simpa only [mul_pow,sq_abs,show (6:ℝ)^2 = 36 by norm_num] using
      pow_le_pow_left₀ (by norm_num) h 2
  have hw' := abs_pos.mp hw
  have h4 : 0 < freq ξ^4 := by positivity
  rw [cubic_formula hx]
  apply (mul_le_mul_iff_left₀ h4).mp
  rw [show q^3/(4*freq ξ^2)*freq ξ^4 = freq ξ^2*q^3/4 by field_simp,
    show (q^3/(3*freq ξ^2)-2*q/freq ξ^4 + 2*Real.sin (freq ξ*q)/freq ξ^5)*freq ξ^4 =
      freq ξ^2*q^3/3 - 2*q + 2*(Real.sin (freq ξ*q)/freq ξ) by field_simp]
  linarith only [mul_le_mul_of_nonneg_right he hq.le,(abs_le.mp hs).1,hq]

/-- Compare the fourth order tail with a confined-width triangle average.
This avoids any assumption on the spacings of the actual ordinates. -/
theorem tail_comparison {r B ξ : ℝ} (hr : 0 < r) (hb : 0 < B)
    (hbr : 2 ≤ 2 * Real.pi * B * r) (hx : B ≤ |ξ|) :
    -(30*r*B*cubic (1/B) ξ) ≤ multiplier r ξ ∧ multiplier r ξ ≤ 0 := by
  have ha : 2*Real.pi*B ≤ |freq ξ| := by
    rw [freq,abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have ht := multiplier_tail hr (hbr.trans (mul_le_mul_of_nonneg_right ha hr.le))
  refine ⟨le_trans (neg_le_neg ?_) ht.1,ht.2⟩
  have hu : 6*B ≤ |freq ξ| := by
    linarith only [ha,mul_le_mul_of_nonneg_right Real.pi_gt_three.le hb.le]
  have hw : freq ξ ≠ 0 := abs_pos.mp ((by positivity : 0 < 6*B).trans_le hu)
  have hm : 6 ≤ |freq ξ| * (1/B) := by rw [← mul_div_assoc,mul_one]; exact (le_div_iff₀ hb).mpr hu
  have he := cubic_lower (by positivity : 0 < 1/B) hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (show 0 ≤ 30*r*B by positivity))
  have hl : (6*B)^2 ≤ freq ξ^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hu 2
  have hw2 := sq_pos_of_ne_zero hw
  have hw4 : 0 < freq ξ^4 := by positivity
  rw [show 30*r*B*((1/B)^3/(4*freq ξ^2)) = 30*r/(4*B^2*freq ξ^2) by field_simp]
  rw [div_le_div_iff₀ hw4 (by positivity)]
  have h1 : 32*B^2 ≤ freq ξ^2 := by linarith only [hl,sq_nonneg B]
  linarith only [mul_le_mul_of_nonneg_left h1
    (show 0 ≤ r*freq ξ^2 by positivity)]

private structure Represents (g : ℝ → ℝ) (k : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous g
  meas : Measurable (Function.uncurry k)
  nonneg : ∀ s ξ, 0 ≤ s → 0 ≤ k s ξ
  value : ∀ s, 0 ≤ s → Integrable (k s) ∧ (∫ ξ, k s ξ) = g s

private theorem measurableP {k : ℝ → ℝ → ℝ} (hk : Measurable (Function.uncurry k)) :
    Measurable (fun z : ℝ × ℝ => P (fun s => k s z.2) z.1) := by
  let A := {z : (ℝ × ℝ) × ℝ | 0 < z.2 ∧ z.2 ≤ z.1.1}
  let B := {z : (ℝ × ℝ) × ℝ | z.1.1 < z.2 ∧ z.2 ≤ 0}
  let H := fun z : (ℝ × ℝ) × ℝ => k z.2 z.1.2
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
  have hB : MeasurableSet B :=
    (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hH : Measurable H := hk.comp (show Measurable
    (fun z : (ℝ × ℝ) × ℝ => (z.2,z.1.2)) by fun_prop)
  have hp (S : Set ((ℝ × ℝ) × ℝ)) (hs : MeasurableSet S) :
      Measurable (fun z : ℝ × ℝ => ∫ t : ℝ, S.indicator H (z,t)) :=
    ((hH.indicator hs).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  have eq (z : ℝ × ℝ) : P (fun s => k s z.2) z.1 =
      (∫ t : ℝ, A.indicator H (z,t)) - ∫ t : ℝ, B.indicator H (z,t) := by
    rw [P,intervalIntegral,← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [eq]
  exact (hp A hA).sub (hp B hB)

private theorem Represents.integrate {g : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (h : Represents g k) :
    Represents (P g) (fun r ξ => P (fun s => k s ξ) r) := by
  refine ⟨contP h.cont, measurableP h.meas, ?_, ?_⟩
  · exact fun r ξ hr => intervalIntegral.integral_nonneg hr (fun s hs => h.nonneg s ξ hs.1)
  intro r hr
  let μ := volume.restrict (Ioc (0:ℝ) r)
  have hh : ∀ᵐ s ∂μ, 0 ≤ s :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hs => hs.1.le)
  have hi : Integrable (Function.uncurry k) (μ.prod volume) := by
    apply (integrable_prod_iff h.meas.aestronglyMeasurable).mpr
    refine ⟨hh.mono (fun s hs => (h.value s hs).1), ?_⟩
    have hi' : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      (h.cont.intervalIntegrable 0 r)
    apply hi'.congr
    filter_upwards [hh] with s hs
    change g s = ∫ t, ‖k s t‖
    simp only [Real.norm_eq_abs,abs_of_nonneg (h.nonneg s _ hs)]
    exact (h.value s hs).2.symm
  simp only [P,intervalIntegral.integral_of_le hr]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f:=k) hi]
  exact integral_congr_ae (hh.mono fun s hs => (h.value s hs).2)

/-- Exact spectral identity with the whole uncentered sum. -/
theorem cubic_actual {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    Integrable (fun ξ => cubic r ξ * (projectedZeroPower T ξ / unfoldedLength T)) ∧
    (∫ ξ, cubic r ξ * (projectedZeroPower T ξ / unfoldedLength T)) =
      P3 (unfoldedWindowEnergy T) r := by
  let k := fun s ξ => tentTransform s ξ * (projectedZeroPower T ξ / unfoldedLength T)
  have h : Represents (unfoldedWindowEnergy T) k := by
    refine ⟨contE T, ?_, fun s ξ _ => mul_nonneg (tentTransform_nonneg _ _)
      (div_nonneg (sq_nonneg _) (unfoldedLength_pos ht).le), ?_⟩
    · have hc : Continuous (projectedZeroPower T) := by
        unfold projectedZeroPower GaussianSpectralWindows.amplitude GaussianSpectralWindows.phase
        fun_prop
      change Measurable (fun z : ℝ × ℝ => k z.1 z.2)
      unfold k
      simp_rw [transform_sinc]
      exact Continuous.measurable (by fun_prop)
    · intro s hs
      simp only [k,← mul_div_assoc]
      refine ⟨(zeroPower_integrable T s).div_const _, ?_⟩
      rw [integral_div]
      exact full_power_physical ht hs
  have h3 := h.integrate.integrate.integrate.value r hr
  simpa only [k,P3,P,cubic,intervalIntegral.integral_mul_const] using h3

def density (T r ξ : ℝ) :=
  multiplier r ξ * (projectedZeroPower T ξ / unfoldedLength T)

def prediction (r : ℝ) :=
  P3 sineWindowEnergy (4*r) - 20*P3 sineWindowEnergy (2*r) + 96*P3 sineWindowEnergy r

theorem full_identity {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    Integrable (density T r) ∧
      (∫ ξ, density T r ξ) - prediction r = test T r := by
  obtain ⟨ha,ha'⟩ := cubic_actual ht (show 0 ≤ 4*r by positivity)
  obtain ⟨hb,hb'⟩ := cubic_actual ht (show 0 ≤ 2*r by positivity)
  obtain ⟨hc,hc'⟩ := cubic_actual ht hr
  have he (ξ : ℝ) : density T r ξ =
      cubic (4*r) ξ * (projectedZeroPower T ξ / unfoldedLength T) -
      20*(cubic (2*r) ξ * (projectedZeroPower T ξ / unfoldedLength T)) +
      96*(cubic r ξ * (projectedZeroPower T ξ / unfoldedLength T)) := by
    unfold density multiplier
    ring
  rw [show density T r = _ from funext he]
  refine ⟨(ha.sub (hb.const_mul 20)).add (hc.const_mul 96),?_⟩
  have hab : Integrable (fun ξ => cubic (4*r) ξ * (projectedZeroPower T ξ / unfoldedLength T) -
      20*(cubic (2*r) ξ * (projectedZeroPower T ξ / unfoldedLength T))) := ha.sub (hb.const_mul 20)
  rw [integral_add hab (hc.const_mul 96), integral_sub ha
    (hb.const_mul 20),integral_const_mul,integral_const_mul,ha',hb',hc']
  unfold prediction test
  rw [F_eq,F_eq,F_eq]
  ring

def bandScore (T r B : ℝ) :=
  (∫ ξ in {x : ℝ | B ≤ |x|}ᶜ, density T r ξ) - prediction r

theorem tail_identity {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (B : ℝ) :
    test T r = bandScore T r B + ∫ ξ in {x : ℝ | B ≤ |x|}, density T r ξ := by
  obtain ⟨hi,he⟩ := full_identity ht hr.le
  have hm : MeasurableSet {x : ℝ | B ≤ |x|} :=
    measurableSet_le measurable_const measurable_id.abs
  unfold bandScore
  rw [← he,← integral_add_compl hm hi]
  ring

private theorem mass_small {T B : ℝ} (ht : 1 < T) (hb : 1 ≤ B) :
    P3 (unfoldedWindowEnergy T) (1/B) ≤
      (1/B)^3*((1/B)*unfoldedWindowEnergy T 1)/6 := by
  have hB := zero_lt_one.trans_le hb
  have hu : 1/B ≤ 1 := by rw [div_le_iff₀ hB]; simpa
  have hs := unfoldedWindowEnergy_scale_le ht (show 0 ≤ 1/B by positivity) hu 1
  rw [mul_one] at hs
  rw [← P3_const]
  exact P3_le (contE T) continuous_const (by positivity)
    (fun _ hx => (unfoldedWindowEnergy_mono T ht hx.2).trans hs)

/-- The omitted signed part is nonpositive. Its size costs just the
observed width-one moment times 5r/B³. All outer frequencies are included. -/
theorem band_bounds {T r B : ℝ} (ht : 1 < T) (hr : 0 < r)
    (hb : 1 ≤ B) (hbr : 2 ≤ 2 * Real.pi * B * r) :
    0 ≤ bandScore T r B - test T r ∧
    bandScore T r B - test T r ≤ 5*r*unfoldedWindowEnergy T 1 / B^3 := by
  let S := {x : ℝ | B ≤ |x|}
  have hm : MeasurableSet S := measurableSet_le measurable_const measurable_id.abs
  have hB := zero_lt_one.trans_le hb
  let p := fun ξ => projectedZeroPower T ξ / unfoldedLength T
  have hp (ξ : ℝ) : 0 ≤ p ξ := div_nonneg (sq_nonneg _) (unfoldedLength_pos ht).le
  have hd := (full_identity ht hr.le).1
  obtain ⟨hi,he⟩ := cubic_actual ht (show 0 ≤ 1/B by positivity)
  let g := fun ξ => 30*r*B*(cubic (1/B) ξ * p ξ)
  have hg : Integrable g := hi.const_mul (30*r*B)
  have hn (ξ : ℝ) : 0 ≤ g ξ :=
    mul_nonneg (by positivity) (mul_nonneg (cubic_nonneg (by positivity) ξ) (hp ξ))
  have h1 : (∫ ξ in S, density T r ξ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hm] with ξ hξ
    exact mul_nonpos_of_nonpos_of_nonneg (tail_comparison hr hB hbr hξ).2 (hp ξ)
  have h2 : -(∫ ξ in S, density T r ξ) ≤ ∫ ξ, g ξ := by
    rw [← integral_neg]
    refine le_trans (b := ∫ ξ in S, g ξ) ?_ (setIntegral_le_integral hg
      (ae_of_all _ hn))
    apply integral_mono_ae hd.neg.integrableOn hg.integrableOn
    filter_upwards [ae_restrict_mem hm] with ξ hξ
    have h := mul_le_mul_of_nonneg_right (tail_comparison hr hB hbr hξ).1 (hp ξ)
    rw [neg_mul, mul_assoc (30*r*B)] at h
    exact neg_le.mp h
  have h3 : (∫ ξ, g ξ) ≤ 5*r*unfoldedWindowEnergy T 1 / B^3 := by
    unfold g p
    rw [integral_const_mul,he]
    refine (mul_le_mul_of_nonneg_left (mass_small ht hb) (by positivity : 0 ≤ 30*r*B)).trans_eq ?_
    field_simp
    ring
  rw [tail_identity ht hr B, show ∀ a b : ℝ, a-(a+b) = -b from fun a b => by ring]
  exact ⟨neg_nonneg.mpr h1,h2.trans h3⟩

theorem band_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ r B : ℝ, 0 < r → 1 ≤ B → 2 ≤ 2 * Real.pi * B * r →
      0 ≤ bandScore T r B - test T r ∧ bandScore T r B - test T r ≤ C*r/B^3 := by
  obtain ⟨C,hc,h⟩ := energy_envelope
  refine ⟨10*C,by positivity,?_⟩
  filter_upwards [h 1 zero_le_one,eventually_gt_atTop (1:ℝ)] with T hu ht
  intro r B hr hb hbr
  obtain ⟨h1,h2⟩ := band_bounds ht hr hb hbr
  have hp : 0 < B := zero_lt_one.trans_le hb
  exact ⟨h1,h2.trans (div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left hu hr.le]) (by positivity))⟩

/-- One fixed band per rational width and tolerance. The model in the
score is the full one, so no separate limiting assertion at ξ=0 enters. -/
def BandTest : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
    ∃ B : ℝ, 1 ≤ B ∧ 2 ≤ 2*Real.pi*B*q ∧ ∀ᶠ T : ℝ in atTop, bandScore T q B ≤ ε

theorem band_iff_test : BandTest ↔ Vanishing test := by
  constructor
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    obtain ⟨B,hb,hbr,h⟩ := h q hq ε he
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T hu ht
    exact (sub_nonneg.mp (band_bounds ht hr hb hbr).1).trans hu
  intro h q hq ε he
  obtain ⟨C,hc,hC⟩ := band_uniform
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  let B : ℝ := max 1 (max (1/(q:ℝ)) (2*C*q/ε))
  have hb : 1 ≤ B := le_max_left _ _
  have hp := zero_lt_one.trans_le hb
  have hbq : 1 ≤ B*q := (div_le_iff₀ hr).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hbr : 2 ≤ 2*Real.pi*B*q := by
    linarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left hbq Real.pi_pos.le]
  have hb3 : B ≤ B^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg B)]
  have hε : C*q/B^3 ≤ ε/2 := by
    have h1 : 2*C*q/ε ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ he] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1,mul_le_mul_of_nonneg_right hb3 he.le]
  refine ⟨B,hb,hbr,?_⟩
  filter_upwards [hC,h q hq _ (half_pos he)] with T hu hv
  linarith only [(hu _ _ hr hb hbr).2,hε,hv]

theorem band_iff_adjacent : BandTest ↔ Vanishing adjacentResidual :=
  band_iff_test.trans test_iff_adjacent

theorem adjacent_of_band (h : BandTest) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => adjacentResidual T r) atTop (𝓝 0) :=
  adjacent_limit (band_iff_test.mp h) hr

theorem pcc_counts_of_band (h : BandTest) :
    PositiveGapPCC ∧ ActualZeroCollisionCertificate.GLSSCountAsymptotics :=
  pcc_counts_of_adjacent (band_iff_adjacent.mp h)

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.multiplier_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiplier_tail

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.full_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_identity

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.band_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_bounds

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.band_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_uniform

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.band_iff_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_iff_adjacent

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.adjacent_of_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjacent_of_band

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.pcc_counts_of_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_band

end AdjacentSmooth
end RiemannResearch.Analysis.MontgomeryPrimeTrace
