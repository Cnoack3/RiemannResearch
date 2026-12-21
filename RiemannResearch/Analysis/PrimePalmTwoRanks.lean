import RiemannResearch.Analysis.DyadicPrimePalmDeficit
import RiemannResearch.Analysis.SineGaussianMoment
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.PrimeOrdinatePhaseGram
import RiemannResearch.Analysis.PrimeGramSineProfile
import RiemannResearch.RH.ParetoResidueMovingSineLimit
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.ParetoMellinFiniteGram
import RiemannResearch.Analysis.MontgomeryCauchyGram
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Retaining the second successor in the dyadic first-gap estimate

The Gram inequality is pointwise, with arbitrary real phases, including zero.
The two-rank budget in the application is an input from pair correlation.
See PRIME_PALM_DEFICIT.md for its derivation and the area estimates.
-/

noncomputable section
open Set Filter MeasureTheory Real
namespace RiemannResearch.Analysis.DyadicVoid.TwoRanks

private theorem avg_cos (x : ℝ) :
    (∫ t in (0 : ℝ)..1, cos (x*t)) = sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [intervalIntegral.integral_comp_mul_left cos hx, integral_cos, sinc_of_ne_zero hx]
  simp [div_eq_mul_inv, smul_eq_mul, mul_comm]

private theorem gram_nonneg (a b c x y : ℝ) :
    0 ≤ c^2 + a^2 + b^2 + 2*a*b*cos (x+y) - 2*c*a*cos x - 2*c*b*cos y := by
  rw [cos_add]
  have eq : c^2 + a^2 + b^2 + 2*a*b*(cos x*cos y - sin x*sin y) -
      2*c*a*cos x - 2*c*b*cos y =
      (a*cos x + b*cos y - c)^2 + (a*sin x - b*sin y)^2 := by
    linear_combination -a^2 * sin_sq_add_cos_sq x - b^2 * sin_sq_add_cos_sq y
  rw [eq]
  positivity

/-- A three-vector Gram bound, in radians. No division by a gap. -/
theorem sinc_sq_pair (x y : ℝ) :
    sinc x ^ 2 + sinc y ^ 2 ≤ 1 + |sinc (x + y)| := by
  let a := sinc x
  let b := sinc y
  let c := a^2 + b^2
  have hi : 0 ≤ ∫ t in (0 : ℝ)..1, (c^2 + a^2 + b^2 +
      2*a*b*cos ((x+y)*t) - 2*c*a*cos (x*t) - 2*c*b*cos (y*t)) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    rw [add_mul x y]
    exact gram_nonneg a b c (x*t) (y*t)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, avg_cos, avg_cos, avg_cos] at hi
  have hab : 2*a*b*sinc (x+y) ≤ c*|sinc (x+y)| := by
    calc
      _ ≤ |2*a*b*sinc (x+y)| := le_abs_self _
      _ = 2 * |a| * |b| * |sinc (x+y)| := by simp [abs_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        unfold c
        nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  change c ≤ 1 + |sinc (x+y)|
  by_cases hc : c = 0
  · rw [hc]
    positivity
  have hc' : 0 < c := lt_of_le_of_ne (by unfold c; positivity) (Ne.symm hc)
  apply le_of_mul_le_mul_left _ hc'
  change 0 ≤ c^2 + a^2 + b^2 + 2*a*b*sinc (x+y) - 2*c*a*a - 2*c*b*b at hi
  have hcc : c * c = c * (a^2 + b^2) := rfl
  have he : c = a^2 + b^2 := rfl
  linarith only [hi, hab, hcc, he]

/-- Linearize at r. The square measures the span of two successive gaps. -/
theorem two_gap (x y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    2*r*(sinc x^2 + sinc y^2 - 1) - r^2 ≤ sinc (x+y)^2 := by
  have h := mul_le_mul_of_nonneg_left (sinc_sq_pair x y) hr
  linarith only [h, sq_nonneg (|sinc (x+y)| - r), sq_abs (sinc (x+y))]

/-- A coupling of adjacent phases with equal one-step readings. One may
use a cyclic shift for the finite law, paying the boundary in the budget. -/
theorem coupled_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (x y : Ω → ℝ) (hx : Measurable x) (hy : Measurable y)
    (he : (∫ i, sinc (x i)^2 ∂μ) = ∫ i, sinc (y i)^2 ∂μ)
    {h r : ℝ} (hr : 0 ≤ r)
    (hp : (∫ i, sinc (x i)^2 ∂μ) + (∫ i, sinc (x i + y i)^2 ∂μ) ≤ 1-h) :
    (h + 2*r - r^2) / (1 + 4*r) ≤ 1 - ∫ i, sinc (x i)^2 ∂μ := by
  have hi (w : Ω → ℝ) (hw : Measurable w) : Integrable (fun i => sinc (w i)^2) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun i => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
  have ha := hi x hx
  have hb := hi y hy
  have hc := hi (fun i => x i + y i) (hx.add hy)
  have hsum : Integrable (fun i => sinc (x i)^2 + sinc (y i)^2) μ := ha.add hb
  have hu : Integrable (fun i => sinc (x i)^2 + sinc (y i)^2 - 1) μ :=
    hsum.sub (integrable_const (1 : ℝ))
  have hv : (∫ i, (2*r*(sinc (x i)^2 + sinc (y i)^2 - 1) - r^2) ∂μ) ≤
      ∫ i, sinc (x i + y i)^2 ∂μ :=
    integral_mono ((hu.const_mul (2*r)).sub (integrable_const _)) hc
      (fun i => two_gap (x i) (y i) hr)
  rw [integral_sub (hu.const_mul (2*r)) (integrable_const _), integral_const_mul,
    integral_sub hsum (integrable_const _), integral_add ha hb, ← he] at hv
  simp only [integral_const, probReal_univ, one_smul] at hv
  apply (div_le_iff₀ (by positivity : 0 < 1 + 4*r)).mpr
  linarith only [hv, hp]

/-- At the new split q = 1/3 the single-successor lower bound is -1/18. -/
theorem third_anchor : ((-1/18 : ℝ) + 2*(6/11) - (6/11)^2) / (1 + 4*(6/11)) =
    1607/6930 := by norm_num

/-- The positive cubic term retained from the small-dilation argument.
The hypothesis is the elementary sine estimate for the first lobe. -/
theorem cubic_gain {a w : ℝ} (ha : 0 ≤ a)
    (hd : 3 / 5 * (1 - a) ^ 2 ≤ 2 + w - 3 * a) :
    2/5*(1-a^2)^2 + 1/8*(1-a^2)^3 ≤ 1 + a*w - 2*a^2 := by
  have hb : 0 ≤ (1-a)^4 * (5*a^2+20*a+19) := by positivity
  linarith only [hb, mul_le_mul_of_nonneg_left hd ha]

open PrimeGramCurvature PrimeDeterminantDilation

/-- Any bounded lower test for the weighted sine determinant transfers to
the weighted prime determinant, uniformly down to arbitrarily small q.
Only a linear function of the gap is lost. -/
theorem uniform_minorant :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ T : ℝ in atTop,
      ∀ y q p : ℝ, 0 ≤ y → 0 < q → p ≤ 18 → p*q^2 ≤ shape (y*q) →
        p - (18*A + (18 + B*π^2/3)*y)/log T ≤ rawDet T (y*q)/q^2 := by
  obtain ⟨A,B,hA,hB,h⟩ := two_scale_bound
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop A)] with T ht ht1 hL
  intro y q p hy hq hp hp'
  have hl := log_pos ht1
  have hz := MontgomeryPrimeTrace.primeOnly_two_point_nonneg ht1 (y*q)
  rw [DyadicPrimeSineGap.det_at_gap, Complex.ofReal_re] at hz
  rcases le_total (log T) y with hbig | hsmall
  · apply le_trans _ (div_nonneg hz (sq_nonneg q))
    apply sub_nonpos.mpr
    apply hp.trans
    rw [le_div_iff₀ hl]
    linarith only [hA, hbig, show 0 ≤ B*π^2*y by positivity]
  have hshape : shape (y*q / log T) ≤ π^2/3 * (y/log T) * q^2 := by
    apply (GaussianGapTests.one_sub_sinc_sq_le _).trans
    have hu := div_nonneg hy hl.le
    have hv := (div_le_one hl).mpr hsmall
    calc
      _ = π^2/3 * (y/log T)^2 * q^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show (y/log T)^2 ≤ y/log T by
          nlinarith only [mul_nonneg hu (sub_nonneg.mpr hv)])
          (by positivity)) (sq_nonneg q)
  have hs := mul_le_mul_of_nonneg_left hp'
    (sub_nonneg.mpr ((div_le_one hl).mpr hL) : 0 ≤ 1 - A/log T)
  have h1 := (abs_le.mp (ht (y*q) (mul_nonneg hy hq.le))).1
  have h2 := mul_le_mul_of_nonneg_left hshape hB.le
  have h3 := mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ A/log T*q^2)
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have h4 : 0 ≤ y/log T*q^2 := by positivity
  simp only [div_eq_mul_inv] at hs h1 h2 h3 h4 ⊢
  linarith only [hs, h1, h2, h3, h4]

/-- The limiting small-scale constant given the anchor and cubic gain. -/
theorem shrinking_constant :
    let u : ℝ := 1607/6930
    23089/10000 < 9*u/(1-2*u/5-u^2/16) := by
  norm_num

/-- The unnormalized curvature coefficient of the finite prime sum. -/
def curvature (T : ℝ) : ℝ :=
  4 * π^2 * varianceMass (rows T) (weight T) (freq T)

open scoped Topology in
theorem curvature_limit : Tendsto curvature atTop (𝓝 (π^2/3)) := by
  have hm (j : ℕ) : Tendsto (fun T ↦ moment T j) atTop (𝓝 (1/((j:ℝ)+1))) := by
    obtain ⟨B,_,H⟩ := all_moment_rates
    apply tendsto_sub_nhds_zero_iff.mp
    apply squeeze_zero_norm' _ (Real.tendsto_log_atTop.const_div_atTop (2*B))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    exact H ht j
  have he : curvature = fun T => 4 * π^2 *
      (moment T 0 * moment T 2 - moment T 1 ^ 2) := by
    funext T
    simp [curvature, varianceMass_eq, moment]
  rw [he]
  convert (((hm 0).mul (hm 2)).sub ((hm 1).pow 2)).const_mul (4*π^2) using 2
  norm_num <;> ring

/-- Exact order-four control for the moving determinant under an arbitrary
gap law. The moment bounds for the actual zeros are separate inputs. -/
theorem scaled_second_moment {T q : ℝ} (ht : 1 < T) (hq : 0 < q)
    {μ : Measure ℝ} (h₂ : Integrable (fun y : ℝ => y^2) μ)
    (h₄ : Integrable (fun y : ℝ => y^4) μ)
    (hd : Integrable (fun y => rawDet T (y*q)) μ) :
    0 ≤ curvature T * (∫ y, y^2 ∂μ) - primeProfile T μ q ∧
    curvature T * (∫ y, y^2 ∂μ) - primeProfile T μ q ≤
      π^2/3 * curvature T * q^2 * (∫ y, y^4 ∂μ) := by
  have hw : ∀ n ∈ rows T, 0 ≤ weight T n := fun n _ => row_weight_nonneg ht n
  have hx : ∀ i ∈ rows T, ∀ j ∈ rows T, |freq T i - freq T j| ≤ 1 := by
    intro i hi j hj
    obtain ⟨h₁,h₂'⟩ := row_frequency_bounds ht hi
    obtain ⟨h₃,h₄'⟩ := row_frequency_bounds ht hj
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let d (y : ℝ) := curvature T * y^2 - rawDet T (y*q)/q^2
  have hb (y : ℝ) : 0 ≤ d y ∧ d y ≤ π^2/3 * curvature T * q^2 * y^4 := by
    have hv := finite_loss_bounds hw hx (y*q)
    unfold d curvature
    rw [rawDet_eq_cosPair, finite_pair_split]
    constructor
    · rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < q^2)]
      linarith only [hv.1]
    · rw [show ∀ a b c : ℝ, a - b ≤ c ↔ a - c ≤ b from
        fun a b c => by constructor <;> intro h <;> linarith only [h],
        le_div_iff₀ (by positivity : 0 < q^2)]
      linarith only [hv.2]
  have hi : Integrable d μ := (h₂.const_mul _).sub (hd.div_const _)
  have he : (∫ y, d y ∂μ) = curvature T * (∫ y, y^2 ∂μ) - primeProfile T μ q := by
    unfold d primeProfile
    rw [integral_sub (h₂.const_mul _) (hd.div_const _), integral_const_mul, integral_div]
  rw [← he]
  refine ⟨integral_nonneg fun y => (hb y).1, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi (h₄.const_mul _) fun y => (hb y).2

def tangent (z r : ℝ) : ℝ :=
  (3/2 - z/2 - 1/(6*z) + 2*r - r^2)/(1+4*r)

def strip (z r : ℝ) : ℝ :=
  (tangent z r + tangent (z+1/4) r)/8

/-- Eight chord integrals in the variable z = 1/q. -/
theorem middle_area :
    strip 1 0 + strip (5/4) 0 + strip (3/2) 0 + strip (7/4) (1/20) +
    strip 2 (1/5) + strip (9/4) (3/10) + strip (5/2) (2/5) + strip (11/4) (1/2) =
    1691279 / 1769040 := by
  norm_num [strip, tangent]

/-- Integrate the terms of degrees zero through two in the geometric series. -/
theorem small_area :
    let u : ℝ := 1607/6930
    let b := 2*u/5
    let c := u^2/16
    3*u*(1 + 2*b/3 + 4*c/5 + 8*b^2/15 + 128*b*c/105 + 32*c^2/45) =
      1427030418447045800543 / 1917994772240316000000 := by
  norm_num

/-- The tail uses pi ≥ 157/50 and 1/sqrt 21 ≥ 12/55. -/
theorem large_area :
    (5/6 : ℝ)*(1-1/21+2/63*(4/5)*(157/50)*(12/55)) = 70006 / 86625 := by
  norm_num

/-- Conditional on the weighted common profile and its area. -/
theorem deficit_lt_782_of_overlap {F : ℝ → ℝ} (h : CommonLower F)
    (harea : 1427030418447045800543 / 1917994772240316000000 +
      1691279 / 1769040 + 70006 / 86625 ≤ ∫ q in Ioi (0 : ℝ), F q) :
    ∀ᶠ T in atTop, palmDeficit T < 391/500 := by
  filter_upwards [h.deficit_bound (by norm_num : (0 : ℝ) < 1 / 10000)] with T ht
  have hπ : Real.pi ≤ 355 / 113 := by linarith only [Real.pi_lt_d20]
  have hs := pow_le_pow_left₀ Real.pi_pos.le hπ 2
  linarith only [ht, hs, harea]

namespace OrdinateRows

open RiemannResearch.RH.Pareto RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.RH.Pareto.ResidueMellin MontgomeryPositiveGap

/-- Read the reflected row at prime site p-1, dilating the ordinate only. -/
def entry (q : ℝ) (z : ℂ) (p : ℕ) : ℂ :=
  row ⟨z.re, q*z.im⟩ (p-1)

theorem entry_one (z : ℂ) (p : ℕ) : entry 1 z p = row z (p-1) := by
  simp [entry]

theorem entry_eq {z : ℂ} (hz : z.re = 1/2) {p : ℕ} (hp : p.Prime) (q : ℝ) :
    entry q z p = PrimeOrdinatePhaseGram.column p (q*z.im) := by
  have h : ((p-1 : ℕ) : ℝ) + 1 = p := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, sub_add_cancel]
  simp [entry, row, rootAmplitude, rootPhase, hz, h, PrimeOrdinatePhaseGram.column,
    ZeroOrdinate.phase, mul_comm]

/-- Exact change of weights, before any limit or normalization. -/
theorem tilted_weight {p : ℕ} (hp : p.Prime) (T : ℝ) :
    paretoWeight (p-1) * ((p+1 : ℝ) * log p / log T) = log p / p / log T := by
  have h : ((p-1 : ℕ) : ℝ) + 1 = p := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, sub_add_cancel]
  have h' : ((p-1 : ℕ) : ℝ) + 2 = (p : ℝ) + 1 := by linarith
  rw [paretoWeight, h, h']
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [← mul_div_assoc]
  apply congrArg (fun x : ℝ => x / log T)
  field_simp

def gram (T q : ℝ) (z w : ℂ) : ℂ :=
  ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
    ((paretoWeight (p-1) * ((p+1 : ℝ) * log p / log T) : ℝ) : ℂ) *
      (star (entry q z p) * entry q w p)

theorem gram_eq {z w : ℂ} (hz : z.re = 1/2) (hw : w.re = 1/2) (T q : ℝ) :
    gram T q z w = PrimeOrdinatePhaseGram.gram T (q*z.im) (q*w.im) := by
  unfold gram PrimeOrdinatePhaseGram.gram
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := (Finset.mem_filter.mp hp).2
  rw [tilted_weight h, entry_eq hz h, entry_eq hw h]

def det (T q : ℝ) (z w : ℂ) : ℂ :=
  gram T q z z * gram T q w w - gram T q z w * gram T q w z

/-- Exact equality with the unnormalized moving determinant, even at a tie. -/
theorem det_eq {z w : ℂ} (hz : z.re = 1/2) (hw : w.re = 1/2)
    {T : ℝ} (ht : 1 < T) (q : ℝ) :
    det T q z w = (rawDet T (q * (unfoldingScale T * (w.im-z.im))) : ℂ) := by
  rw [show q * (unfoldingScale T * (w.im-z.im)) =
      unfoldingScale T * (q*w.im - q*z.im) by ring,
    ← pairDet_eq_raw ht, PrimeOrdinatePhaseGram.pairDet, Matrix.det_fin_two,
    det, gram_eq hz hz, gram_eq hw hw, gram_eq hz hw, gram_eq hw hz]
  rfl

/-- RH is used only to put the actual occurrence rows on the critical line. -/
theorem point_on_line (rh : RiemannHypothesis) (T : ℝ) (j : ℕ) (r : ℤ) :
    (ParetoGap.point T j r).re = 1/2 := by
  by_cases h : ParetoGap.inside T j r
  · rw [ParetoGap.point_eq h]
    exact Zeta23.RH_implies_on_line rh
      (ActualZeroOrdinate.mem_cutoff.mp (ParetoGap.label T j r h).1.2).1
  · simp [ParetoGap.point, h]

theorem consecutive (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T)
    (j : ℕ) (r : ℤ) (q : ℝ) :
    det T q (ParetoGap.point T j r) (ParetoGap.point T j (r+1)) =
      (rawDet T (q * ParetoGap.realGap T j r) : ℂ) := by
  rw [det_eq (point_on_line rh _ _ _) (point_on_line rh _ _ _) ht,
    ParetoGap.edge_eq, ParetoGap.realGap]

/-- Compare to the complete square-period Pareto residue determinant,
at the very same moving, unfolded displacement. -/
theorem square_period_compare (rh : RiemannHypothesis) {M : ℕ} (hm : 2 ≤ M)
    {T c : ℝ} (ht : 1 < T) (hc : (M : ℝ) + 1 ≤ c) (hc' : c ≤ 2*((M : ℝ)+1))
    (j : ℕ) (r : ℤ) (q : ℝ)
    (hwin : 2 * π * |q * ParetoGap.realGap T j r| ≤ log ((M : ℝ)+1)) :
    |(det T q (ParetoGap.point T j r) (ParetoGap.point T j (r+1))).re -
      squarePeriodPair M c (q * ParetoGap.realGap T j r)| ≤
      12*π^2/log T * (q * ParetoGap.realGap T j r)^2 + squarePeriodPairError M := by
  rw [consecutive rh ht, Complex.ofReal_re]
  have h := squarePeriod_pair_growingWindow_bound hm hc hc' hwin
    (le_refl |q * ParetoGap.realGap T j r|)
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ _ _).trans
    (add_le_add (uniform_sine_profile_curvature ht _) h)

end OrdinateRows

open RiemannResearch.RH.Pareto MontgomeryPoisson

/-- Each distinct pair of primes can be calibrated separately. With
b = log p - log r, the phase is the cross term of the two-prime minor.
Taking real parts yields its normalized cosine loss. -/
theorem calibrated_minor {b a : ℝ} (hb : b ≠ 0) (ha : 0 < a) (d : ℝ) :
    (∫ x : ℝ, (Real.exp (-2*|x|) : ℂ) *
      (1 - ZeroOrdinate.phase (2*x/(a*b)) (d*b))) =
      ((d^2/(a^2+d^2) : ℝ) : ℂ) := by
  let z (t : ℝ) := (t : ℂ)*Complex.I
  have h (t : ℝ) : Integrable (feature 2 (z t)) :=
    integrable_feature 2 _ (by simp [z])
  have eq (x : ℝ) : (Real.exp (-2*|x|) : ℂ) *
      (1 - ZeroOrdinate.phase (2*x/(a*b)) (d*b)) =
      feature 2 (z 0) x - feature 2 (z (2*d/a)) x := by
    have he : 2*x/(a*b)*(d*b) = x*(2*d/a) := by field_simp <;> ring
    unfold z
    rw [feature_phase, feature_phase, mul_sub]
    simp [ZeroOrdinate.phase, he]
  simp_rw [eq]
  rw [integral_sub (h _) (h _)]
  unfold z
  rw [integral_cauchy, integral_cauchy, ← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  have hd : 0 < a^2+d^2 := by positivity
  have he : 4+(2*d/a)^2 = 4*(a^2+d^2)/a^2 := by field_simp <;> ring
  rw [he]
  field_simp <;> ring

/-- Continuous Pareto probes at the original ordinates, shifted right by
a/2 for integrability. Scaling the two-by-two determinant by a² makes the
Gram diagonal one. -/
theorem mellin_pair {a : ℝ} (ha : 0 < a) (γ : Fin 2 → ℝ) :
    (a : ℂ)^2 * (mellinCauchyGram (fun i => (⟨(1+a)/2, γ i⟩ : ℂ))).det =
      (((γ 1 - γ 0)^2 / (a^2 + (γ 1 - γ 0)^2) : ℝ) : ℂ) := by
  have he (i j : Fin 2) :
      mellinCauchyGram (fun i => (⟨(1+a)/2, γ i⟩ : ℂ)) i j =
        1 / ((a : ℂ) + ((γ i - γ j : ℝ) : ℂ)*Complex.I) := by
    rw [mellinCauchyGram_entry_re_im]
    change 1 / (((((1+a)/2 + (1+a)/2 - 1 : ℝ) : ℂ)) +
      ((γ i - γ j : ℝ) : ℂ)*Complex.I) = _
    rw [show (1+a)/2 + (1+a)/2 - 1 = a by ring]
  rw [Matrix.det_fin_two, he, he, he, he]
  have hprod : ((a : ℂ) + ((γ 0 - γ 1 : ℝ) : ℂ)*Complex.I) *
      ((a : ℂ) + ((γ 1 - γ 0 : ℝ) : ℂ)*Complex.I) =
      ((a^2+(γ 1 - γ 0)^2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -((γ 1 : ℂ) - γ 0)^2 * Complex.I_sq
  simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero, div_mul_div_comm, hprod]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hd : ((a^2+(γ 1 - γ 0)^2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_div]
  field_simp
  push_cast
  ring

/-- Exact bridge from the calibrated prime-ratio phase at an ordinate pair
to the normalized continuous Pareto determinant. -/
theorem minor_to_mellin {b a : ℝ} (hb : b ≠ 0) (ha : 0 < a) (γ : Fin 2 → ℝ) :
    (∫ x : ℝ, (Real.exp (-2*|x|) : ℂ) *
      (1 - ZeroOrdinate.phase (2*x/(a*b)) ((γ 1 - γ 0)*b))) =
      (a : ℂ)^2 * (mellinCauchyGram (fun i => (⟨(1+a)/2, γ i⟩ : ℂ))).det := by
  rw [calibrated_minor hb ha, mellin_pair ha]

open Lean in
run_cmd do
  for decl in [``sinc_sq_pair, ``two_gap, ``coupled_lower, ``third_anchor, ``cubic_gain,
               ``uniform_minorant, ``shrinking_constant,
               ``curvature_limit, ``scaled_second_moment,
               ``minor_to_mellin, ``OrdinateRows.consecutive, ``OrdinateRows.square_period_compare,
               ``middle_area, ``small_area, ``large_area, ``deficit_lt_782_of_overlap] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.DyadicVoid.TwoRanks
