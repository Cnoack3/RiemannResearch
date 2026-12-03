import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.ActualZeroCriticalLineTailFraction
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualRightStripLogSaving
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.ZeroSummability
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Counting off-line labels with signed prime contour moments

Use one factor for each analytic occurrence. The signed contour at the
negative powers of 2 supplies the power sums; Newton's identities recover
the coefficients. The argument principle gives the constant circle Fourier
coefficient. Pullback to the 2-coordinate of the product Haar prime torus
leaves this coefficient unchanged. The uniform estimate in
`UniformRadialBound` is equivalent to density one on the critical line.
Selberg's bound controls positive horizontal displacements away from the
microscopic endpoint. The endpoint estimate is an arithmetic hypothesis.

The argument-principle calculation uses Mathlib's complex Cauchy integral.
Newton's identities are instantiated from MvPolynomial.mul_esymm_eq_sum.
-/

noncomputable section
open Filter Metric Set Complex Zeta23
open scoped Topology BigOperators Interval

namespace RiemannResearch.Analysis.SignedPrimeRadialCount
open ActualZeroOrdinate

def root (ρ : ℂ) : ℂ :=
  Complex.exp ((-(Real.log 2) : ℂ) * (ρ - 1 / 2))

theorem root_norm (ρ : ℂ) :
    ‖root ρ‖ = Real.exp (-(Real.log 2) * (ρ.re - 1 / 2)) := by
  rw [root, Complex.norm_exp]
  congr 1
  have hhalf : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num
  simp only [Complex.mul_re, Complex.sub_re, hhalf, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]

theorem root_inside_iff (ρ : ℂ) :
    ‖root ρ‖ < 1 ↔ 1 / 2 < ρ.re := by
  rw [root_norm, Real.exp_lt_one_iff]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h
    by_contra! hle
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr hp.le) (sub_nonpos.mpr hle))) h
  · intro h
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (sub_pos.mpr h)

theorem signed_power_sum {A T : ℝ}
    (hA : 0 < A) (hAT : A ≤ T) (hbase : cutoff A = ∅)
    (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (k : ℕ) :
    primeRectangleAmplitude A T (-(k : ℝ) * Real.log 2) =
      ∑ c : Copies T, root c.1.1 ^ k := by
  rw [primeRectangleAmplitude_eq_raw hA hAT hbase hgood, landauSum, sum_eq_copies]
  apply Finset.sum_congr rfl
  intro c _
  rw [root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

def elementary (T : ℝ) (k : ℕ) : ℂ :=
  MvPolynomial.aeval (fun c : Copies T => root c.1.1) (MvPolynomial.esymm (Copies T) ℂ k)

theorem signed_newton {A T : ℝ}
    (hA : 0 < A) (hAT : A ≤ T) (hbase : cutoff A = ∅)
    (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (k : ℕ) :
    (k : ℂ) * elementary T k =
      (-1 : ℂ) ^ (k + 1) *
        ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
          (-1 : ℂ) ^ a.1 * elementary T a.1 *
            primeRectangleAmplitude A T (-(a.2 : ℝ) * Real.log 2) := by
  classical
  simp_rw [signed_power_sum hA hAT hbase hgood]
  have h := congrArg (MvPolynomial.aeval (fun c : Copies T => root c.1.1))
    (MvPolynomial.mul_esymm_eq_sum (Copies T) ℂ k)
  simpa [elementary, MvPolynomial.psum, map_sum] using h

def polyValue (T : ℝ) (z : ℂ) : ℂ :=
  ∏ c : Copies T, (z - root c.1.1)

def radialCoefficient (T r : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (∮ z in C(0, r), logDeriv (polyValue T) z)

def regularRadius (T r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ ∀ c : Copies T, ‖root c.1.1‖ ≠ r

private theorem oneRootIntegral {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ ≠ r) :
    (∮ z in C(0, r), (z - a)⁻¹) =
      if ‖a‖ < r then 2 * (Real.pi : ℂ) * Complex.I else 0 := by
  by_cases hin : ‖a‖ < r
  · rw [if_pos hin]
    exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hin)
  · rw [if_neg hin]
    have hout : r < ‖a‖ := lt_of_le_of_ne (le_of_not_gt hin) ha.symm
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z-a)⁻¹) (closedBall 0 r) := by
      have hsub : DifferentiableOn ℂ (fun z : ℂ => z - a) (closedBall 0 r) :=
        differentiableOn_id.sub (differentiableOn_const a)
      apply hsub.inv
      intro z hz
      apply sub_ne_zero.mpr
      rintro rfl
      exact hout.not_ge (by simpa [Metric.mem_closedBall] using hz)
    exact (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le

theorem radialCoefficient_eq_count {T r : ℝ} (hr : regularRadius T r) :
    radialCoefficient T r = ∑ c : Copies T, if ‖root c.1.1‖ < r then (1 : ℂ) else 0 := by
  classical
  have hn (c : Copies T) : root c.1.1 ∉ sphere (0 : ℂ) r := by
    simpa [Metric.mem_sphere] using hr.2.2 c
  have hsum : EqOn (logDeriv (polyValue T))
      (fun z => ∑ c : Copies T, (z - root c.1.1)⁻¹) (sphere (0 : ℂ) r) := by
    intro z hz
    unfold polyValue
    rw [logDeriv_prod (f := fun c : Copies T => fun w : ℂ => w - root c.1.1)
      (fun c _ => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (hn c)))
      (fun c _ => differentiableAt_id.sub_const _)]
    apply Finset.sum_congr rfl
    intro c _
    have hd : HasDerivAt (fun w : ℂ => w - root c.1.1) 1 z :=
      (hasDerivAt_id z).sub_const _
    rw [logDeriv_apply, hd.deriv, one_div]
  have hci (c : Copies T) : CircleIntegrable (fun z : ℂ => (z-root c.1.1)⁻¹) 0 r :=
    circleIntegrable_sub_inv_iff.mpr (Or.inr (by simpa [abs_of_pos hr.1] using hn c))
  rw [radialCoefficient, circleIntegral.integral_congr hr.1.le hsum,
    circleIntegral.integral_fun_sum (fun c _ => hci c), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [oneRootIntegral hr.1 (hr.2.2 c)]
  split_ifs
  · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
  · exact mul_zero _

/-- The argument-principle coefficient is real and nonnegative, even when
several analytic occurrences share an ordinate. -/
theorem radialCoefficient_re_nonneg {T r : ℝ} (hr : regularRadius T r) :
    0 ≤ (radialCoefficient T r).re := by
  classical
  rw [radialCoefficient_eq_count hr, Complex.re_sum]
  exact Finset.sum_nonneg fun c _ => by split_ifs <;> norm_num

theorem radialCoefficient_im_eq_zero {T r : ℝ} (hr : regularRadius T r) :
    (radialCoefficient T r).im = 0 := by
  classical
  rw [radialCoefficient_eq_count hr, Complex.im_sum]
  exact Finset.sum_eq_zero fun c _ => by split_ifs <;> rfl

/-- No absolute-value loss is incurred in passing from the real contour
coefficient to its complex norm. -/
theorem norm_radialCoefficient_eq_re {T r : ℝ} (hr : regularRadius T r) :
    ‖radialCoefficient T r‖ = (radialCoefficient T r).re := by
  have he : radialCoefficient T r = ((radialCoefficient T r).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [radialCoefficient_im_eq_zero hr]
  calc
    ‖radialCoefficient T r‖ = ‖((radialCoefficient T r).re : ℂ)‖ := congrArg norm he
    _ = |(radialCoefficient T r).re| := Complex.norm_real _
    _ = (radialCoefficient T r).re := abs_of_nonneg (radialCoefficient_re_nonneg hr)

/-- This is a fixed-height statement. The radius threshold can depend on T. -/
theorem eventually_radialCoefficient {T : ℝ} :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), regularRadius T r ∧
      radialCoefficient T r = (rightStrictTail T 0 : ℂ) := by
  classical
  have hlt : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  have hpos : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hall : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ c : Copies T,
      ‖root c.1.1‖ ≠ r ∧ (‖root c.1.1‖ < r ↔ ‖root c.1.1‖ < 1) := by
    apply Filter.eventually_all.mpr
    intro c
    by_cases hc : ‖root c.1.1‖ < 1
    · have he : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖root c.1.1‖ < r :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hc)
      exact he.mono fun r h => ⟨h.ne, iff_of_true h hc⟩
    · filter_upwards [hlt] with r hr
      have h := hr.trans_le (le_of_not_gt hc)
      exact ⟨h.ne', iff_of_false (not_lt_of_ge h.le) hc⟩
  filter_upwards [hpos, hlt, hall] with r hp hl h
  have hreg : regularRadius T r := ⟨hp, hl, fun c => (h c).1⟩
  refine ⟨hreg, ?_⟩
  rw [radialCoefficient_eq_count hreg, rightStrictTail, realSum_eq_copies, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro c _
  have he := (h c).2.trans (root_inside_iff c.1.1)
  by_cases hc : 1 / 2 < c.1.1.re
  · rw [if_pos (he.mpr hc), add_zero, if_pos hc, Complex.ofReal_one]
  · rw [if_neg (fun hlt => hc (he.mp hlt)), add_zero, if_neg hc, Complex.ofReal_zero]

theorem eventually_twice_radial_eq_offline (T : ℝ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), 2 * (radialCoefficient T r).re =
      (Ncount 0 T : ℝ) - (N0 0 T : ℝ) := by
  filter_upwards [eventually_radialCoefficient (T := T)] with r h
  rw [h.2, Complex.ofReal_re, ← strictTail_eq_twice_right T 0 le_rfl]
  linarith only [strictTail_zero_add_onLineCount T]

/-- The strict displacement corresponding to the regular radius `2^(-d)`.
The sum runs over all copies, including repeated ordinates and multiple zeros. -/
theorem radialCoefficient_at_cut {T d : ℝ}
    (hr : regularRadius T (Real.exp (-(Real.log 2) * d))) :
    (radialCoefficient T (Real.exp (-(Real.log 2) * d))).re = rightStrictTail T d := by
  classical
  rw [radialCoefficient_eq_count hr, Complex.re_sum, rightStrictTail, realSum_eq_copies]
  apply Finset.sum_congr rfl
  intro c _
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : ‖root c.1.1‖ < Real.exp (-(Real.log 2) * d) ↔ 1 / 2 + d < c.1.1.re := by
    rw [root_norm, Real.exp_lt_exp, neg_mul, neg_mul, neg_lt_neg_iff,
      mul_lt_mul_iff_right₀ hp]
    constructor <;> intro h <;> linarith
  by_cases hc : 1 / 2 + d < c.1.1.re
  · rw [if_pos (he.mpr hc), if_pos hc, Complex.one_re]
  · rw [if_neg (fun hlt => hc (he.mp hlt)), if_neg hc, Complex.zero_re]

/-- Normalized radial estimate with exactly the slope supplied by Selberg's
arithmetic input. The factor two accounts for reflection. -/
theorem selberg_radial_envelope {a : ℝ} (hD : UniformSelbergDensity a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ d ∈ Icc (0 : ℝ) (1 / 2),
      regularRadius T (Real.exp (-(Real.log 2) * d)) →
      2 * (radialCoefficient T (Real.exp (-(Real.log 2) * d))).re / (Ncount 0 T : ℝ) ≤
        C * Real.exp (-(a * Real.log T) * d) := by
  obtain ⟨C, hC, htail⟩ := eventually_normalized_strictTail_of_uniformSelberg a hD
  refine ⟨C, hC, ?_⟩
  filter_upwards [htail] with T ht
  intro d hd hr
  rw [radialCoefficient_at_cut hr, ← strictTail_eq_twice_right T d hd.1]
  exact ht d hd

/-- The published density inputs used in ActualRightStripLogSaving yield
slope two with logarithmic savings on a fixed right strip. -/
theorem radial_slopeTwo_rightStrip {b : ℝ} (hb : b ∈ Ioo (3 / 4 : ℝ) 1)
    (hL : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hVK : BellottiKorobovVinogradovCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 ≤ B → ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      regularRadius T (Real.exp (-(Real.log 2) * (σ - 1 / 2))) →
      (radialCoefficient T (Real.exp (-(Real.log 2) * (σ - 1 / 2)))).re ≤
        C * T ^ (2 * (1 - σ)) * (Real.log T) ^ (-B) := by
  obtain ⟨C, hC, hbound⟩ := rightInclusiveCount_slopeTwo_logSaving hb hL hH hVK
  refine ⟨C, hC, ?_⟩
  intro B hB
  filter_upwards [hbound B hB] with T ht
  intro σ hσ hr
  rw [radialCoefficient_at_cut hr]
  have hle := rightStrictTail_le_inclusive T (σ - 1 / 2)
  rw [show (1 / 2 : ℝ) + (σ - 1 / 2) = σ by ring] at hle
  exact hle.trans (ht σ hσ)

private theorem radial_le_right_at_zero {T r : ℝ} (hr : regularRadius T r) :
    (radialCoefficient T r).re ≤ rightStrictTail T 0 := by
  classical
  rw [radialCoefficient_eq_count hr, Complex.re_sum, rightStrictTail, realSum_eq_copies]
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : ‖root c.1.1‖ < r
  · have hline := (root_inside_iff c.1.1).mp (hc.trans hr.2.1)
    rw [if_pos hc, add_zero, if_pos hline, Complex.one_re]
  · rw [if_neg hc, Complex.zero_re]
    split_ifs <;> norm_num

/-- At each height the largest regular-radius contour count is attained.
Its doubled value is exactly the total off-line occurrence count. This finite
identity avoids exchanging the radial endpoint and height limits. -/
theorem exists_radial_maximum (T : ℝ) :
    ∃ r : ℝ, regularRadius T r ∧
      (∀ s : ℝ, regularRadius T s → ‖radialCoefficient T s‖ ≤ ‖radialCoefficient T r‖) ∧
      2 * ‖radialCoefficient T r‖ = (Ncount 0 T : ℝ) - (N0 0 T : ℝ) := by
  obtain ⟨r, hr, he⟩ := (eventually_radialCoefficient (T := T)).exists
  have hn : ‖radialCoefficient T r‖ = rightStrictTail T 0 := by
    rw [norm_radialCoefficient_eq_re hr, he, Complex.ofReal_re]
  refine ⟨r, hr, ?_, ?_⟩
  · intro s hs
    rw [norm_radialCoefficient_eq_re hs, hn]
    exact radial_le_right_at_zero hs
  · rw [hn, ← strictTail_eq_twice_right T 0 le_rfl]
    linarith only [strictTail_zero_add_onLineCount T]

/-- Ingham controls every circle corresponding to a displacement of at least
three log-logs divided by the log height; all boundary labels are kept. -/
theorem ingham_radial_interior :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, regularRadius T r →
      r ≤ Real.exp (-(Real.log 2) * PrimePhasePassage.SharedArray.inghamMarkCut T) →
      (radialCoefficient T r).re / (Ncount 0 T : ℝ) ≤ C / (Real.log T)^2 := by
  obtain ⟨C, hC, htail⟩ := PrimePhasePassage.SharedArray.exceptional_fraction_ingham
  refine ⟨C, hC, ?_⟩
  filter_upwards [htail] with T hT
  intro r hreg hr
  apply le_trans _ hT
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [radialCoefficient_eq_count hreg, Complex.re_sum, strictTail_eq_realSum, realSum_eq_copies]
  apply Finset.sum_le_sum
  intro c _
  by_cases h : ‖root c.1.1‖ < r
  · have hd := h.trans_le hr
    rw [root_norm, Real.exp_lt_exp] at hd
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb : PrimePhasePassage.SharedArray.inghamMarkCut T < c.1.1.re - 1 / 2 := by
      by_contra! hh
      exact hd.not_ge (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hp.le))
    simp only [if_pos h, if_pos (hb.trans_le (le_abs_self _)), Complex.one_re, le_refl]
  · rw [if_neg h, Complex.zero_re]
    split_ifs <;> norm_num

/-- The analytic target is uniform in all regular radii below one. -/
def UniformRadialBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, regularRadius T r →
    (radialCoefficient T r).re ≤ ε * (Ncount 0 T : ℝ)

theorem criticalDensity_of_uniformRadialBound (h : UniformRadialBound) :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/4) (by positivity), eventually_count_pos] with T hb hN
  obtain ⟨r, hreg, hr⟩ := (eventually_radialCoefficient (T := T)).exists
  have hc := hb r hreg
  rw [hr, Complex.ofReal_re] at hc
  have htail := strictTail_zero_add_onLineCount T
  rw [strictTail_eq_twice_right T 0 le_rfl] at htail
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have hnn := strictTail_nonneg T 0
  rw [strictTail_eq_twice_right T 0 le_rfl] at hnn
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hlow : 1 - ε < (N0 0 T : ℝ) / (Ncount 0 T : ℝ) :=
      (lt_div_iff₀ hn).mpr (by nlinarith [mul_pos hε hn])
    linarith only [hlow]
  · have hhi : (N0 0 T : ℝ) / (Ncount 0 T : ℝ) < 1 + ε :=
      (div_lt_iff₀ hn).mpr (by nlinarith [mul_pos hε hn])
    linarith only [hhi]

/-- Density one gives the bound simultaneously for every regular circle. -/
theorem uniformRadialBound_of_criticalDensity
    (h : Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1)) :
    UniformRadialBound := by
  intro ε hε
  have hnear : ∀ᶠ T : ℝ in atTop, 1 - ε < (N0 0 T : ℝ) / (Ncount 0 T : ℝ) :=
    h.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))
  filter_upwards [hnear, eventually_count_pos] with T ht hN
  intro r hr
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have hlow := (lt_div_iff₀ hn).mp ht
  have hpartition := strictTail_zero_add_onLineCount T
  rw [strictTail_eq_twice_right T 0 le_rfl] at hpartition
  exact (radial_le_right_at_zero hr).trans (by nlinarith [mul_nonneg hε.le hn.le])

theorem uniformRadialBound_iff_criticalDensity :
    UniformRadialBound ↔
      Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  ⟨criticalDensity_of_uniformRadialBound, uniformRadialBound_of_criticalDensity⟩

open ActualZeroCollisionCertificate OrdinateCollisionCertificate Asymptotics

/-- Reflection charges both sides of the strict radial count to ordered ties
between distinct labels. This estimate holds simultaneously at every regular radius. -/
theorem twice_radial_le_ordered_ties {T r : ℝ} (hr : regularRadius T r) :
    2 * (radialCoefficient T r).re ≤ (occurrenceExcess (copyOrdinate T) : ℝ) := by
  classical
  have hoff : strictTail T 0 = ((offCopies T).card : ℝ) := by
    rw [strictTail_eq_realSum, realSum_eq_copies]
    simp only [offCopies, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, abs_pos, sub_ne_zero]
  calc
    2 * (radialCoefficient T r).re ≤ 2 * rightStrictTail T 0 :=
      mul_le_mul_of_nonneg_left (radial_le_right_at_zero hr) (by norm_num)
    _ = strictTail T 0 := (strictTail_eq_twice_right T 0 le_rfl).symm
    _ = _ := hoff
    _ ≤ _ := by exact_mod_cast selected_count_le_occurrenceExcess
                  (copyOrdinate T) (offCopies T) (offCopies_has_companion T)

/-- The ordered-tie estimate controls the full complex norm, uniformly
over every regular radius below one. -/
theorem twice_norm_radial_le_ordered_ties {T r : ℝ} (hr : regularRadius T r) :
    2 * ‖radialCoefficient T r‖ ≤ (occurrenceExcess (copyOrdinate T) : ℝ) := by
  rw [norm_radialCoefficient_eq_re hr]
  exact twice_radial_le_ordered_ties hr

/-- HMH permits any height-dependent regular radius, including one approaching
the unit circle at an arbitrary rate. The conclusion is convergence in ℂ.
HMH remains an explicit arithmetic hypothesis. -/
theorem moving_radialCoefficient_tendsto_zero_of_horizontalMultiplicity
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T τ : ℝ)^2) ~[atTop] (fun T => (Ncount 0 T : ℝ)))
    {r : ℝ → ℝ} (hr : ∀ᶠ T : ℝ in atTop, regularRadius T (r T)) :
    Tendsto (fun T : ℝ => radialCoefficient T (r T) / ((Ncount 0 T : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have he := horizontalMultiplicity_iff_excess_ratio.mp hm
  have hs : Tendsto
      (fun T : ℝ => ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ)) / 2)
      atTop (𝓝 0) := by
    simpa only [zero_div] using he.div_const 2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hs
  filter_upwards [hr, eventually_count_pos] with T hreg hN
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn.le]
  calc
    ‖radialCoefficient T (r T)‖ / (Ncount 0 T : ℝ) =
        (2 * ‖radialCoefficient T (r T)‖ / (Ncount 0 T : ℝ)) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (twice_norm_radial_le_ordered_ties hreg) hn.le)
      (by norm_num)

/-- The GLSS horizontal multiplicity hypothesis implies uniform radial
smallness, including radii arbitrarily close to one at each height.
Source: Goldston–Lee–Schettler–Suriajaya, arXiv:2503.15449, §7 (HMH). -/
theorem uniformRadialBound_of_horizontalMultiplicity
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) : UniformRadialBound := by
  intro ε hε
  have he := horizontalMultiplicity_iff_excess_ratio.mp hm
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < 2 * ε by positivity)),
    eventually_count_pos] with T hT hN
  intro r hr
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have hb := (div_lt_iff₀ hn).mp hT
  linarith only [twice_radial_le_ordered_ties hr, hb]

/-- info: 'RiemannResearch.Analysis.SignedPrimeRadialCount.uniformRadialBound_of_horizontalMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformRadialBound_of_horizontalMultiplicity

/-- In the coordinate `z = (ρ - 1/2)/I` for `Ξ(z)`, count the real zeros
in the positive-ordinate cutoff, with their analytic multiplicities. -/
def realXiCount (T : ℝ) : ℝ :=
  realSum T (fun ρ => if (gammaOf ρ).im = 0 then 1 else 0)

theorem realXiCount_eq_criticalLine (T : ℝ) : realXiCount T = (N0 0 T : ℝ) := by
  rw [realXiCount, onLineCount_eq_realSum]
  have he (ρ : ℂ) : (gammaOf ρ).im = 0 ↔ ρ.re = 1 / 2 := by
    rw [WeilEF.gammaOf_im, sub_eq_zero]
    exact eq_comm
  simp only [he]

/-- A characterization of the density-one claim about real `Ξ` zeros. -/
theorem uniformRadialBound_iff_realXiDensity :
    UniformRadialBound ↔ Tendsto (fun T : ℝ => realXiCount T / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  simpa only [realXiCount_eq_criticalLine] using uniformRadialBound_iff_criticalDensity

/-- Count the copies in the punctured closed horizontal strip of half-width d. -/
def nearOffLineCount (T d : ℝ) : ℝ :=
  realSum T (fun ρ =>
    if 0 < |ρ.re - 1 / 2| ∧ |ρ.re - 1 / 2| ≤ d then 1 else 0)

theorem nearOffLineCount_add_tail (T d : ℝ) (hd : 0 ≤ d) :
    nearOffLineCount T d + strictTail T d = strictTail T 0 := by
  rw [nearOffLineCount, strictTail_eq_realSum T d, strictTail_eq_realSum T 0, ← realSum_add]
  apply congrArg (realSum T)
  funext ρ
  let x := |ρ.re - 1 / 2|
  change (if 0 < x ∧ x ≤ d then (1 : ℝ) else 0) + (if d < x then 1 else 0) =
    (if 0 < x then 1 else 0)
  by_cases hf : d < x
  · rw [if_neg (fun hx => hf.not_ge hx.2), if_pos hf, if_pos (hd.trans_lt hf), zero_add]
  · have hle := le_of_not_gt hf
    rw [if_neg hf, add_zero]
    by_cases hp : 0 < x
    · rw [if_pos ⟨hp, hle⟩, if_pos hp]
    · rw [if_neg (fun hx => hp hx.1), if_neg hp]

/-- The all-height Ingham bound removes the exterior of the shrinking strip.
Density one asks exactly for a vanishing fraction in its punctured interior,
including the positive boundary. -/
theorem criticalDensity_iff_nearOffLine_ingham :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    Tendsto (fun T : ℝ =>
      nearOffLineCount T (PrimePhasePassage.SharedArray.inghamMarkCut T) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
  let cut := PrimePhasePassage.SharedArray.inghamMarkCut
  have hfar : Tendsto (fun T : ℝ => strictTail T (cut T) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
    obtain ⟨C, _, hbound⟩ := PrimePhasePassage.SharedArray.exceptional_fraction_ingham
    refine squeeze_zero'
      (Eventually.of_forall fun T => div_nonneg (strictTail_nonneg T _) (Nat.cast_nonneg _))
      hbound ?_
    have h := ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).pow 2).const_mul C
    simpa [Function.comp_def, div_eq_mul_inv, inv_pow] using h
  have hpart : ∀ᶠ T : ℝ in atTop,
      (N0 0 T : ℝ) / (Ncount 0 T : ℝ) + nearOffLineCount T (cut T) / (Ncount 0 T : ℝ) +
        strictTail T (cut T) / (Ncount 0 T : ℝ) = 1 := by
    filter_upwards [eventually_count_pos, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hN hL
    have hd : 0 ≤ cut T := by
      change 0 ≤ 3 * Real.log (Real.log T) / Real.log T
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (by linarith)
    have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    rw [← add_div, ← add_div, div_eq_iff hn, one_mul]
    linarith only [nearOffLineCount_add_tail T (cut T) hd, strictTail_zero_add_onLineCount T]
  constructor
  · intro h
    have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sub hfar
    rw [sub_self, sub_zero] at hs
    apply hs.congr'
    filter_upwards [hpart] with T hT
    linarith only [hT]
  · intro h
    have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sub hfar
    simp only [sub_zero] at hs
    apply hs.congr'
    filter_upwards [hpart] with T hT
    change 1 - nearOffLineCount T (cut T) / (Ncount 0 T : ℝ) -
      strictTail T (cut T) / (Ncount 0 T : ℝ) = _
    linarith only [hT]

#print axioms norm_radialCoefficient_eq_re
#print axioms exists_radial_maximum
#print axioms twice_norm_radial_le_ordered_ties
#print axioms moving_radialCoefficient_tendsto_zero_of_horizontalMultiplicity
#print axioms criticalDensity_iff_nearOffLine_ingham
#print axioms radial_slopeTwo_rightStrip
#print axioms selberg_radial_envelope
#print axioms uniformRadialBound_iff_realXiDensity
#print axioms ingham_radial_interior
#print axioms signed_newton
#print axioms eventually_twice_radial_eq_offline
#print axioms criticalDensity_of_uniformRadialBound

end RiemannResearch.Analysis.SignedPrimeRadialCount
