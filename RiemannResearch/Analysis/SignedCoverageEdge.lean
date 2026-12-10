import RiemannResearch.Analysis.SinePalmFirstContourCoefficient
import RiemannResearch.Analysis.SignedCoverageRanks
import RiemannResearch.Analysis.PrimeRectangleRightEnergy
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Removing the absolutely convergent edge from signed coverage

The estimate is uniform in the positive scan width.
The arithmetic function in the final theorem is the repository's occurrence
count on the entire line of starts. The residual is the actual count minus
the real part of the clipped right edge. No gap law enters this comparison.
The clipping and uniform normalization are from the signed detector coverage note, §4.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.SignedCoverageEdge

open ZeroOrdinate ActualZeroOrdinate PrimeMellinSlidingEnergy
open SinePalmGapBlockSieve SignedOccurrenceSlidingDetector

/-- Length of (t,t+h] ∩ (l,r]. -/
def overlap (l r h t : ℝ) : ℝ :=
  max (min (t+h) r - max t l) 0

private theorem overlap_nonneg (l r h t : ℝ) : 0 ≤ overlap l r h t :=
  le_max_right _ _

/-- Double counting in the (start, height) plane, with both fringes included. -/
theorem overlap_mass {l r h : ℝ} (hlr : l ≤ r) (hh : 0 ≤ h) :
    Integrable (overlap l r h) ∧ (∫ t, overlap l r h t) = h * (r-l) := by
  classical
  let S : Set (ℝ × ℝ) := {p | l < p.2 ∧ p.2 ≤ r ∧ p.1 < p.2 ∧ p.2 ≤ p.1+h}
  let f : ℝ × ℝ → ℝ := S.indicator (fun _ => 1)
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.add measurable_const))))
  have hsub : S ⊆ Icc (l-h) r ×ˢ Icc l r := by
    rintro ⟨t,x⟩ ⟨hx₁,hx₂,ht₁,ht₂⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨hx₁.le,hx₂⟩⟩
  have hf : Integrable f (volume.prod volume) := by
    apply (integrable_indicator_iff hS).2
    have hfinite : (volume.prod volume) S ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (measure_mono hsub)
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      finiteness
    exact integrableOn_const hfinite
  have row (t : ℝ) : (∫ x, f (t,x)) = overlap l r h t := by
    have he : (fun x => f (t,x)) =
        (Ioc (max t l) (min (t+h) r)).indicator (fun _ : ℝ => (1:ℝ)) := by
      funext x
      have hi : (t,x) ∈ S ↔ x ∈ Ioc (max t l) (min (t+h) r) := by
        change (l < x ∧ x ≤ r ∧ t < x ∧ x ≤ t+h) ↔ _
        simp only [mem_Ioc, max_lt_iff, le_min_iff]
        tauto
      by_cases hx : (t,x) ∈ S
      · simp [f, hx, hi.mp hx]
      · simp [f, hx, mt hi.mpr hx]
    rw [he, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
    simp [overlap, smul_eq_mul]
  have col (x : ℝ) : (∫ t, f (t,x)) = (Ioc l r).indicator (fun _ => h) x := by
    by_cases hx : x ∈ Ioc l r
    · have he : (fun t => f (t,x)) = (Ico (x-h) x).indicator (fun _ : ℝ => (1:ℝ)) := by
        funext t
        have hi : (t,x) ∈ S ↔ t ∈ Ico (x-h) x := by
          change (l < x ∧ x ≤ r ∧ t < x ∧ x ≤ t+h) ↔ (x-h ≤ t ∧ t < x)
          constructor
          · rintro ⟨_,_,ha,hb⟩
            exact ⟨by linarith,ha⟩
          · rintro ⟨ha,hb⟩
            exact ⟨hx.1,hx.2,hb,by linarith⟩
        by_cases ht : (t,x) ∈ S
        · simp [f, ht, hi.mp ht]
        · simp [f, ht, mt hi.mpr ht]
      rw [he, integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
        sub_sub_cancel, max_eq_left hh, Set.indicator_of_mem hx]
      simp
    · have he (t : ℝ) : (t,x) ∉ S := fun z => hx ⟨z.1,z.2.1⟩
      simp [f, he, hx]
  constructor
  · have H := hf.integral_prod_left
    simpa only [row] using H
  · calc
      (∫ t, overlap l r h t) = ∫ t, ∫ x, f (t,x) := by simp only [row]
      _ = ∫ x, ∫ t, f (t,x) := integral_integral_swap (f := fun t x => f (t,x)) hf
      _ = h * (r-l) := by
        simp_rw [col]
        rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc,
          max_eq_left (sub_nonneg.mpr hlr), smul_eq_mul, mul_comm]

def rightConstant : ℝ := (1 / (2 * Real.pi)) * ∑' k : ℕ, mangoldtSquareCoeff k

/-- Identical clipped endpoints outside the scan support give a zero edge. -/
def rightEdge (l r h t : ℝ) : ℝ :=
  (rightLandauLine (max t l) (max t l + overlap l r h t) 0).re

theorem abs_rightEdge_le (l r h t : ℝ) :
    |rightEdge l r h t| ≤ rightConstant * overlap l r h t := by
  let a := max t l
  let w := overlap l r h t
  have hw : 0 ≤ w := overlap_nonneg l r h t
  calc
    |rightEdge l r h t| ≤ ‖rightLandauLine a (a+w) 0‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by
      have H := zeroFrequency_rightEdge_le (show a ≤ a+w by linarith)
      simpa only [add_sub_cancel_left, rightConstant, mul_assoc, a, w] using H

/-- The right integral is continuous when both endpoints move. On the line
of real part two its logarithmic derivative has a continuous primitive. -/
private theorem continuous_right_interval {α : Type*} [TopologicalSpace α]
    {a b : α → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => (rightLandauLine (a y) (b y) 0).re) := by
  let F (s : ℝ) : ℂ := ∫ x in (0:ℝ)..s, rightLogDerivative x
  have hc := rightLogDerivative_contDiff.continuous
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun s =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
  have he (u v : ℝ) : rightLandauLine u v 0 =
      (1 / (2 * Real.pi) : ℂ) * (F v - F u) := by
    simp only [rightLandauLine, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    congr 1
    change (∫ x in u..v, rightLogDerivative x) = (∫ x in (0:ℝ)..v, rightLogDerivative x) -
      (∫ x in (0:ℝ)..u, rightLogDerivative x)
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u v))
  simp_rw [he]
  exact Complex.continuous_re.comp (continuous_const.mul ((hF.comp hb).sub (hF.comp ha)))

private theorem rightEdge_continuous (l r h : ℝ) : Continuous (rightEdge l r h) := by
  apply continuous_right_interval
  · fun_prop
  · change Continuous (fun t : ℝ => max t l + max (min (t+h) r - max t l) 0)
    fun_prop

/-- The three retained sides use right-hand endpoint limits, even at a zero.
Shifting both clipped endpoints by the same positive amount preserves the
inclusion of the upper ordinate and exclusion of the lower one. -/
theorem threeSides_tendsto_count_sub_rightEdge {A T : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 0 < T) (h t : ℝ) :
    let a := max t T
    let b := a + overlap T (2*T) h t
    Tendsto (fun ε : ℝ => (horizontalLandauCorrection (a+ε) (b+ε) 0 -
        leftLandauLine (a+ε) (b+ε) 0).re) (𝓝[>] 0)
      (𝓝 (count A T (2*T) h t - rightEdge T (2*T) h t)) := by
  let a := max t T
  let u := min (t+h) (2*T)
  let b := a + overlap T (2*T) h t
  have hab : a ≤ b := le_add_of_nonneg_right (overlap_nonneg _ _ _ _)
  have ha : 0 < a := hT.trans_le (le_max_right _ _)
  have hclip : b = max a u := by
    change a + max (u-a) 0 = max a u
    by_cases hx : a ≤ u
    · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right hx]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hx)), max_eq_left (le_of_not_ge hx), add_zero]
  have hcnt : count A T (2*T) h t = (Ncount 0 b : ℝ) - (Ncount 0 a : ℝ) := by
    rw [hclip]
    exact SignedCoverageRanks.count_eq_clipped_counts hA hb hT.le h t
  obtain ⟨a',ha',hga⟩ := PrimeCountingWindow.exists_right_gap a
  obtain ⟨b',hb',hgb⟩ := PrimeCountingWindow.exists_right_gap b
  have hsides : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (horizontalLandauCorrection (a+ε) (b+ε) 0 - leftLandauLine (a+ε) (b+ε) 0).re =
        count A T (2*T) h t - (rightLandauLine (a+ε) (b+ε) 0).re := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr ha')),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hb'))] with ε hε hεa hεb
    have hε0 : 0 < ε := hε
    have h₁ : ε < a'-a := hεa
    have h₂ : ε < b'-b := hεb
    obtain ⟨hca,hra⟩ := hga (a+ε) ⟨by linarith, by linarith⟩
    obtain ⟨hcb,hrb⟩ := hgb (b+ε) ⟨by linarith, by linarith⟩
    have hna : Ncount 0 (a+ε) = Ncount 0 a := by rw [count_eq_sum, count_eq_sum a, hca]
    have hnb : Ncount 0 (b+ε) = Ncount 0 b := by rw [count_eq_sum, count_eq_sum b, hcb]
    have he := congrArg Complex.re (landauSum_sub_eq_four_sides (a+ε) (b+ε) 0
      (by linarith) (by linarith) (hra (by linarith)) (hrb (by linarith)))
    have hz (s : ℝ) : (landauSum s 0).re = (Ncount 0 s : ℝ) := by simp [landauSum]
    simp only [Complex.sub_re, Complex.add_re, hz, hna, hnb] at he
    rw [hcnt, Complex.sub_re]
    linarith only [he]
  have hc : Continuous (fun ε : ℝ => (rightLandauLine (a+ε) (b+ε) 0).re) :=
    continuous_right_interval (continuous_const.add continuous_id) (continuous_const.add continuous_id)
  have hr : Tendsto (fun ε : ℝ => (rightLandauLine (a+ε) (b+ε) 0).re) (𝓝[>] 0)
      (𝓝 (rightEdge T (2*T) h t)) := by
    have h0 : Tendsto (fun ε : ℝ => (rightLandauLine (a+ε) (b+ε) 0).re) (𝓝[>] 0)
        (𝓝 (rightLandauLine (a+0) (b+0) 0).re) :=
      (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto _ _ (𝓝 (rightLandauLine a b 0).re)
    simpa only [add_zero] using h0
  exact (tendsto_const_nhds.sub hr).congr' (hsides.mono fun _ hEq => hEq.symm)

/-- The hinge does not magnify a signed additive error. -/
theorem hinge_move (x v : ℝ) :
    |max (x-1) 0 - max (x-v-1) 0| ≤ |v| := by
  rw [abs_le]
  rcases le_total (x-1) 0 with hx | hx <;> rcases le_total (x-v-1) 0 with hv | hv
  · rw [max_eq_right hx, max_eq_right hv]
    constructor <;> linarith [abs_nonneg v]
  · rw [max_eq_right hx, max_eq_left hv]
    constructor <;> linarith [le_abs_self v, neg_abs_le v]
  · rw [max_eq_left hx, max_eq_right hv]
    constructor <;> linarith [le_abs_self v, neg_abs_le v]
  · rw [max_eq_left hx, max_eq_left hv]
    constructor <;> linarith [le_abs_self v, neg_abs_le v]

private theorem hinge_integrable {C : ℝ → ℝ} (hC : Integrable C) :
    Integrable (fun t => max (C t-1) 0) := by
  have hc : Continuous (fun u : ℝ => max (u-1) 0) := by fun_prop
  apply hC.abs.mono' (hc.comp_aestronglyMeasurable hC.aestronglyMeasurable)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [le_abs_self (C t)]) (abs_nonneg _)

/-- Whole-line, normalized error for the actual signed occurrence detector. -/
theorem coverageLoss_remove_rightEdge {A l r h D : ℝ} (hlr : l ≤ r)
    (hh : 0 < h) (hD : 0 < D) :
    |coverageLoss A l r h / D -
      (∫ t, max (count A l r h t - rightEdge l r h t - 1) 0) / (h*D)| ≤
      rightConstant * (r-l) / D := by
  let C := count A l r h
  let E := rightEdge l r h
  have hC : Integrable C := slidingJump_integrable _ _ _
  obtain ⟨hW,hmass⟩ := overlap_mass hlr hh.le
  have hdom := hW.const_mul rightConstant
  have hE : Integrable E := by
    apply hdom.mono' (rightEdge_continuous l r h).aestronglyMeasurable
    filter_upwards with t
    exact abs_rightEdge_le l r h t
  have h1 := hinge_integrable hC
  have h2 := hinge_integrable (hC.sub hE)
  let f := fun t => max (C t-1) 0
  let g := fun t => max (C t-E t-1) 0
  have h1' : Integrable f := h1
  have h2' : Integrable g := h2
  have hi : |(∫ t, f t) - ∫ t, g t| ≤ rightConstant * (h * (r-l)) := by
    rw [← integral_sub h1' h2']
    calc
      _ ≤ ∫ t, |f t-g t| := abs_integral_le_integral_abs
      _ ≤ ∫ t, rightConstant * overlap l r h t :=
        integral_mono (h1'.sub h2').abs hdom
          (fun t => (hinge_move (C t) (E t)).trans (abs_rightEdge_le l r h t))
      _ = _ := by rw [integral_const_mul, hmass]
  change |(∫ t, f t) / h / D - (∫ t, g t) / (h*D)| ≤ _
  rw [div_div, ← sub_div, abs_div, abs_of_pos (mul_pos hh hD)]
  apply (div_le_iff₀ (mul_pos hh hD)).2
  calc
    _ ≤ rightConstant * (h * (r-l)) := hi
    _ = rightConstant * (r-l) / D * (h*D) := by field_simp [hD.ne']

/-- A single height threshold and a single logarithmic bound work for every
physical width, including widths that depend on the height. -/
theorem dyadic_rightEdge_uniform (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, 0 < h →
      |coverageLoss A T (2 * T) h / (Ncount T (2 * T) : ℝ) -
        (∫ t, max (count A T (2 * T) h t - rightEdge T (2 * T) h t - 1) 0) /
          (h * (Ncount T (2 * T) : ℝ))| ≤
        (4 * Real.pi * rightConstant) / Real.log T := by
  have hcoef : 1 / (4 * Real.pi) < 1 / (2 * Real.pi) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.pi_pos])
  have hlow := Assembly.eventually_N_ge_log_of_lt zetaZeroConfig
    (RvM.riemannVonMangoldt gammaFacts) hcoef
  filter_upwards [hlow, eventually_gt_atTop (1 : ℝ)] with T hN hT
  intro h hh
  have hlog := Real.log_pos hT
  have hT0 := zero_lt_one.trans hT
  have hN' : 1 / (4 * Real.pi) * T * Real.log T ≤ (Ncount T (2*T) : ℝ) := by
    simpa only [zetaZeroConfig_N] using hN
  have hD : (0 : ℝ) < Ncount T (2*T) := lt_of_lt_of_le (by positivity) hN'
  have hscale : T * Real.log T ≤ (4 * Real.pi) * (Ncount T (2*T) : ℝ) := by
    calc
      _ = (4 * Real.pi) * (1 / (4 * Real.pi) * T * Real.log T) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)
  have hc : 0 ≤ rightConstant := mul_nonneg (by positivity) (tsum_nonneg mangoldtSquareCoeff_nonneg)
  apply (coverageLoss_remove_rightEdge (A := A) (show T ≤ 2*T by linarith) hh hD).trans
  rw [show 2*T - T = T by ring]
  apply (div_le_div_iff₀ hD hlog).2
  calc
    _ = rightConstant * (T * Real.log T) := by ring
    _ ≤ rightConstant * ((4 * Real.pi) * (Ncount T (2*T) : ℝ)) :=
      mul_le_mul_of_nonneg_left hscale hc
    _ = _ := by ring

/-- The right-limit contour reading from the horizontal sides and the oriented left side. -/
def inclusiveThreeSides (T h t : ℝ) : ℝ :=
  let a := max t T
  let b := a + overlap T (2*T) h t
  limUnder (𝓝[>] (0:ℝ)) (fun ε : ℝ =>
    (horizontalLandauCorrection (a+ε) (b+ε) 0 - leftLandauLine (a+ε) (b+ε) 0).re)

/-- Normalized coverage using only the three retained contour sides. -/
def normalizedThreeSideLoss (T h : ℝ) : ℝ :=
  (∫ t, max (inclusiveThreeSides T h t - 1) 0) / (h * (Ncount T (2*T) : ℝ))

/-- The normalized three-side stop-loss approximates the full detector for
every positive physical width with the same height threshold and constant. -/
theorem dyadic_coverage_sub_threeSideLoss_uniform {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) :
    ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, 0 < h →
      |coverageLoss A T (2*T) h / (Ncount T (2*T) : ℝ) - normalizedThreeSideLoss T h| ≤
        4 * Real.pi * rightConstant / Real.log T := by
  filter_upwards [dyadic_rightEdge_uniform A, eventually_gt_atTop (0:ℝ)] with T hbound hT
  intro h hh
  have he (t : ℝ) : inclusiveThreeSides T h t = count A T (2*T) h t - rightEdge T (2*T) h t :=
    (threeSides_tendsto_count_sub_rightEdge hA hb hT h t).limUnder_eq
  simpa only [normalizedThreeSideLoss, he] using hbound h hh

end RiemannResearch.Analysis.SignedCoverageEdge
