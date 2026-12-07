import RiemannResearch.Analysis.BandContour
import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import RiemannResearch.Analysis.PrimeMellinIntegratedPrefix
import RiemannResearch.Analysis.PrimeRectangleTruncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The right-edge truncation error in a demodulated physical window

Demodulation cancels the marked carrier inside the omitted right-edge
integral. The marked and counting errors are scalar multiples of the
same oscillatory prime-power tail on the actual interval. The remaining
three contour sides are retained in each finite prefix.

Source: partial summation in the user-provided sliding-window argument
and the signed right-edge expansion in `PrimeRectangleTruncation`.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeMellinSlidingCutoff
open ActualZeroOrdinate PrimeCountingWindow ZeroOrdinate MontgomeryPrimeTrace
open PrimeMellinIntegratedPrefix PrimeMellinSlidingEnergy PrimeMellinWindowEnergy

/-- The omitted density on the line of real part two after removing the carrier. -/
def rightTailDensity (X : ℕ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, (mangoldtSquareCoeff (k+(X+1)) : ℂ) * phase (-Real.log (k+(X+1) : ℕ)) t

private def edgeFactor (u : ℝ) : ℝ := Real.exp (3*u/2) / (2*Real.pi)

private theorem density_continuous (X : ℕ) : Continuous (rightTailDensity X) := by
  unfold rightTailDensity
  apply continuous_tsum (fun k => by unfold phase; fun_prop)
    ((summable_nat_add_iff (X+1)).2 summable_mangoldtSquareCoeff)
  intro k t
  simp [abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]

private theorem tail_integral (X : ℕ) (A b u : ℝ) :
    markedPrimeTail X A b u =
      -(edgeFactor u : ℂ) * ∫ v in A..b, phase u v * rightTailDensity X v := by
  let n := fun k : ℕ => k + (X + 1)
  let F := fun (k : ℕ) (v : ℝ) =>
    (mangoldtSquareCoeff (n k) : ℂ) * phase (u - Real.log (n k)) v
  have hs : Summable (fun k => mangoldtSquareCoeff (n k)) :=
    (summable_nat_add_iff (X+1)).2 summable_mangoldtSquareCoeff
  have hn (k : ℕ) (v : ℝ) : ‖F k v‖ ≤ mangoldtSquareCoeff (n k) := by
    simp [F, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
  have hf (v : ℝ) : phase u v * rightTailDensity X v = ∑' k, F k v := by
    rw [rightTailDensity, ← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp [F, n]
    rw [sub_eq_add_neg, phase_add]
    ring
  have hswap : HasSum (fun k => ∫ v in A..b, F k v) (∫ v in A..b, ∑' k, F k v) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k (_ : ℝ) => mangoldtSquareCoeff (n k))
      (fun k => (show Continuous (F k) by dsimp [F]; unfold phase; fun_prop).aestronglyMeasurable)
    · exact fun k => Eventually.of_forall fun v _ => hn k v
    · exact Eventually.of_forall fun _ _ => hs
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun v _ => (hs.of_norm_bounded (fun k => hn k v)).hasSum
  have hk (w : ℝ) : (∫ v in A..b, phase w v) = finitePhaseKernel A b w := by
    rw [← integral_phase_eq_finitePhaseKernel]
    apply intervalIntegral.integral_congr
    intro v _
    change Complex.exp _ = Complex.exp _
    congr 1
    push_cast
    ring
  have hi (k : ℕ) : (∫ v in A..b, F k v) =
      (mangoldtSquareCoeff (n k) : ℂ) * finitePhaseKernel A b (u - Real.log (n k)) := by
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, hk]
  simp_rw [hf, ← hswap.tsum_eq, hi]
  rfl

private theorem tail_deriv (X : ℕ) (A u v : ℝ) :
    HasDerivAt (fun s => markedPrimeTail X A s u)
      (-(edgeFactor u : ℂ) * (phase u v * rightTailDensity X v)) v := by
  have hc : Continuous (fun s => phase u s * rightTailDensity X s) :=
    (show Continuous (phase u) by unfold phase; fun_prop).mul (density_continuous X)
  simp_rw [tail_integral]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable A v)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul _

private theorem prefix_sub_finite {A v : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hv : A ≤ v) (X : ℕ) (u : ℝ) :
    markedPrimePrefix A v u - finiteMarkedPrimePrefix X A v u = markedPrimeTail X A v u := by
  have he : (fun s => landauSum v u - markedPrimeTail X A s u) =ᶠ[𝓝[>] v]
      (fun s => truncatedPrimeRectangle X A s u) := by
    filter_upwards [eventually_primeRectangle_eq_marked_right hA hb hv u,
      self_mem_nhdsWithin] with s hs hvs
    have ht := primeRectangle_sub_truncated (hv.trans (show v < s from hvs).le) u X
    change primeRectangleAmplitude A s u - truncatedPrimeRectangle X A s u =
      markedPrimeTail X A s u at ht
    rw [← hs, ← ht]
    abel
  have hc : ContinuousAt (fun s => landauSum v u - markedPrimeTail X A s u) v :=
    continuousAt_const.sub (tail_deriv X A u v).continuousAt
  have hl := ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' he).limUnder_eq
  rw [markedPrimePrefix_eq_landauSum hA hb, finiteMarkedPrimePrefix, if_neg (not_lt_of_ge hv), hl]
  abel

private theorem demodulated_tail (X : ℕ) (A u a b : ℝ) :
    demodulatedIncrement u a b (fun s => markedPrimeTail X A s u) =
      -(edgeFactor u : ℂ) * ∫ v in a..b, rightTailDensity X v := by
  let G := fun v : ℝ => phase u (-v)
  let F := fun v : ℝ => markedPrimeTail X A v u
  let c : ℂ := (u : ℂ) * Complex.I
  have flip (v : ℝ) : phase u (-v) = phase (-u) v := by simp [phase]
  have hG (v : ℝ) : HasDerivAt G (-c * G v) v := by
    dsimp [G, c]
    simp only [flip]
    convert hasDerivAt_ordinateWave (-u) v using 1
    dsimp [ordinateWaveDerivative]
    push_cast
    ring
  have cancel (v : ℝ) : G v * phase u v = 1 := by
    change phase u (-v) * phase u v = 1
    rw [flip, ← phase_add]
    simp
  have hder (v : ℝ) : HasDerivAt (fun s => G s * F s)
      (-(edgeFactor u : ℂ) * rightTailDensity X v - c * (G v * F v)) v := by
    apply ((hG v).mul (tail_deriv X A u v)).congr_deriv
    change (-c * G v) * F v + G v * (-(edgeFactor u : ℂ) * (phase u v * rightTailDensity X v)) = _
    linear_combination -((edgeFactor u : ℂ) * rightTailDensity X v) * (cancel v)
  have hcG : Continuous G := continuous_iff_continuousAt.mpr fun v => (hG v).continuousAt
  have hcF : Continuous F :=
    continuous_iff_continuousAt.mpr fun v => (tail_deriv X A u v).continuousAt
  have h1 := ((density_continuous X).intervalIntegrable a b (μ := volume)).const_mul
    (-(edgeFactor u : ℂ))
  have h2 : IntervalIntegrable (fun v => c * (G v * F v)) volume a b :=
    ((hcG.mul hcF).intervalIntegrable a b).const_mul c
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hder v) (h1.sub h2)
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  change G b * F b - G a * F a + c * (∫ v in a..b, G v * F v) = _
  linear_combination -h

/-- Exact signed window correction at an arbitrary finite right-edge cutoff. -/
private theorem demodulatedPrefix_sub_finite {A a b : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (ha : A ≤ a) (hab : a ≤ b) (X : ℕ) (u : ℝ) :
    demodulatedIncrement u a b (fun v => markedPrimePrefix A v u) -
      demodulatedIncrement u a b (fun v => finiteMarkedPrimePrefix X A v u) =
        -(edgeFactor u : ℂ) * ∫ v in a..b, rightTailDensity X v := by
  let P := fun v => markedPrimePrefix A v u
  let Q := fun v => finiteMarkedPrimePrefix X A v u
  let F := fun v => markedPrimeTail X A v u
  let G := fun v : ℝ => phase u (-v)
  have hp := markedPrefix_intervalIntegrable hA hb hab u
  have hc : Continuous F :=
    continuous_iff_continuousAt.mpr fun v => (tail_deriv X A u v).continuousAt
  have hg : Continuous G := by dsimp [G]; unfold phase; fun_prop
  have he (v : ℝ) (hv : a ≤ v) : P v - Q v = F v := prefix_sub_finite hA hb (ha.trans hv) X u
  have hq : IntervalIntegrable Q volume a b := by
    apply (hp.sub (hc.intervalIntegrable a b)).congr_uIoo
    intro v hv
    rw [uIoo_of_le hab] at hv
    change P v - F v = Q v
    rw [← he v hv.1.le]
    abel
  have hi : (∫ v in a..b, G v * P v) - (∫ v in a..b, G v * Q v) =
      ∫ v in a..b, G v * F v := by
    rw [← intervalIntegral.integral_sub (hp.continuousOn_mul hg.continuousOn)
      (hq.continuousOn_mul hg.continuousOn)]
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro v hv
    exact (mul_sub (G v) (P v) (Q v)).symm.trans (congrArg (G v * ·) (he v hv.1.le))
  rw [← demodulated_tail X A u a b]
  change demodulatedIncrement u a b P - demodulatedIncrement u a b Q = demodulatedIncrement u a b F
  unfold demodulatedIncrement
  linear_combination G b * (he b hab) - G a * (he a le_rfl) + ((u : ℂ) * Complex.I) * hi

/-- After demodulation both omitted edges use the very same density. -/
theorem signedPrefix_sub_finite {A a b : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (ha : A ≤ a) (hab : a ≤ b) (X : ℕ) (u : ℝ) :
    signedPrefixIncrement u a b (fun v => markedPrimePrefix A v u)
      (fun v => markedPrimePrefix A v 0) -
    signedPrefixIncrement u a b (fun v => finiteMarkedPrimePrefix X A v u)
      (fun v => finiteMarkedPrimePrefix X A v 0) =
      -((Real.exp (3*u/2) - 1) / (2*Real.pi)) * (∫ v in a..b, rightTailDensity X v).re := by
  have hm := congrArg Complex.re (demodulatedPrefix_sub_finite hA hb ha hab X u)
  have hz := congrArg Complex.re (demodulatedPrefix_sub_finite hA hb ha hab X 0)
  simp only [demodulatedIncrement, phase_zero, one_mul, Complex.ofReal_zero, zero_mul,
    add_zero] at hz
  simp only [Complex.sub_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul] at hm hz
  dsimp [signedPrefixIncrement]
  simp [edgeFactor] at hm hz
  linear_combination hm - hz

/-- Absolute error, proportional to the physical window width even at cutoff two. -/
theorem signedPrefix_cutoff_error {A a b : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (ha : A ≤ a) (hab : a ≤ b) {X : ℕ} (hX : 2 ≤ X) (u : ℝ) :
    |signedPrefixIncrement u a b (fun v => markedPrimePrefix A v u)
      (fun v => markedPrimePrefix A v 0) -
    signedPrefixIncrement u a b (fun v => finiteMarkedPrimePrefix X A v u)
      (fun v => finiteMarkedPrimePrefix X A v 0)| ≤
      |(Real.exp (3*u/2) - 1) / (2*Real.pi)| * ((1 + Real.log X) / X) * (b-a) := by
  have hs := (summable_nat_add_iff (X+1)).2 summable_mangoldtSquareCoeff
  have hn (v : ℝ) (k : ℕ) :
      ‖(mangoldtSquareCoeff (k+(X+1)) : ℂ) * phase (-Real.log (k+(X+1) : ℕ)) v‖ =
        mangoldtSquareCoeff (k+(X+1)) := by
    simp [abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
  have hden (v : ℝ) : ‖rightTailDensity X v‖ ≤ (1 + Real.log X) / X := by
    unfold rightTailDensity
    have hs' : Summable (fun k : ℕ =>
        ‖(mangoldtSquareCoeff (k+(X+1)) : ℂ) * phase (-Real.log (k+(X+1) : ℕ)) v‖) := by
      simpa only [hn] using hs
    exact (norm_tsum_le_tsum_norm hs').trans (by simp_rw [hn]; exact mangoldtSquareCoeff_tail_le hX)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (fun v _ => hden v)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  rw [signedPrefix_sub_finite hA hb ha hab X u, abs_mul, abs_neg, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hi) (abs_nonneg _)

/-- Clip each physical window endpoint at the contour base and observation height. -/
def clippedHeight (A T v : ℝ) : ℝ := max A (min v T)

/-- The complete signed contour with just the right-edge prime sum cut off at X. -/
def finiteSlidingJump (X : ℕ) (A T u h t : ℝ) : ℝ :=
  signedPrefixIncrement u (clippedHeight A T t) (clippedHeight A T (t+h))
    (fun v => finiteMarkedPrimePrefix X A v u) (fun v => finiteMarkedPrimePrefix X A v 0)

private theorem clipped_order (A T t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    clippedHeight A T t ≤ clippedHeight A T (t+h) :=
  max_le_max le_rfl (min_le_min_right T (le_add_of_nonneg_right hh))

private theorem clipped_width (A T t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    clippedHeight A T (t+h) - clippedHeight A T t ≤ h := by
  unfold clippedHeight
  simp only [max_def, min_def]
  split_ifs <;> linarith

private theorem clipped_window {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hh : 0 ≤ h) (u t : ℝ) :
    slidingJump (windowHeights 0 T) (jumpExcess A u) h t =
      signedPrefixIncrement u (clippedHeight A T t) (clippedHeight A T (t+h))
        (fun v => markedPrimePrefix A v u) (fun v => markedPrimePrefix A v 0) := by
  classical
  let a := clippedHeight A T t
  let b := clippedHeight A T (t+h)
  have hab : a ≤ b := clipped_order A T t hh
  have hat : a ≤ T := max_le hAT (min_le_right _ _)
  have hbt : b ≤ T := max_le hAT (min_le_right _ _)
  have add_width : a + (b-a) = b := by ring
  calc
    _ = slidingJump (windowHeights 0 T) (jumpExcess A u) (b-a) a := by
      simp only [slidingJump_eq, add_width]
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
      have hm := (Finset.mem_filter.mp hρ).1
      have hxT := (mem_cutoff.mp hm).2.2
      have hAx : A < ρ.im := by
        by_contra! h
        obtain ⟨hz, hp, _⟩ := mem_cutoff.mp hm
        have hmem : ρ ∈ cutoff A := mem_cutoff.mpr ⟨hz, hp, h⟩
        simp [hb] at hmem
      simp [a, b, clippedHeight, hAx, hxT, not_lt_of_ge hxT, not_le.mpr hAx]
    _ = _ := by
      simpa only [add_width, min_eq_left hat, min_eq_left hbt] using
        slidingJump_eq_signedPrefixIncrement hA hb T u a (sub_nonneg.mpr hab)

/-- Pointwise signed remainder for every window start, including both boundaries. -/
theorem slidingJump_sub_finite_eq {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hh : 0 ≤ h) (X : ℕ) (u t : ℝ) :
    slidingJump (windowHeights 0 T) (jumpExcess A u) h t - finiteSlidingJump X A T u h t =
      -((Real.exp (3*u/2) - 1) / (2*Real.pi)) *
        (∫ v in (clippedHeight A T t)..(clippedHeight A T (t+h)), rightTailDensity X v).re := by
  rw [clipped_window hA hb hAT hh, finiteSlidingJump]
  exact signedPrefix_sub_finite hA hb (le_max_left _ _) (clipped_order A T t hh) X u

private theorem window_error_continuous {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hh : 0 ≤ h) (X : ℕ) (u : ℝ) :
    Continuous (fun t => slidingJump (windowHeights 0 T) (jumpExcess A u) h t -
      finiteSlidingJump X A T u h t) := by
  let H := fun y : ℝ => ∫ v in (0 : ℝ)..y, rightTailDensity X v
  have hc := density_continuous X
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun y =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
  have hi (a b : ℝ) : (∫ v in a..b, rightTailDensity X v) = H b - H a := by
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a (μ := volume)) (hc.intervalIntegrable a b)
    dsimp [H]
    linear_combination he
  have hz : Continuous (clippedHeight A T) := by unfold clippedHeight; fun_prop
  simp_rw [slidingJump_sub_finite_eq hA hb hAT hh, hi]
  exact continuous_const.mul (Complex.continuous_re.comp
    ((hcH.comp (hz.comp (continuous_id.add continuous_const))).sub (hcH.comp hz)))

private theorem clipped_eq_outside (A T t : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (ht : t ∉ Icc (A - h) T) : clippedHeight A T t = clippedHeight A T (t+h) := by
  by_cases hlo : t < A-h
  · have e1 : min t T ≤ A := (min_le_left _ _).trans (by linarith)
    have e2 : min (t+h) T ≤ A := (min_le_left _ _).trans (by linarith)
    simp [clippedHeight, max_eq_left e1, max_eq_left e2]
  · have htT : T < t := lt_of_not_ge (fun hle => ht ⟨le_of_not_gt hlo, hle⟩)
    simp [clippedHeight, min_eq_right htT.le, min_eq_right (by linarith : T ≤ t+h)]

private theorem window_error_sq_integrable {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hh : 0 ≤ h) (X : ℕ) (u : ℝ) :
    Integrable (fun t => (slidingJump (windowHeights 0 T) (jumpExcess A u) h t -
      finiteSlidingJump X A T u h t)^2) := by
  let D := fun t => slidingJump (windowHeights 0 T) (jumpExcess A u) h t -
    finiteSlidingJump X A T u h t
  have he : (Icc (A - h) T).indicator (fun t => (D t)^2) = (fun t => (D t)^2) := by
    funext t
    by_cases ht : t ∈ Icc (A - h) T
    · simp [ht]
    · simp [ht, D, slidingJump_sub_finite_eq hA hb hAT hh, clipped_eq_outside A T t hh ht]
  change Integrable (fun t => (D t)^2)
  rw [← he]
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact ((window_error_continuous hA hb hAT hh X u).pow 2).continuousOn.integrableOn_compact
    isCompact_Icc

/-- The whole-line mean-square cost of truncating the upward edge at two.
In particular the right side tends to zero when h tends to zero and T*h does too. -/
theorem cutoffTwo_sliding_error_energy_le {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hh : 0 < h) (u : ℝ) :
    (∫ t : ℝ, (slidingJump (windowHeights 0 T) (jumpExcess A u) h t -
      finiteSlidingJump 2 A T u h t)^2) / h ≤
      (|(Real.exp (3*u/2) - 1) / (2*Real.pi)| * ((1 + Real.log 2) / 2))^2 *
        (T - A + h) * h := by
  let K := |(Real.exp (3*u/2) - 1) / (2*Real.pi)| * ((1 + Real.log 2) / 2)
  let D := fun t => slidingJump (windowHeights 0 T) (jumpExcess A u) h t -
    finiteSlidingJump 2 A T u h t
  have hK : 0 ≤ K := by
    dsimp [K]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  have hbound (t : ℝ) : |D t| ≤ K * h := by
    have e := signedPrefix_cutoff_error hA hb (le_max_left A (min t T))
      (clipped_order A T t hh.le) (X := 2) (by decide) u
    change |slidingJump _ _ _ _ - finiteSlidingJump _ _ _ _ _ _| ≤ _
    rw [clipped_window hA hb hAT hh.le, finiteSlidingJump]
    exact e.trans (mul_le_mul_of_nonneg_left (clipped_width A T t hh.le) hK)
  have hvanish (t : ℝ) (ht : t ∉ Icc (A - h) T) : D t = 0 := by
    change slidingJump _ _ _ _ - finiteSlidingJump _ _ _ _ _ _ = 0
    rw [slidingJump_sub_finite_eq hA hb hAT hh.le]
    rw [clipped_eq_outside A T t hh.le ht, intervalIntegral.integral_same]
    simp
  let M := (Icc (A - h) T).indicator (fun _ => (K*h)^2)
  have hi : Integrable M := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hsq (t : ℝ) : (D t)^2 ≤ M t := by
    by_cases ht : t ∈ Icc (A - h) T
    · simp only [M, indicator_of_mem ht]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound t) 2
    · simp [M, ht, hvanish t ht]
  have hi' := integral_mono_of_nonneg (ae_of_all _ (fun t => sq_nonneg (D t))) hi
    (ae_of_all _ hsq)
  have hlen : 0 ≤ T - (A-h) := by linarith
  change (∫ t : ℝ, (D t)^2) / h ≤ K^2 * (T-A+h) * h
  apply (div_le_iff₀ hh).mpr
  calc
    _ ≤ ∫ t : ℝ, M t := hi'
    _ = _ := by
      rw [show (∫ t : ℝ, M t) = volume.real (Icc (A - h) T) • (K*h)^2 from
        integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, max_eq_left hlen,
        smul_eq_mul]
      ring

/-- Absolute physical energy of the finite right-edge reading. -/
def finiteSlidingEnergy (X : ℕ) (A T u h : ℝ) : ℝ :=
  (∫ t : ℝ, (finiteSlidingJump X A T u h t)^2) / h

private theorem sq_le_twice (x y : ℝ) : x^2 ≤ 2*y^2 + 2*(x-y)^2 := by
  nlinarith [sq_nonneg (2*y-x)]

/-- An upper bound on the absolute finite reading transfers to the full contour. -/
theorem slidingEnergy_le_cutoffTwo {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hh : 0 < h) (u : ℝ) :
    slidingEnergy (windowHeights 0 T) (jumpExcess A u) h ≤
      2 * finiteSlidingEnergy 2 A T u h +
      2 * ((|(Real.exp (3*u/2) - 1) / (2*Real.pi)| * ((1 + Real.log 2) / 2))^2 *
        (T - A + h) * h) := by
  let J := slidingJump (windowHeights 0 T) (jumpExcess A u) h
  let F := finiteSlidingJump 2 A T u h
  let D := fun t => J t - F t
  have hj : Integrable (fun t => (J t)^2) := slidingJump_sq_integrable _ _ _
  have hd : Integrable (fun t => (D t)^2) := window_error_sq_integrable hA hb hAT hh.le 2 u
  have hm : AEStronglyMeasurable F volume := by
    have hjm : AEStronglyMeasurable J volume := (slidingJump_integrable _ _ _).aestronglyMeasurable
    have hdm : AEStronglyMeasurable D volume :=
      (window_error_continuous hA hb hAT hh.le 2 u).aestronglyMeasurable
    exact (hjm.sub hdm).congr (ae_of_all _ (fun t => sub_sub_cancel (J t) (F t)))
  have hf : Integrable (fun t => (F t)^2) := by
    apply ((hj.const_mul 2).add (hd.const_mul 2)).mono' (hm.pow 2)
    apply ae_of_all
    intro t
    change ‖(F t)^2‖ ≤ 2*(J t)^2 + 2*(D t)^2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (F t))]
    simpa only [D, sub_sq_comm (F t) (J t)] using sq_le_twice (F t) (J t)
  have he := integral_mono hj ((hf.const_mul 2).add (hd.const_mul 2))
    (fun t => sq_le_twice (J t) (F t))
  change (∫ t : ℝ, (J t)^2) ≤ ∫ t : ℝ, 2*(F t)^2 + 2*(D t)^2 at he
  rw [integral_add (hf.const_mul 2) (hd.const_mul 2), integral_const_mul, integral_const_mul] at he
  have hscaled := div_le_div_of_nonneg_right he hh.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at hscaled
  exact hscaled.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cutoffTwo_sliding_error_energy_le hA hb hAT hh u) (by norm_num)))

/-- On thin schedules the absolute cutoff-two energy is itself an RH criterion.
The arithmetic smallness of this finite right-edge reading is open. -/
theorem cofinal_cutoffTwo_energy_iff_RH {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) {T h : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hAT : ∀ n, A ≤ T n) (hh : ∀ n, 0 < h n)
    (hthin : Tendsto (fun n => (T n - A + h n) * h n) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, finiteSlidingEnergy 2 A (T n) u (h n) < ε) ↔
      RiemannHypothesis := by
  let K := |(Real.exp (3*u/2) - 1) / (2*Real.pi)| * ((1 + Real.log 2) / 2)
  let L := fun n => K^2 * (T n - A + h n) * h n
  have hL : Tendsto L atTop (𝓝 0) := by
    simpa [L, mul_assoc] using hthin.const_mul (K^2)
  constructor
  · intro hsmall
    apply (cofinal_slidingEnergy_iff_RH hA hb hu hT hh).mp
    intro ε hε N
    have he : 0 < ε/4 := by linarith
    obtain ⟨B, hB⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds he))
    obtain ⟨n, hn, hfn⟩ := hsmall _ he (max N B)
    refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
    have hbnd : slidingEnergy (windowHeights 0 (T n)) (jumpExcess A u) (h n) ≤
        2 * finiteSlidingEnergy 2 A (T n) u (h n) + 2 * L n :=
      slidingEnergy_le_cutoffTwo hA hb (hAT n) (hh n) u
    linarith only [hfn, hB n ((le_max_right _ _).trans hn), hbnd]
  · intro hr ε hε N
    have hz (x : ℝ) : jumpExcess A u x = 0 :=
      sub_eq_zero.mpr ((PrimeMellinJumps.all_one_prime_jumps_iff_RH hA hb hu).mpr hr x)
    obtain ⟨B, hB⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds hε))
    let n := max N B
    have hJ (t : ℝ) : slidingJump (windowHeights 0 (T n)) (jumpExcess A u) (h n) t = 0 := by
      simp [slidingJump_eq, hz]
    have hfn : finiteSlidingEnergy 2 A (T n) u (h n) ≤ L n := by
      simpa [finiteSlidingEnergy, hJ, L, K] using
        cutoffTwo_sliding_error_energy_le hA hb (hAT n) (hh n) u
    exact ⟨n, le_max_left _ _, hfn.trans_lt (hB n (le_max_right _ _))⟩

/-- info: 'RiemannResearch.Analysis.PrimeMellinSlidingCutoff.signedPrefix_sub_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedPrefix_sub_finite

/-- info: 'RiemannResearch.Analysis.PrimeMellinSlidingCutoff.cutoffTwo_sliding_error_energy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoffTwo_sliding_error_energy_le

/-- info: 'RiemannResearch.Analysis.PrimeMellinSlidingCutoff.cofinal_cutoffTwo_energy_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_cutoffTwo_energy_iff_RH

end RiemannResearch.Analysis.PrimeMellinSlidingCutoff
