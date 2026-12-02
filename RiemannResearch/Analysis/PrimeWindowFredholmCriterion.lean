import RiemannResearch.Analysis.ActualVoidGapTransfer
import RiemannResearch.Analysis.EndpointMarkedWindow
import RiemannResearch.Analysis.SinePalmRankTail
import RiemannResearch.Analysis.PrimeRectangleTruncation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Real

/-!
# Bonferroni bounds for the clipped contour window

The target is the ordinary sine Fredholm series. The reduced Palm kernel
appears only in a proof of positivity after restoring its rank - one term.
Fixed - order convergence is sufficient by first fixing an odd or even bonferroniCut.
The Fredholm expansion and spacing interpretation are classical, see
https://doi.org/10.1214/EJP.v20-4436 and https://arxiv.org/abs/2311.13441.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryPositiveGap SinePalmRankTail
open RiemannResearch.RH.Pareto.ResidueMellin

/-- Number of occurrence labels in the clipped window, including ties. -/
def clippedLabelCount (T h t : ℝ) : ℕ :=
  Ncount 0 (min T (t + h)) - Ncount 0 (min T t)

private theorem clippedPrefix_mono (T : ℝ) : Monotone (fun b => Ncount 0 (min T b)) := by
  intro a b hab
  change Ncount 0 (min T a) ≤ Ncount 0 (min T b)
  rw [← cutoffPrefixCount_eq, ← cutoffPrefixCount_eq]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, h.trans hab⟩

private theorem count_meas (T h : ℝ) : Measurable (clippedLabelCount T h) := by
  have m := (clippedPrefix_mono T).measurable
  exact (m.comp (measurable_id.add_const h)).sub m

theorem clippedLabelCount_primeWindow {A T h t : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hh : 0 ≤ h) (ht : t ∈ Ioc 0 T) :
    (clippedLabelCount T h t : ℝ) = primeWindow A T h t := by
  have hn : Ncount 0 (min T t) ≤ Ncount 0 (min T (t + h)) :=
    clippedPrefix_mono T (le_add_of_nonneg_right hh)
  rw [clippedLabelCount, Nat.cast_sub hn,
    min_eq_right ht.2, primeWindow, if_pos ht, primePrefix_eq_count hA hb,
    primePrefix_eq_count hA hb]

def windowBinomialMoment (T h : ℝ) (k : ℕ) : ℝ :=
  (∫ t in Ioc 0 T, ((clippedLabelCount T h t).choose k : ℝ)) / T

private theorem count_integrable (T h : ℝ) (k : ℕ) :
    IntegrableOn (fun t => ((clippedLabelCount T h t).choose k : ℝ)) (Ioc 0 T) := by
  have hm := (measurable_of_countable (f := fun n : ℕ => (n.choose k : ℝ))).comp (count_meas T h)
  have hfin : volume (Ioc 0 T) ≠ ⊤ := by simp
  apply (integrableOn_const (C := ((Ncount 0 T).choose k : ℝ)) hfin).mono'
    hm.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  apply Nat.cast_le.mpr (Nat.choose_le_choose k _)
  unfold clippedLabelCount
  apply (Nat.sub_le _ _).trans
  rw [← cutoffPrefixCount_eq]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)

private def zeroStarts (T h : ℝ) := {t : ℝ | clippedLabelCount T h t = 0} ∩ Ioc 0 T

def clippedVoid (T h : ℝ) := volume.real (zeroStarts T h) / T

theorem clippedVoid_terminal_error {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 < T) (hh : 0 ≤ h) :
    0 ≤ clippedVoid T h - primeVoidFraction A T h ∧
    clippedVoid T h - primeVoidFraction A T h ≤ h / T := by
  let E := {t : ℝ | t ∈ Ioo 0 (T - h) ∧ primePrefix A (t + h) = primePrefix A t}
  have equiv {t : ℝ} (ht : t ∈ Ioo 0 (T - h)) :
      clippedLabelCount T h t = 0 ↔ primePrefix A (t + h) = primePrefix A t := by
    have hx : t + h ≤ T := (lt_sub_iff_add_lt.mp ht.2).le
    have ht' : t ∈ Ioc 0 T := ⟨ht.1,(le_add_of_nonneg_right hh).trans hx⟩
    have e := clippedLabelCount_primeWindow hA hb hh ht'
    rw [primeWindow, if_pos ht', min_eq_right hx] at e
    constructor
    · intro z; rw [z, Nat.cast_zero] at e; linarith
    · intro z; rw [z, sub_self] at e; exact_mod_cast e
  have fit : E ⊆ zeroStarts T h := fun t ht =>
    ⟨(equiv ht.1).2 ht.2, ht.1.1, by linarith [ht.1.2]⟩
  have cover : zeroStarts T h ⊆ E ∪ Icc (T - h) T := by
    intro t ht
    by_cases hx : t < T - h
    · exact Or.inl ⟨⟨ht.2.1, hx⟩,(equiv ⟨ht.2.1, hx⟩).1 ht.1⟩
    · exact Or.inr ⟨le_of_not_gt hx, ht.2.2⟩
  have hf : volume (zeroStarts T h) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Ioc 0 T) ≠ ⊤) (measure_mono inter_subset_right)
  have hg : volume (E ∪ Icc (T - h) T) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_union_le _ _)
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hf (measure_mono fit), by simp⟩
  have h₁ := measureReal_mono (μ := volume) fit hf
  have h₂ := (measureReal_mono (μ := volume) cover hg).trans (measureReal_union_le _ _)
  rw [Real.volume_real_Icc, show T - (T - h)=h by ring, max_eq_left hh] at h₂
  change 0 ≤ volume.real (zeroStarts T h) / T - volume.real E / T ∧ _
  change _ ∧ volume.real (zeroStarts T h) / T - volume.real E / T ≤ h / T
  rw [← sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr h₁) hT.le, div_le_div_of_nonneg_right (by linarith) hT.le⟩

def bonferroniCut (a : ℕ → ℝ) (m : ℕ) := ∑ k ∈ Finset.range (m + 1), (-1 : ℝ)^k * a k

private theorem count_bonferroni (n m : ℕ) :
    bonferroniCut (fun k => (n.choose k : ℝ)) (2 * m + 1) ≤ (if n=0 then (1 : ℝ) else 0) ∧
    (if n=0 then (1 : ℝ) else 0) ≤ bonferroniCut (fun k => (n.choose k : ℝ)) (2 * m) := by
  cases n with
  | zero =>
    have e (r : ℕ) : bonferroniCut (fun k => ((0:ℕ).choose k : ℝ)) r = 1 := by
      rw [bonferroniCut, Finset.sum_range_succ']; simp [Nat.choose_zero_succ]
    simp [e]
  | succ n =>
    have e (r : ℕ) : bonferroniCut (fun k => ((n + 1).choose k : ℝ)) r =
        (-1 : ℝ)^r * (n.choose r : ℝ) := by
      change ∑ j ∈ Finset.range (r + 1), (-1 : ℝ)^j * ((n + 1).choose j : ℝ) = _
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := r))
    rw [e, e]
    simp [pow_succ, pow_mul]

/-- The clipped zero probability lies between the two finite integrated cuts. -/
theorem clippedVoid_bonferroni {T : ℝ} (hT : 0 < T) (h : ℝ) (m : ℕ) :
    bonferroniCut (windowBinomialMoment T h) (2 * m + 1) ≤ clippedVoid T h ∧
      clippedVoid T h ≤ bonferroniCut (windowBinomialMoment T h) (2 * m) := by
  let μ := volume.restrict (Ioc 0 T)
  let C := clippedLabelCount T h
  let Z := {t | C t = 0}.indicator (fun _ => (1 : ℝ))
  let P := fun r t => bonferroniCut (fun k => ((C t).choose k : ℝ)) r
  have hZset : MeasurableSet {t | C t = 0} := (count_meas T h) (measurableSet_singleton 0)
  have hZ (t : ℝ) : Z t = if C t = 0 then 1 else 0 := by
    simp [Z, Set.indicator]
  have hzi : Integrable Z μ := by
    change Integrable ({t | C t = 0}.indicator (fun _ => (1 : ℝ))) μ
    exact (integrableOn_const (by simp : volume (Ioc 0 T) ≠ ⊤)).indicator hZset
  have hz : clippedVoid T h = (∫ t, Z t ∂μ) / T := by
    unfold clippedVoid zeroStarts
    change _ = (∫ t, {t | C t = 0}.indicator 1 t ∂μ) / T
    rw [integral_indicator_one hZset]
    simp only [μ, Measure.real, Measure.restrict_apply hZset] <;> rfl
  have hi (k : ℕ) : Integrable (fun t => (-1 : ℝ)^k * ((C t).choose k : ℝ)) μ :=
    (count_integrable T h k).const_mul _
  have hpi (r : ℕ) : Integrable (P r) μ := integrable_finsetSum _ (fun k _ => hi k)
  have he (r : ℕ) : bonferroniCut (windowBinomialMoment T h) r = (∫ t, P r t ∂μ) / T := by
    unfold bonferroniCut windowBinomialMoment
    change _ = (∫ t, ∑ k ∈ Finset.range (r + 1), (-1 : ℝ)^k * ((C t).choose k : ℝ) ∂μ) / T
    rw [integral_finsetSum _ (fun k _ => hi k)]
    simp only [integral_const_mul, Finset.sum_div, mul_div_assoc, C, μ]
  rw [he, he, hz]
  exact ⟨div_le_div_of_nonneg_right (integral_mono (hpi _) hzi (fun t =>
    by simpa only [hZ] using (count_bonferroni (C t) m).1)) hT.le,
    div_le_div_of_nonneg_right (integral_mono hzi (hpi _) (fun t =>
    by simpa only [hZ] using (count_bonferroni (C t) m).2)) hT.le⟩

/-- Full stationary sine Gram matrix on a tuple of k points. -/
def stationarySineGram {k : ℕ} (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of (fun i j => Real.sinc (Real.pi * (x i - x j)))

theorem stationarySineGram_det_bounds {k : ℕ} (x : Fin k → ℝ) :
    0 ≤ (stationarySineGram x).det ∧ (stationarySineGram x).det ≤ 1 := by
  let a := fun i => Real.sinc (Real.pi * x i)
  have e : stationarySineGram x = Matrix.of (fun i j => reducedSineKernel (x i) (x j)) +
      Matrix.vecMulVec a (star a) := by
    ext i j
    change _ = reducedSineKernel (x i) (x j) + a i * star (a j)
    simp [stationarySineGram, reducedSineKernel, a]
  have hp : (stationarySineGram x).PosSemidef := by
    rw [e]
    exact (reducedSineKernel_posSemidef x).add (Matrix.posSemidef_vecMulVec_self_star a)
  have ht : (1 - stationarySineGram x).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, stationarySineGram, Matrix.sub_apply]
  exact ⟨hp.det_nonneg, hp.det_le_exp_neg_trace_defect.trans_eq (by simp [ht])⟩

/-- The three-cycle term in the required third factorial coefficient. -/
theorem stationarySineGram_det_three (x : Fin 3 → ℝ) :
    let M := stationarySineGram x
    M.det = 1 - M 0 1 ^ 2 - M 1 2 ^ 2 - M 0 2 ^ 2 + 2 * M 0 1 * M 1 2 * M 0 2 := by
  let M := stationarySineGram x
  have diag (i : Fin 3) : M i i = 1 := by simp [M, stationarySineGram]
  have sym (i j : Fin 3) : M j i = M i j := by
    change Real.sinc (Real.pi * (x j - x i)) = Real.sinc (Real.pi * (x i - x j))
    rw [show Real.pi * (x j - x i) = -(Real.pi * (x i - x j)) by ring, Real.sinc_neg]
  change M.det = _
  rw [Matrix.det_fin_three, diag, diag, diag, sym 0 1, sym 1 2, sym 0 2]
  ring

def sineWindowCoefficient (q : ℝ) (k : ℕ) : ℝ :=
  (∫ x in (univ.pi fun _ : Fin k => Ioc 0 q), (stationarySineGram x).det) / k.factorial

def sineFredholmVoid (q : ℝ) : ℝ := ∑' k : ℕ, (-1 : ℝ)^k * sineWindowCoefficient q k

theorem sineWindowCoefficient_bounds {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    0 ≤ sineWindowCoefficient q k ∧ sineWindowCoefficient q k ≤ q^k / k.factorial := by
  let B := univ.pi fun _ : Fin k => Ioc 0 q
  have hB : (volume B).toReal = q^k := by
    simpa [B] using Real.volume_pi_Ioc_toReal (a := fun _ : Fin k => (0 : ℝ))
      (b := fun _ => q) (fun _ => hq)
  have hi : IntegrableOn (fun _ : Fin k → ℝ => (1 : ℝ)) B :=
    integrableOn_const (by simp [B, Real.volume_pi_Ioc])
  have h := norm_integral_le_of_norm_le (μ := volume.restrict B)
    (f := fun x => (stationarySineGram x).det) hi (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (stationarySineGram_det_bounds x).1]
      exact (stationarySineGram_det_bounds x).2)
  unfold sineWindowCoefficient
  constructor
  · exact div_nonneg (integral_nonneg fun x => (stationarySineGram_det_bounds x).1) (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, mul_one] at h
    exact (le_abs_self _).trans (h.trans_eq hB)

/-- Fixed - order convergence for the clipped signed contour counts implies the
pointwise Fredholm void limit at this width. -/
theorem unfoldedVoid_of_factorialMoments {A q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hq : 0 < q)
    (hm : ∀ k, Tendsto (fun T => windowBinomialMoment T (q / unfoldingScale T) k)
      atTop (𝓝 (sineWindowCoefficient q k))) :
    Tendsto (fun T => unfoldedVoid A T q) atTop (𝓝 (sineFredholmVoid q)) := by
  let a := sineWindowCoefficient q
  have hs : Summable (fun k : ℕ => (-1 : ℝ)^k * a k) := by
    apply (NormedSpace.expSeries_div_hasSum_exp q).summable.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sineWindowCoefficient_bounds hq.le k).1]
    exact (sineWindowCoefficient_bounds hq.le k).2
  have hc (m : ℕ) : Tendsto (fun T => bonferroniCut (windowBinomialMoment T (q / unfoldingScale T)) m)
      atTop (𝓝 (bonferroniCut a m)) := tendsto_finsetSum _ fun k _ => (hm k).const_mul _
  have inds (b : ℕ) : Tendsto (fun m : ℕ => 2 * m + b) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro M
    exact ⟨M, fun m hm => by omega⟩
  have hp := hs.hasSum.tendsto_sum_nat
  have hOdd : Tendsto (fun m => bonferroniCut a (2 * m + 1)) atTop (𝓝 (sineFredholmVoid q)) :=
    hp.comp (inds 2)
  have hEven : Tendsto (fun m => bonferroniCut a (2 * m)) atTop (𝓝 (sineFredholmVoid q)) :=
    hp.comp (inds 1)
  have hc0 : Tendsto (fun T => clippedVoid T (q / unfoldingScale T)) atTop (𝓝 (sineFredholmVoid q)) := by
    apply tendsto_order.2
    constructor
    · intro z hz
      obtain ⟨m, hm⟩ := (hOdd.eventually_const_lt hz).exists
      filter_upwards [(hc _).eventually_const_lt hm, eventually_gt_atTop (0 : ℝ)] with T ht hT
      exact ht.trans_le (clippedVoid_bonferroni hT _ m).1
    · intro z hz
      obtain ⟨m, hm⟩ := (hEven.eventually_lt_const hz).exists
      filter_upwards [(hc _).eventually_lt_const hm, eventually_gt_atTop (0 : ℝ)] with T ht hT
      exact lt_of_le_of_lt (clippedVoid_bonferroni hT _ m).2 ht
  have hl : Tendsto (fun T : ℝ => q / unfoldingScale T / T) atTop (𝓝 0) := by
    have hg : Tendsto unfoldingScale atTop atTop :=
      Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
    simpa [div_eq_mul_inv, mul_assoc] using
      (((tendsto_inv_atTop_zero.comp hg).const_mul q).mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have he := eventually_gt_atTop (1 : ℝ)
  have hbounds := he.mono fun T hT => clippedVoid_terminal_error hA hb (zero_lt_one.trans hT)
    (div_nonneg hq.le (show 0 ≤ unfoldingScale T from div_nonneg (Real.log_nonneg hT.le) (by positivity)))
  have hd := squeeze_zero' (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2) hl
  have H := hc0.sub hd
  simpa only [sub_sub_cancel, sub_zero, unfoldedVoid] using H

/-- The exact third signed - contour observable is the falling cubic. -/
theorem windowBinomialMoment_three {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hh : 0 ≤ h) :
    windowBinomialMoment T h 3 =
      (∫ t in Ioc 0 T, let c := primeWindow A T h t; c * (c - 1) * (c - 2) / 6) / T := by
  unfold windowBinomialMoment
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [← clippedLabelCount_primeWindow hA hb hh ht]
  generalize clippedLabelCount T h t = n
  rcases n with _ | n
  · norm_num [Nat.choose]
  rcases n with _ | n
  · norm_num [Nat.choose]
  rcases n with _ | n
  · norm_num [Nat.choose]
  have hc := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
  norm_num [Nat.descFactorial_succ, Nat.factorial] at hc
  have e := congrArg (fun v : ℕ => (v : ℝ)) hc
  push_cast at e ⊢
  nlinarith only [e]

/-- The fixed-width factorial criterion followed by the void slope transfer.
Differentiability of the classical sine Fredholm series is a model input. -/
theorem consecutiveSurvival_of_sineWindowMoments {A q v : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hq : 0 < q)
    (hm : ∀ x, 0 < x → ∀ k, Tendsto
      (fun T => windowBinomialMoment T (x / unfoldingScale T) k)
      atTop (𝓝 (sineWindowCoefficient x k)))
    (hd : HasDerivAt sineFredholmVoid v q) :
    Tendsto (fun T => consecutiveSurvival T q) atTop (𝓝 (-v)) :=
  consecutiveSurvival_of_void hA hb hq
    (fun x hx => unfoldedVoid_of_factorialMoments hA hb hx (hm x hx)) hd

/-- The upward right contour increment at zero frequency is bounded uniformly
by its physical width times the absolutely convergent Mangoldt series. -/
theorem rightLandauLine_zero_le_width {a b : ℝ} (hab : a ≤ b) :
    ‖ZeroOrdinate.rightLandauLine a b 0‖ ≤ (1 / (2 * Real.pi)) *
      ((∑' n : ℕ, ZeroOrdinate.mangoldtSquareCoeff n) * (b - a)) := by
  let f := fun n : ℕ => (ZeroOrdinate.mangoldtSquareCoeff n : ℂ) *
    ZeroOrdinate.finitePhaseKernel a b (0 - Real.log n)
  have hg := ZeroOrdinate.summable_mangoldtSquareCoeff.mul_right (b - a)
  have kernel (u : ℝ) : ‖ZeroOrdinate.finitePhaseKernel a b u‖ ≤ b - a := by
    rw [← ZeroOrdinate.integral_phase_eq_finitePhaseKernel]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t : ℝ => Complex.exp (((u : ℂ) * Complex.I) * t))
      (C := 1) (fun t _ => by simp [Complex.norm_exp])
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h
  have hbound (n : ℕ) : ‖f n‖ ≤ ZeroOrdinate.mangoldtSquareCoeff n * (b - a) := by
    rw [show f n = _ * _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ZeroOrdinate.mangoldtSquareCoeff_nonneg n)]
    apply mul_le_mul_of_nonneg_left _ (ZeroOrdinate.mangoldtSquareCoeff_nonneg n)
    exact kernel _
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) hbound hg
  have h := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hbound hg)
  rw [tsum_mul_right] at h
  rw [ZeroOrdinate.rightLandauLine_eq_kernel_tsum, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [mul_zero, zero_div, Real.exp_zero]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Exact signed remainder when the right contour increment r is removed. -/
theorem fallingCubic_sub_edge (c r : ℝ) :
    c * (c - 1) * (c - 2) - (c - r) * (c - r - 1) * (c - r - 2) =
      r * (3 * c^2 - 6 * c + 2) + r^2 * (3 - 3 * c) + r^3 := by ring

/-- First absolute deviation from one occurrence in the signed, clipped contour window. -/
def primeWindowAbsoluteDeviation (A T h : ℝ) : ℝ :=
  (∫ t in Ioc 0 T, |primeWindow A T h t - 1|) / T

private theorem nat_window_abs_one (m : ℕ) :
    |(m : ℝ) - 1| = (m : ℝ) - 1 + 2 * (if m = 0 then 1 else 0 : ℝ) := by
  cases m with
  | zero => norm_num
  | succ m =>
    simp [Nat.cast_succ, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]

/-- At finite height integrality identifies the first absolute deviation with the void
and the first binomial moment. No model of the ordinates enters the identity. -/
theorem primeWindowAbsoluteDeviation_eq_clipped {A T h : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 0 < T) (hh : 0 ≤ h) :
    primeWindowAbsoluteDeviation A T h =
      windowBinomialMoment T h 1 - 1 + 2 * clippedVoid T h := by
  let μ := volume.restrict (Ioc 0 T)
  let C := clippedLabelCount T h
  let Z := {t | C t = 0}.indicator (fun _ => (1 : ℝ))
  have hZset : MeasurableSet {t | C t = 0} := (count_meas T h) (measurableSet_singleton 0)
  have hZ (t : ℝ) : Z t = if C t = 0 then 1 else 0 := by
    simp [Z, Set.indicator]
  have hzi : Integrable Z μ := by
    change Integrable ({t | C t = 0}.indicator (fun _ => (1 : ℝ))) μ
    exact (integrableOn_const (by simp : volume (Ioc 0 T) ≠ ⊤)).indicator hZset
  have hz : clippedVoid T h = (∫ t, Z t ∂μ) / T := by
    unfold clippedVoid zeroStarts
    change _ = (∫ t, {t | C t = 0}.indicator 1 t ∂μ) / T
    rw [integral_indicator_one hZset]
    simp only [μ, Measure.real, Measure.restrict_apply hZset] <;> rfl
  have hi : Integrable (fun t => (C t : ℝ)) μ := by
    simpa [C, μ, IntegrableOn] using (count_integrable T h 1)
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) μ :=
    integrableOn_const (by simp : volume (Ioc 0 T) ≠ ⊤)
  have hi1 : (∫ _ : ℝ, (1 : ℝ) ∂μ) = T := by
    change (∫ _ in Ioc (0 : ℝ) T, (1 : ℝ)) = T
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le]
    simp
  have hm : windowBinomialMoment T h 1 = (∫ t, (C t : ℝ) ∂μ) / T := by
    simp [windowBinomialMoment, C, μ]
  have he : (∫ t in Ioc 0 T, |primeWindow A T h t - 1|) =
      ∫ t, ((C t : ℝ) - 1) + 2 * Z t ∂μ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change |primeWindow A T h t - 1| = (C t : ℝ) - 1 + 2 * Z t
    rw [← clippedLabelCount_primeWindow hA hb hh ht, hZ]
    exact nat_window_abs_one (C t)
  unfold primeWindowAbsoluteDeviation
  have his : Integrable (fun t => (C t : ℝ) - 1) μ := hi.sub hone
  rw [he, integral_add his (hzi.const_mul 2), integral_sub hi hone,
    integral_const_mul, hi1, hm, hz]
  field_simp [hT.ne']

/-- The signed contour has exactly the occurrence-count first moment when the width
is below the base height of the contour. -/
theorem windowBinomialMoment_one_eq_height {A T h : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hh : 0 ≤ h) (hhA : h ≤ A) :
    windowBinomialMoment T h 1 = (Ncount 0 T : ℝ) * h / T := by
  have he : (∫ t in Ioc 0 T, (clippedLabelCount T h t : ℝ)) =
      ∫ t : ℝ, ActualZeroWindowVariance.actualWindowCount T h t := calc
    _ = ∫ t in Ioc 0 T, primeWindow A T h t :=
      setIntegral_congr_fun measurableSet_Ioc
        (fun _ ht => clippedLabelCount_primeWindow hA hb hh ht)
    _ = ∫ t : ℝ, primeWindow A T h t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by simp [primeWindow, ht])
    _ = _ := integral_congr_ae (primeWindow_eq_actual_ae hA hb T hh)
  calc
    windowBinomialMoment T h 1 = (∫ t in Ioc 0 T, (clippedLabelCount T h t : ℝ)) / T := by
      simp [windowBinomialMoment]
    _ = _ := by
      rw [he, ActualZeroWindowVariance.integral_actualWindowCount T h hh
        (width_below_copies hb hhA)]

/-- For every fixed positive width the contour first absolute moment differs from twice
the physical void by a term tending to q - 1. -/
theorem primeWindowAbsoluteDeviation_sub_void_tendsto {A q : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hq : 0 < q) :
    Tendsto (fun T : ℝ => primeWindowAbsoluteDeviation A T (q / unfoldingScale T) -
      2 * unfoldedVoid A T q) atTop (𝓝 (q - 1)) := by
  have hs : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hh0 : Tendsto (fun T : ℝ => q / unfoldingScale T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul q
  have hterm : Tendsto (fun T : ℝ => q / unfoldingScale T / T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hh0.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  let b := fun T : ℝ => clippedVoid T (q / unfoldingScale T) - unfoldedVoid A T q
  have hscale {T : ℝ} (hT : 1 < T) : 0 < unfoldingScale T :=
    div_pos (Real.log_pos hT) (by positivity)
  have hbnd : ∀ᶠ T : ℝ in atTop, 0 ≤ b T ∧ b T ≤ q / unfoldingScale T / T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact clippedVoid_terminal_error hA hb (zero_lt_one.trans hT) (div_nonneg hq.le (hscale hT).le)
  have hB : Tendsto b atTop (𝓝 0) :=
    squeeze_zero' (hbnd.mono (fun _ h => h.1)) (hbnd.mono (fun _ h => h.2)) hterm
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have hl : Tendsto (fun T : ℝ => q * ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) -
      1 + 2 * b T) atTop (𝓝 (q - 1)) := by
    simpa using (((hn.const_mul q).sub (tendsto_const_nhds (x := (1 : ℝ)))).add (hB.const_mul 2))
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hh0.eventually_lt_const hA] with T hT hw
  have hh : 0 ≤ q / unfoldingScale T := div_nonneg hq.le (hscale hT).le
  rw [primeWindowAbsoluteDeviation_eq_clipped hA hb (zero_lt_one.trans hT) hh,
    windowBinomialMoment_one_eq_height hA hb hh hw.le]
  dsimp only [b]
  field_simp [(zero_lt_one.trans hT).ne', (hscale hT).ne']
  ring

/-- The only remaining scalar estimate for a proposed fixed-width void limit z. -/
theorem unfoldedVoid_tendsto_iff_primeWindowAbsoluteDeviation {A q z : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hq : 0 < q) :
    Tendsto (fun T : ℝ => unfoldedVoid A T q) atTop (𝓝 z) ↔
    Tendsto (fun T : ℝ => primeWindowAbsoluteDeviation A T (q / unfoldingScale T))
      atTop (𝓝 (2 * z + q - 1)) := by
  have hv := primeWindowAbsoluteDeviation_sub_void_tendsto hA hb hq
  constructor
  · intro hx
    have hl := hv.add (hx.const_mul 2)
    simpa only [sub_add_cancel, show q - 1 + 2 * z = 2 * z + q - 1 by ring] using hl
  · intro hx
    have hl := (hx.sub hv).const_mul (1 / 2 : ℝ)
    have hz : (1 / 2 : ℝ) * ((2 * z + q - 1) - (q - 1)) = z := by ring
    rw [hz] at hl
    apply hl.congr'
    exact Eventually.of_forall (fun T => by dsimp only; ring)

/-- Unit-width form for the actual occurrence void, valid for any proposed value z. -/
theorem unitVoid_tendsto_iff_primeWindowAbsoluteDeviation {A z : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) :
    Tendsto (fun T : ℝ => unfoldedVoid A T 1) atTop (𝓝 z) ↔
    Tendsto (fun T : ℝ => primeWindowAbsoluteDeviation A T (1 / unfoldingScale T))
      atTop (𝓝 (2 * z)) := by
  simpa only [add_sub_cancel_right] using
    (unfoldedVoid_tendsto_iff_primeWindowAbsoluteDeviation (q := 1) (z := z) hA hb zero_lt_one)

/-- Reflection preserves height. Deleting all roots at or to the right of any cut
strictly to the right of the critical line preserves occupancy in every window. -/
theorem occupiedWindow_iff_below_rightCut {σ : ℝ} (hσ : 1 / 2 < σ) (T t h : ℝ) :
    (∃ ρ ∈ cutoff T, t < ρ.im ∧ ρ.im ≤ t + h) ↔
      ∃ ρ ∈ cutoff T, ρ.re < σ ∧ t < ρ.im ∧ ρ.im ≤ t + h := by
  constructor
  · rintro ⟨ρ, hρ, hlo, hhi⟩
    by_cases hr : ρ.re < σ
    · exact ⟨ρ, hρ, hr, hlo, hhi⟩
    · refine ⟨reflect ρ, reflect_mem hρ, ?_, ?_, ?_⟩
      · rw [reflect_re]
        linarith
      · simpa only [reflect_im] using hlo
      · simpa only [reflect_im] using hhi
  · rintro ⟨ρ, hρ, _, hlo, hhi⟩
    exact ⟨ρ, hρ, hlo, hhi⟩

/-- Starts of originally occupied, fitted windows emptied by deleting both reflected
outer bands at the site's moving threshold. -/
def endpointCreatedVoidStarts (T h : ℝ) : Set ℝ :=
  {t | t ∈ Ioo 0 (T - h) ∧ (∃ ρ ∈ cutoff T, t < ρ.im ∧ ρ.im ≤ t + h) ∧
    ¬ ∃ ρ ∈ cutoff T, 1 - bgstbLeftEndpoint T < ρ.re ∧ ρ.re < bgstbLeftEndpoint T ∧
      t < ρ.im ∧ ρ.im ≤ t + h}

def endpointCreatedVoidFraction (T h : ℝ) : ℝ :=
  volume.real (endpointCreatedVoidStarts T h) / T

/-- Every newly empty window after deletion of both bands contained a right-hand
occurrence. Its length charge therefore uses just the right inclusive count. -/
theorem endpointCreatedVoidFraction_bounds {T h : ℝ} (hT : 0 < T) (hh : 0 ≤ h) :
    0 ≤ endpointCreatedVoidFraction T h ∧
      endpointCreatedVoidFraction T h ≤ h * bgstbEndpointCount T / T := by
  classical
  let μ := volume.restrict (Icc (-h) T)
  let B := {t | t ∈ Ioo 0 (T - h) ∧ 1 ≤ endpointMarkedWindowCount T h t}
  have hm : Measurable (endpointMarkedWindowCount T h) := by
    unfold endpointMarkedWindowCount
    fun_prop (disch := exact measurableSet_Ico)
  have hs : MeasurableSet B := measurableSet_Ioo.inter (measurableSet_le measurable_const hm)
  have hsub : B ⊆ Icc (-h) T := by
    intro t ht
    have hw : t ∈ Ioo 0 (T - h) := ht.1
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hcreated : endpointCreatedVoidStarts T h ⊆ B := by
    rintro t ⟨hw, ⟨ρ, hρ, hlo, hhi⟩, hnone⟩
    have hright : ∃ z ∈ cutoff T, bgstbLeftEndpoint T ≤ z.re ∧ t < z.im ∧ z.im ≤ t + h := by
      by_cases hr : bgstbLeftEndpoint T ≤ ρ.re
      · exact ⟨ρ, hρ, hr, hlo, hhi⟩
      · have hl : ρ.re ≤ 1 - bgstbLeftEndpoint T := by
          by_contra! hc
          exact hnone ⟨ρ, hρ, hc, lt_of_not_ge hr, hlo, hhi⟩
        refine ⟨reflect ρ, reflect_mem hρ, ?_, ?_, ?_⟩
        · rw [reflect_re]
          linarith
        · simpa only [reflect_im] using hlo
        · simpa only [reflect_im] using hhi
    obtain ⟨z, hz, hβ, hzl, hzh⟩ := hright
    let i : Copies T := ⟨⟨z, hz⟩, ⟨0, multiplicity_pos hz⟩⟩
    have him : i ∈ endpointMarks T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩
    refine ⟨hw, ?_⟩
    rw [endpointMarkedWindowCount_eq_card]
    have hn : (1 : ℕ) ≤ ((endpointMarks T).filter
        (fun i => t < i.1.1.im ∧ i.1.1.im ≤ t + h)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨him, hzl, hzh⟩⟩
    exact_mod_cast hn
  have hmi : Integrable (endpointMarkedWindowCount T h) := by
    unfold endpointMarkedWindowCount
    apply integrable_finsetSum
    intro i _
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hbi : Integrable (B.indicator (fun _ => (1 : ℝ))) μ :=
    (integrableOn_const (by simp : volume (Icc (-h) T) ≠ ⊤)).indicator hs
  have hmono : (∫ t, B.indicator (fun _ => (1 : ℝ)) t ∂μ) ≤
      ∫ t, endpointMarkedWindowCount T h t ∂μ := by
    apply integral_mono hbi hmi.integrableOn
    intro t
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht]
      exact ht.2
    · rw [Set.indicator_of_notMem ht, endpointMarkedWindowCount_eq_card]
      positivity
  have hb : (∫ t, B.indicator (fun _ => (1 : ℝ)) t ∂μ) = volume.real B := by
    change (∫ t, B.indicator 1 t ∂μ) = volume.real B
    rw [integral_indicator_one hs]
    simp only [μ, Measure.real, Measure.restrict_apply hs, inter_eq_left.mpr hsub]
  have hmass : (∫ t, endpointMarkedWindowCount T h t ∂μ) = h * bgstbEndpointCount T := by
    have he := endpointMarkedWindowMean_eq (T := T) hh
    unfold endpointMarkedWindowMean at he
    have hden : T + h ≠ 0 := (add_pos_of_pos_of_nonneg hT hh).ne'
    field_simp [hden] at he
    exact he
  rw [hb, hmass] at hmono
  have hfin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc (-h) T) ≠ ⊤) (measure_mono hsub)
  have hle := (measureReal_mono (μ := volume) hcreated hfin).trans hmono
  exact ⟨div_nonneg measureReal_nonneg hT.le, div_le_div_of_nonneg_right hle hT.le⟩

/-- The site's dyadic decay makes the additional empty-window fraction little-o of its
physical width. The conclusion holds for every eventually positive choice of width. -/
theorem endpointCreatedVoidFraction_div_width_of_dyadic {H : ℝ → ℝ}
    (hh : ∀ᶠ T in atTop, 0 < H T)
    (hd : Asymptotics.IsLittleO atTop bgstbDyadicExcess
      (fun j : ℕ => (2 : ℝ) ^ j / (j : ℝ) ^ 2)) :
    Tendsto (fun T : ℝ => endpointCreatedVoidFraction T (H T) / H T) atTop (𝓝 0) := by
  have hF := bgstb_endpoint_iff_dyadicExcess.mpr hd
  have hn : ∀ᶠ T : ℝ in atTop, T / Real.exp 1 = 0 → bgstbEndpointCount T = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact fun h => ((div_pos hT (Real.exp_pos _)).ne' h).elim
  have hratio : Tendsto (fun T : ℝ => bgstbEndpointCount T / T) atTop (𝓝 0) := by
    have he := (Asymptotics.isLittleO_iff_tendsto' hn).mp hF
    apply (show Tendsto (fun T : ℝ => (bgstbEndpointCount T / (T / Real.exp 1)) / Real.exp 1)
        atTop (𝓝 0) from by simpa using he.div_const (Real.exp 1)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp
  apply squeeze_zero' _ _ hratio
  · filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with T hw hT
    exact div_nonneg (endpointCreatedVoidFraction_bounds hT hw.le).1 hw.le
  · filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with T hw hT
    apply (div_le_iff₀ hw).2
    exact (endpointCreatedVoidFraction_bounds hT hw.le).2.trans_eq (by ring)

/-- A finite Bonferroni cut is Lipschitz in the sum of its coefficient errors. -/
theorem bonferroniCut_abs_sub_le (a b : ℕ → ℝ) (r : ℕ) :
    |bonferroniCut a r - bonferroniCut b r| ≤
      ∑ k ∈ Finset.range (r + 1), |a k - b k| := by
  unfold bonferroniCut
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro k hk
  rw [← mul_sub, abs_mul, abs_pow]
  simp

/-- Adjacent even and odd cuts differ by exactly their last coefficient. -/
theorem bonferroniCut_even_sub_odd (a : ℕ → ℝ) (m : ℕ) :
    bonferroniCut a (2 * m) - bonferroniCut a (2 * m + 1) = a (2 * m + 1) := by
  have h : bonferroniCut a (2 * m + 1) =
      bonferroniCut a (2 * m) - a (2 * m + 1) := by
    unfold bonferroniCut
    rw [Finset.sum_range_succ]
    simp [pow_succ, pow_mul, sub_eq_add_neg]
  linarith

/-- A finite-order quantitative enclosure. No convergence assumption occurs here. -/
theorem clippedVoid_bonferroni_error {T : ℝ} (hT : 0 < T) (h : ℝ)
    (a : ℕ → ℝ) (m : ℕ) :
    let D := ∑ k ∈ Finset.range (2 * m + 2),
      |windowBinomialMoment T h k - a k|
    bonferroniCut a (2 * m + 1) - D ≤ clippedVoid T h ∧
      clippedVoid T h ≤ bonferroniCut a (2 * m) + D := by
  let f := windowBinomialMoment T h
  let D := ∑ k ∈ Finset.range (2 * m + 2), |f k - a k|
  change bonferroniCut a (2 * m + 1) - D ≤ clippedVoid T h ∧
    clippedVoid T h ≤ bonferroniCut a (2 * m) + D
  have he := bonferroniCut_abs_sub_le f a (2 * m)
  have ho := bonferroniCut_abs_sub_le f a (2 * m + 1)
  have hsum : (∑ k ∈ Finset.range (2 * m + 1), |f k - a k|) ≤ D := by
    have hD : D = (∑ k ∈ Finset.range (2 * m + 1), |f k - a k|) +
        |f (2 * m + 1) - a (2 * m + 1)| :=
      Finset.sum_range_succ (fun k => |f k - a k|) (2 * m + 1)
    rw [hD]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have he' : |bonferroniCut f (2 * m) - bonferroniCut a (2 * m)| ≤ D :=
    he.trans hsum
  have ho' : |bonferroniCut f (2 * m + 1) - bonferroniCut a (2 * m + 1)| ≤ D := by
    simpa only [D, show 2 * m + 1 + 1 = 2 * m + 2 by omega] using ho
  have hb := clippedVoid_bonferroni hT h m
  have hb₁ : bonferroniCut f (2 * m + 1) ≤ clippedVoid T h := hb.1
  have hb₂ : clippedVoid T h ≤ bonferroniCut f (2 * m) := hb.2
  constructor
  · have hc := (abs_le.mp ho').1
    linarith
  · have hc := (abs_le.mp he').2
    linarith

/-- Contained-window enclosure, retaining the terminal clipping error. -/
theorem primeVoidFraction_bonferroni_error {A T h : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hT : 0 < T) (hh : 0 ≤ h)
    (a : ℕ → ℝ) (m : ℕ) :
    let D := ∑ k ∈ Finset.range (2 * m + 2),
      |windowBinomialMoment T h k - a k|
    bonferroniCut a (2 * m + 1) - D - h / T ≤ primeVoidFraction A T h ∧
      primeVoidFraction A T h ≤ bonferroniCut a (2 * m) + D := by
  have he := clippedVoid_bonferroni_error hT h a m
  have hbnd := clippedVoid_terminal_error hA hb hT hh
  dsimp only at he ⊢
  constructor <;> linarith [he.1, he.2, hbnd.1, hbnd.2]

/-- Width of the finite sine enclosure, with its last coefficient kept first. -/
theorem sineBonferroni_enclosure_width {q : ℝ} (hq : 0 ≤ q) (m : ℕ) (D e : ℝ) :
    (bonferroniCut (sineWindowCoefficient q) (2 * m) + D) -
        (bonferroniCut (sineWindowCoefficient q) (2 * m + 1) - D - e) =
      sineWindowCoefficient q (2 * m + 1) + 2 * D + e ∧
    (bonferroniCut (sineWindowCoefficient q) (2 * m) + D) -
        (bonferroniCut (sineWindowCoefficient q) (2 * m + 1) - D - e) ≤
      q^(2 * m + 1) / (2 * m + 1).factorial + 2 * D + e := by
  have he := bonferroniCut_even_sub_odd (sineWindowCoefficient q) m
  have hbound := (sineWindowCoefficient_bounds hq (2 * m + 1)).2
  constructor <;> linarith

/-- The factorial-moment arithmetic premises may be restricted to positive
rational widths. Continuity and differentiability are explicit model inputs. -/
theorem consecutiveSurvival_of_rational_sineWindowMoments {A q v : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hq : 0 < q)
    (hm : ∀ x : ℚ, 0 < x → ∀ k, Tendsto
      (fun T => windowBinomialMoment T ((x : ℝ) / unfoldingScale T) k)
      atTop (𝓝 (sineWindowCoefficient (x : ℝ) k)))
    (hcont : ContinuousOn sineFredholmVoid (Ioi 0))
    (hd : HasDerivAt sineFredholmVoid v q) :
    Tendsto (fun T => consecutiveSurvival T q) atTop (𝓝 (-v)) :=
  consecutiveSurvival_of_rational_void hA hb hq hcont
    (fun x hx => unfoldedVoid_of_factorialMoments hA hb (by exact_mod_cast hx) (hm x hx)) hd

#print axioms clippedVoid_bonferroni_error
#print axioms primeVoidFraction_bonferroni_error
#print axioms sineBonferroni_enclosure_width
#print axioms consecutiveSurvival_of_rational_sineWindowMoments
#print axioms occupiedWindow_iff_below_rightCut
#print axioms endpointCreatedVoidFraction_bounds
#print axioms endpointCreatedVoidFraction_div_width_of_dyadic

#print axioms primeWindowAbsoluteDeviation_eq_clipped
#print axioms windowBinomialMoment_one_eq_height
#print axioms primeWindowAbsoluteDeviation_sub_void_tendsto
#print axioms unfoldedVoid_tendsto_iff_primeWindowAbsoluteDeviation
#print axioms unitVoid_tendsto_iff_primeWindowAbsoluteDeviation

#print axioms consecutiveSurvival_of_sineWindowMoments
#print axioms rightLandauLine_zero_le_width
#print axioms clippedVoid_terminal_error
#print axioms clippedVoid_bonferroni
#print axioms unfoldedVoid_of_factorialMoments
#print axioms windowBinomialMoment_three
end RiemannResearch.Analysis.PrimeCountingWindow
