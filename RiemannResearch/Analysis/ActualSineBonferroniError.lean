import RiemannResearch.Analysis.ActualCriticalBoxLaplace
import RiemannResearch.Probability.SineCountMomentRealization

/-!
# Finite errors for sine Laplace comparisons

Weighted Bonferroni brackets for two marked point counts have the same
orientation at a common order. Comparing the two brackets charges one model
coefficient in addition to the finite list of coefficient differences.
The single-window specialization evaluates every model coefficient using
the sine process's binomial moments. Taking w = 1 − exp(−t) gives a Laplace
test. The case w = 1 is the void test.
-/

noncomputable section
open MeasureTheory Finset

namespace RiemannResearch.Analysis.WeightedFactorialTest

/-- At even order the averaged remainder lies between zero and the next
unsigned coefficient, including for lists shorter than the order. -/
theorem mean_even_bonferroni {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : Ω → List ℝ)
    (hw : ∀ s a, a ∈ w s → a ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ k, Integrable (fun s => coefficient (w s) k) μ)
    (hv : Integrable (fun s => survival (w s)) μ) (m : ℕ) :
    let e := (∫ s, survival (w s) ∂μ) -
      ∑ i ∈ range (2*m), (-1 : ℝ)^i * ∫ s, coefficient (w s) i ∂μ
    0 ≤ e ∧ e ≤ ∫ s, coefficient (w s) (2*m) ∂μ := by
  have hsign : (-1 : ℝ)^(2*m) = 1 := by rw [pow_mul]; norm_num
  have hb (s : Ω) := weighted_bonferroni (w s) (hw s) (2*m)
  simp only [hsign, one_mul] at hb
  have ht : Integrable (fun s => truncation (w s) (2*m)) μ :=
    integrable_finsetSum _ (fun i _ => (hc i).const_mul _)
  have hi : (∫ s, truncation (w s) (2*m) ∂μ) =
      ∑ i ∈ range (2*m), (-1 : ℝ)^i * ∫ s, coefficient (w s) i ∂μ := by
    simp only [truncation, integral_finsetSum _ (fun i _ => (hc i).const_mul ((-1 : ℝ)^i)),
      integral_const_mul]
  dsimp only
  rw [← hi, ← integral_sub hv ht]
  exact ⟨integral_nonneg (fun s => (hb s).1),
    integral_mono (hv.sub ht) (hc _) (fun s => (hb s).2)⟩

/-- The model is the second measure. The sum includes the coefficient at 2m. -/
theorem finite_bonferroni_survival_error {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (w : Ω → List ℝ)
    (hw : ∀ s a, a ∈ w s → a ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ k, Integrable (fun s => coefficient (w s) k) μ)
    (hv : Integrable (fun s => survival (w s)) μ)
    (ν : Measure Ξ) (v : Ξ → List ℝ)
    (hw' : ∀ s a, a ∈ v s → a ∈ Set.Icc (0 : ℝ) 1)
    (hc' : ∀ k, Integrable (fun s => coefficient (v s) k) ν)
    (hv' : Integrable (fun s => survival (v s)) ν) (m : ℕ) :
    |(∫ s, survival (w s) ∂μ) - ∫ s, survival (v s) ∂ν| ≤
      (∑ i ∈ range (2*m+1), |(∫ s, coefficient (w s) i ∂μ) - ∫ s, coefficient (v s) i ∂ν|) +
        ∫ s, coefficient (v s) (2*m) ∂ν := by
  let k := 2*m
  let a := fun i => ∫ s, coefficient (w s) i ∂μ
  let b := fun i => ∫ s, coefficient (v s) i ∂ν
  let p := ∑ i ∈ range k, (-1 : ℝ)^i * a i
  let q := ∑ i ∈ range k, (-1 : ℝ)^i * b i
  let d := ∑ i ∈ range k, |a i - b i|
  have hp := mean_even_bonferroni μ w hw hc hv m
  have hq := mean_even_bonferroni ν v hw' hc' hv' m
  change 0 ≤ (∫ s, survival (w s) ∂μ) - p ∧ (∫ s, survival (w s) ∂μ) - p ≤ a k at hp
  change 0 ≤ (∫ s, survival (v s) ∂ν) - q ∧ (∫ s, survival (v s) ∂ν) - q ≤ b k at hq
  have he : p - q = ∑ i ∈ range k, (-1 : ℝ)^i * (a i - b i) := by
    dsimp only [p,q]
    simp only [mul_sub, sum_sub_distrib]
  have hd : |p-q| ≤ d := by
    rw [he, ← Real.norm_eq_abs]
    calc
      _ ≤ ∑ i ∈ range k, ‖(-1 : ℝ)^i * (a i - b i)‖ := norm_sum_le _ _
      _ = d := by simp [d, norm_mul, Real.norm_eq_abs]
  change |(∫ s, survival (w s) ∂μ) - ∫ s, survival (v s) ∂ν| ≤
    (∑ i ∈ range (k+1), |a i - b i|) + b k
  rw [sum_range_succ]
  change _ ≤ (d + |a k - b k|) + b k
  apply abs_le.mpr
  constructor
  · linarith only [hp.1, hq.2, (abs_le.mp hd).1, abs_nonneg (a k - b k)]
  · linarith only [hp.2, hq.1, (abs_le.mp hd).2, le_abs_self (a k - b k)]

theorem coefficient_constant_marks (n k : ℕ) (w : ℝ) :
    coefficient (List.replicate n w) k = (n.choose k : ℝ) * w ^ k := by
  induction n generalizing k with
  | zero => cases k <;> simp [coefficient]
  | succ n ih =>
    cases k with
    | zero => simp [List.replicate_succ, coefficient]
    | succ k =>
      simp only [List.replicate_succ, coefficient, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

end RiemannResearch.Analysis.WeightedFactorialTest

namespace RiemannResearch.Analysis.ActualDistinctWindowDensity
open ActualZeroOrdinate TranslatedZeroWindow WeightedFactorialTest DysonFourPoint
open RiemannResearch.Probability.OrderedPalm

/-- Finite-order Laplace error for an actual translated count and a sine count.
K may be the full occurrence set, a band of representatives, or critical labels.
The sine coefficient is explicit at every order. -/
theorem actual_window_sine_bonferroni_error
    (u : ℝ → ℝ) (T V : ℝ) (K : Finset (Copies T)) (a b : ℝ)
    (ν : ProbabilityMeasure PointSet) (hs : SineCountMoments ν) (W : Window)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    let n := fun z => (windowLabels (position u T) K a b z).card
    let c := fun k : ℕ => ((w * W.length)^k / k.factorial) * windowMean W.uniform k
    |(∫ z, (1-w)^(n z) ∂boxCenterMeasure V) -
        ∫ S, (1-w)^(particles S W) ∂(ν : Measure PointSet)| ≤
      (∑ i ∈ range (2*m+1), |(∫ z, ((n z).choose i : ℝ) * w^i ∂boxCenterMeasure V) - c i|) +
        c (2*m) := by
  let n := fun z => (windowLabels (position u T) K a b z).card
  have hactual (f : ℕ → ℝ) : Integrable (fun z => f (n z)) (boxCenterMeasure V) :=
    integrable_windowBoxFunction (m := 1) (position u T) V K (fun _ => a) (fun _ => b)
      (fun v => f (v 0))
  have hwlist (j : ℕ) (y : ℝ) (hy : y ∈ List.replicate j w) : y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [(List.mem_replicate.mp hy).2]
    exact hw
  have hv (j : ℕ) : survival (List.replicate j w) = (1-w)^j := by simp [survival]
  have hm (k : ℕ) : Integrable
      (fun S => coefficient (List.replicate (particles S W) w) k) (ν : Measure PointSet) := by
    simpa only [coefficient_constant_marks, binomialTest] using ((hs.one W k).1.mul_const (w^k))
  have hmean (k : ℕ) : (∫ S, ((particles S W).choose k : ℝ) * w^k ∂(ν : Measure PointSet)) =
      ((w * W.length)^k / k.factorial) * windowMean W.uniform k := by
    change (∫ S, binomialTest W k S * w^k ∂(ν : Measure PointSet)) = _
    rw [integral_mul_const, (hs.one W k).2, mul_pow]
    ring
  have hnat : AEMeasurable (fun S => (particles S W : ℝ)) (ν : Measure PointSet) := by
    have hmeas := (hs.one W 1).1.aestronglyMeasurable.aemeasurable
    change AEMeasurable (fun S : PointSet => (((particles S W).choose 1 : ℕ) : ℝ)) (ν : Measure PointSet) at hmeas
    simpa using hmeas
  have hn : AEMeasurable (fun S => particles S W) (ν : Measure PointSet) := by
    simpa only [Function.comp_def, Nat.floor_natCast] using
      (Nat.measurable_floor (R := ℝ)).comp_aemeasurable hnat
  have hsurv : Integrable (fun S => survival (List.replicate (particles S W) w))
      (ν : Measure PointSet) := by
    simp only [hv]
    apply (integrable_const (1 : ℝ)).mono'
      ((measurable_from_nat (f := fun j : ℕ => (1-w)^j)).comp_aemeasurable hn).aestronglyMeasurable
    apply ae_of_all
    intro S
    change ‖(1-w)^(particles S W)‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hw.2) _)]
    exact pow_le_one₀ (sub_nonneg.mpr hw.2) (sub_le_self _ hw.1)
  have he := finite_bonferroni_survival_error (boxCenterMeasure V) (fun z => List.replicate (n z) w)
    (fun z => hwlist (n z)) (fun k => hactual (fun j => coefficient (List.replicate j w) k))
    (hactual (fun j => survival (List.replicate j w)))
    (ν : Measure PointSet) (fun S => List.replicate (particles S W) w)
    (fun S => hwlist (particles S W)) hm hsurv m
  simpa only [hv, coefficient_constant_marks, hmean, n] using he

/-- info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.actual_window_sine_bonferroni_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_window_sine_bonferroni_error

end RiemannResearch.Analysis.ActualDistinctWindowDensity
