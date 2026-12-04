/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SineWindowClustering
import Mathlib.Tactic

/-!
# Weighted factorial tests for a finite point cloud

The product of the survival weights is the Laplace test when an entry is
`1 - exp (-f x)`. Fixed-order unsigned coefficients are the elementary
symmetric sums on occurrence indices. The signed truncation error is bounded
by the first omitted coefficient. This estimate persists under averaging;
no uniform estimate on the empirical infinite tail is assumed.

The stationary sine determinant and its unit Gram bound come from
`SineWindowClustering`. For a nonzero probe of integral Q, its normalized
spatial weight is a probability measure. The model coefficients are then
Q^k/k! times the sine determinant mean under k independent positions.
See Arias de Reyna and Rodgers, DOI 10.1016/j.exmath.2024.125588, for the
point process and correlation formulations.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.WeightedFactorialTest
open DysonFourPoint

/-- The sum of products over all unordered k-subsets of the list indices. -/
def coefficient : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | a :: l, k + 1 => coefficient l (k + 1) + a * coefficient l k

def survival (l : List ℝ) : ℝ := (l.map (fun a => 1-a)).prod

theorem survival_of_laplace_marks (v : List ℝ) :
    survival (v.map (fun t => 1 - Real.exp (-t))) = Real.exp (-v.sum) := by
  induction v with
  | nil => simp [survival]
  | cons a v ih =>
    change (1 - (1 - Real.exp (-a))) * survival (v.map (fun t => 1 - Real.exp (-t))) =
      Real.exp (-(a + v.sum))
    rw [ih, neg_add, Real.exp_add]
    ring

def truncation (l : List ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (-1 : ℝ)^i * coefficient l i

private theorem coefficient_zero (l : List ℝ) : coefficient l 0 = 1 := by
  cases l <;> rfl

/-- Self-label removal in the second factorial coefficient is exact.
Two different indices with the same value are still counted. -/
theorem twice_second_coefficient (l : List ℝ) :
    2 * coefficient l 2 = (coefficient l 1)^2 - (l.map (fun x => x^2)).sum := by
  induction l with
  | nil => norm_num [coefficient]
  | cons a l ih =>
    change 2 * (coefficient l 2 + a * coefficient l 1) =
      (coefficient l 1 + a * coefficient l 0)^2 - (a^2 + (l.map (fun x => x^2)).sum)
    rw [coefficient_zero]
    linarith only [ih]

private theorem truncation_cons (a : ℝ) (l : List ℝ) (k : ℕ) :
    truncation (a :: l) (k+1) = truncation l (k+1) - a * truncation l k := by
  induction k with
  | zero => simp [truncation, coefficient_zero]
  | succ k ih =>
    have hs (v : List ℝ) (n : ℕ) :
        truncation v (n+1) = truncation v n + (-1 : ℝ)^n * coefficient v n := by
      simp [truncation, Finset.sum_range_succ]
    rw [hs (a :: l) (k+1), ih, hs l (k+1), hs l k]
    simp only [coefficient, pow_succ]
    ring

private def error (l : List ℝ) (k : ℕ) :=
  (-1 : ℝ)^k * (survival l - truncation l k)

/-- Exact signed remainder recursion for one additional occurrence. -/
theorem weighted_error_cons (a : ℝ) (l : List ℝ) (k : ℕ) :
    (-1 : ℝ)^(k+1) * (survival (a::l)-truncation (a::l) (k+1)) =
      (-1 : ℝ)^(k+1) * (survival l-truncation l (k+1)) +
        a * ((-1 : ℝ)^k * (survival l-truncation l k)) := by
  rw [truncation_cons]
  simp only [survival, List.map_cons, List.prod_cons, pow_succ]
  ring

private theorem survival_bounds (l : List ℝ) (h : ∀ a ∈ l, a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ survival l ∧ survival l ≤ 1 := by
  induction l with
  | nil => simp [survival]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    change 0 ≤ (1-a)*survival l ∧ (1-a)*survival l ≤ 1
    exact ⟨mul_nonneg (sub_nonneg.mpr ha.2) hl.1,
      (mul_le_of_le_one_left hl.1 (by linarith [ha.1])).trans hl.2⟩

/-- Weighted Bonferroni, including k=0 and lists shorter than k. -/
theorem weighted_bonferroni (l : List ℝ) (h : ∀ a ∈ l, a ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ (-1 : ℝ)^k * (survival l-truncation l k) ∧
      (-1 : ℝ)^k * (survival l-truncation l k) ≤ coefficient l k := by
  change 0 ≤ error l k ∧ error l k ≤ coefficient l k
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [error, survival, truncation, coefficient]
    | succ k =>
      have ht : truncation [] (k+1) = 1 := by
        induction k with
        | zero => simp [truncation, coefficient]
        | succ k ih =>
          change (∑ i ∈ range ((k+1)+1), (-1 : ℝ)^i * coefficient [] i) = 1
          rw [sum_range_succ]
          change truncation [] (k+1) + (-1 : ℝ)^(k+1) * 0 = 1
          simp [ih]
      simp [error, survival, ht, coefficient]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, b ∈ Set.Icc (0 : ℝ) 1 := fun b hb => h b (by simp [hb])
    cases k with
    | zero => simpa [error, truncation, coefficient_zero] using survival_bounds (a::l) h
    | succ k =>
      have h₀ : 0 ≤ error l k ∧ error l k ≤ coefficient l k := by
        exact ih hl k
      have h₁ : 0 ≤ error l (k+1) ∧ error l (k+1) ≤ coefficient l (k+1) := by
        exact ih hl (k+1)
      have eqn : error (a::l) (k+1) = error l (k+1) + a*error l k := weighted_error_cons a l k
      rw [eqn]
      exact ⟨add_nonneg h₁.1 (mul_nonneg ha.1 h₀.1),
        add_le_add h₁.2 (mul_le_mul_of_nonneg_left h₀.2 ha.1)⟩

theorem weighted_truncation_error (l : List ℝ) (h : ∀ a ∈ l, a ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |survival l-truncation l k| ≤ coefficient l k := by
  have hp := weighted_bonferroni l h k
  calc
    |survival l - truncation l k| = |(-1 : ℝ)^k * (survival l - truncation l k)| := by
      simp [abs_mul, abs_pow]
    _ = (-1 : ℝ)^k * (survival l - truncation l k) := abs_of_nonneg hp.1
    _ ≤ _ := hp.2

theorem mean_weighted_truncation_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : Ω → List ℝ) (hw : ∀ s a, a ∈ w s → a ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ k, Integrable (fun s => coefficient (w s) k) μ)
    (hv : Integrable (fun s => survival (w s)) μ) (k : ℕ) :
    |(∫ s, survival (w s) ∂μ) -
        ∑ i ∈ range k, (-1 : ℝ)^i * ∫ s, coefficient (w s) i ∂μ| ≤
      ∫ s, coefficient (w s) k ∂μ := by
  have ht : Integrable (fun s => truncation (w s) k) μ :=
    integrable_finsetSum _ (fun i _ => (hc i).const_mul _)
  have hi : (∫ s, truncation (w s) k ∂μ) =
      ∑ i ∈ range k, (-1 : ℝ)^i * ∫ s, coefficient (w s) i ∂μ := by
    simp only [truncation, integral_finsetSum _ (fun i _ => (hc i).const_mul ((-1 : ℝ)^i)),
      integral_const_mul]
  rw [← hi, ← integral_sub hv ht, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hv.sub ht).norm (hc k) ?_)
  intro s
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using weighted_truncation_error (w s) (hw s) k

/-- Matching each weighted factorial coefficient to its stationary sine Gram
mean suffices for the Laplace product. The empirical measures may vary with T. -/
theorem laplace_product_tendsto_of_sine_coefficients {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) (w : ℝ → Ω → List ℝ)
    (hw : ∀ T s a, a ∈ w T s → a ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ T k, Integrable (fun s => coefficient (w T s) k) (μ T))
    (hv : ∀ T, Integrable (fun s => survival (w T s)) (μ T))
    (η : ProbabilityMeasure ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hmatch : ∀ k, Tendsto (fun T => ∫ s, coefficient (w T s) k ∂μ T) atTop
      (𝓝 (Q^k / k.factorial * windowMean η k))) :
    Tendsto (fun T => ∫ s, survival (w T s) ∂μ T) atTop (𝓝 (windowSeries η Q)) := by
  let c (k : ℕ) : ℝ := Q^k / k.factorial * windowMean η k
  have hb (k : ℕ) : ‖windowMean η k‖ ≤ 1 := by
    unfold windowMean
    simpa using (norm_integral_le_of_norm_le
      (μ := Measure.pi (fun _ : Fin k => (η : Measure ℝ))) (integrable_const (1 : ℝ))
      (ae_of_all _ fun z => norm_sineGram_det_le_one z))
  have hs : Summable c := by
    apply (Real.summable_pow_div_factorial Q).of_norm_bounded
    intro k
    dsimp [c]
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hQ _) (by positivity))]
    exact mul_le_of_le_one_right (by positivity) (by simpa only [Real.norm_eq_abs] using hb k)
  have hSigned : Summable (fun k : ℕ => (-1 : ℝ)^k * c k) := by
    apply hs.norm.of_norm_bounded
    intro k
    simp [norm_mul]
  have hmodel : (∑' k, (-1 : ℝ)^k * c k) = windowSeries η Q := by
    unfold windowSeries
    apply tsum_congr
    intro k
    change (-1 : ℝ)^k * (Q^k / k.factorial * windowMean η k) =
      (-Q)^k / k.factorial * windowMean η k
    rw [show -Q = (-1 : ℝ)*Q by ring, mul_pow]
    ring
  have hpartial := hSigned.hasSum.tendsto_sum_nat
  rw [hmodel] at hpartial
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε4 : 0 < ε/4 := by linarith
  obtain ⟨k, hclose, hsmall⟩ := ((Metric.tendsto_nhds.mp hpartial (ε/4) hε4).and
    (Metric.tendsto_nhds.mp hs.tendsto_atTop_zero (ε/4) hε4)).exists
  have hp : Tendsto (fun T => ∑ i ∈ range k, (-1 : ℝ)^i * ∫ s, coefficient (w T s) i ∂μ T)
      atTop (𝓝 (∑ i ∈ range k, (-1 : ℝ)^i * c i)) :=
    tendsto_finsetSum _ fun i _ => (hmatch i).const_mul _
  filter_upwards [Metric.tendsto_nhds.mp hp (ε/4) hε4,
    Metric.tendsto_nhds.mp (hmatch k) (ε/4) hε4] with T hP hC
  have he := mean_weighted_truncation_error (μ T) (w T) (hw T) (hc T) (hv T) k
  rw [← Real.dist_eq] at he
  let e := ∫ s, survival (w T s) ∂μ T
  let p := ∑ i ∈ range k, (-1 : ℝ)^i * ∫ s, coefficient (w T s) i ∂μ T
  let q := ∑ i ∈ range k, (-1 : ℝ)^i * c i
  have h1 := dist_triangle e p (windowSeries η Q)
  have h2 := dist_triangle p q (windowSeries η Q)
  change dist p q < ε/4 at hP
  change dist q (windowSeries η Q) < ε/4 at hclose
  change dist (∫ s, coefficient (w T s) k ∂μ T) (c k) < ε/4 at hC
  rw [Real.dist_eq] at hC hsmall
  rw [sub_zero] at hsmall
  have h₃ := (abs_lt.mp hC).2
  have h₄ := (abs_lt.mp hsmall).2
  change dist e p ≤ _ at he
  change dist e (windowSeries η Q) < ε
  linarith

/--
info: 'RiemannResearch.Analysis.WeightedFactorialTest.laplace_product_tendsto_of_sine_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms laplace_product_tendsto_of_sine_coefficients

end RiemannResearch.Analysis.WeightedFactorialTest
