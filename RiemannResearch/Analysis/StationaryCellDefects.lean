import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Real

/-!
# A zero-density defect under exact stationarity of its cell means

Let the defect in each integer cell be integrable and lie in the unit interval
almost surely. If the means are exactly equal and the nonnegative-cell Cesàro
averages tend to zero almost surely, every cell's defect is zero on a common
full-measure event. Strict stationarity implies the equal-means premise.
A stationary limit of a family of translated configurations supplies only a
statement about the law of that limit.

Source: user-provided stationarity question. The argument uses dominated
convergence and the characterization of nonnegative integrable functions
with zero integral.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.StationaryCellDefects

/-- Equal means already give the stationarity implication for bounded cell defects. -/
theorem ae_all_eq_zero_of_equal_means_and_cesaro_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℤ → Ω → ℝ) (hf : ∀ j, Integrable (f j) μ)
    (hbounds : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ f j ω ∧ f j ω ≤ 1)
    (hmean : ∀ j, (∫ ω, f j ω ∂μ) = ∫ ω, f 0 ω ∂μ)
    (hzero : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => (∑ j ∈ Finset.range n, f (j : ℤ) ω) / (n : ℝ))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ j : ℤ, f j ω = 0 := by
  let A (n : ℕ) (ω : Ω) : ℝ := (∑ j ∈ Finset.range n, f (j : ℤ) ω) / (n : ℝ)
  have hint (n : ℕ) : Integrable (A n) μ := by
    have hs := integrable_finsetSum (Finset.range n) (fun j _ => hf (j : ℤ))
    simpa only [A, div_eq_mul_inv, Pi.mul_apply] using hs.mul_const (n : ℝ)⁻¹
  have hb : ∀ᵐ ω ∂μ, ∀ j : ℤ, 0 ≤ f j ω ∧ f j ω ≤ 1 := ae_all_iff.mpr hbounds
  have hdom (n : ℕ) : ∀ᵐ ω ∂μ, ‖A n ω‖ ≤ (1 : ℝ) := by
    filter_upwards [hb] with ω hω
    change ‖(∑ j ∈ Finset.range n, f (j : ℤ) ω) / (n : ℝ)‖ ≤ 1
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, f (j : ℤ) ω :=
      Finset.sum_nonneg fun j _ => (hω (j : ℤ)).1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hsum (Nat.cast_nonneg n))]
    by_cases h : n = 0
    · simp [h]
    · have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      apply (div_le_iff₀ hpos).2
      calc
        (∑ j ∈ Finset.range n, f (j : ℤ) ω) ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => (hω (j : ℤ)).2
        _ = _ := by simp
  have hlim : Tendsto (fun n => ∫ ω, A n ω ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := μ)
        (F := A) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
        (fun n => (hint n).aestronglyMeasurable) (integrable_const 1) hdom hzero)
  have hes : ∀ᶠ n : ℕ in atTop, (∫ ω, A n ω ∂μ) = ∫ ω, f 0 ω ∂μ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show A n = (fun ω => (∑ j ∈ Finset.range n, f (j : ℤ) ω) / (n : ℝ)) from rfl,
      integral_div, integral_finsetSum (Finset.range n) (fun j _ => hf (j : ℤ))]
    simp_rw [hmean]
    simp [hn', Finset.sum_const, nsmul_eq_mul]
  have hlimMean : Tendsto (fun _ : ℕ => ∫ ω, f 0 ω ∂μ) atTop (𝓝 (0 : ℝ)) :=
    hlim.congr' hes
  have hm : (∫ ω, f 0 ω ∂μ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlimMean
  apply ae_all_iff.mpr
  intro j
  have hj : 0 ≤ᵐ[μ] f j := (hbounds j).mono fun _ h => h.1
  exact (integral_eq_zero_iff_of_nonneg_ae hj (hf j)).mp ((hmean j).trans hm)

end RiemannResearch.Analysis.StationaryCellDefects
