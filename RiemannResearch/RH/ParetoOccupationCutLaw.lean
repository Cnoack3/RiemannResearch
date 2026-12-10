import RiemannResearch.Probability.BernoulliPrefixSchedule
import RiemannResearch.RH.ParetoOccupationFactorialMeasure
import RiemannResearch.RH.ParetoHarmonicLawTruncations

/-! # Full continuum correlations of finite occupation cutoffs
Every finite prefix, including the harmonic prefix, has the actual determinant
density for all ordered factorial tuples. The original schedule may have
infinite total trace.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal ComplexConjugate
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations
open RiemannResearch.Probability.FiniteSelection
open RiemannResearch.Probability.DPP
open ProbabilityTheory.ContinuousProjectionDPP

theorem truncation_eq_finite_schedule (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (N : ℕ) :
    truncation p hp N = continuum (finiteSchedule p hp N) := by
  unfold truncation continuum
  rw [finiteSchedule_modes]

/-- The measurable representative agrees pointwise with the finite physical
kernel on the entire frequency plane. -/
theorem finiteSchedule_kernel (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (N : ℕ) (t u : ℝ) :
    kernelVersion (finiteSchedule p hp N) t u = kernel (fun i : Fin N => feature p i.val) t u := by
  let b := finiteSchedule p hp N
  have htail {j : ℕ} (hj : j ∉ Finset.range N) (v : ℝ) : feature b.weight j v=0 := by
    have h0 : b.weight j=0 := if_neg (fun e => hj (Finset.mem_range.mpr e))
    simp [feature,h0]
  have hw : PointwiseSummable b.weight := fun v => summable_of_ne_finset_zero (s := Finset.range N)
    (fun j hj => by simp [htail hj v])
  change kernelVersion b t u=_
  rw [kernelVersion_eq_native b hw,← (occupationKernel_hasSum b.weight hw t u).tsum_eq]
  calc
    _ = ∑ j ∈ Finset.range N, feature b.weight j t*star (feature b.weight j u) :=
      (hasSum_sum_of_ne_finset_zero (s := Finset.range N) (fun j hj => by simp [htail hj t])).tsum_eq
    _ = ∑ j ∈ Finset.range N, feature p j t*star (feature p j u) := by
      apply Finset.sum_congr rfl
      intro j hj
      have he : b.weight j=p j := if_pos (Finset.mem_range.mp hj)
      simp only [feature,he]
    _ = _ := Finset.sum_range (n := N) (fun j => feature p j t*star (feature p j u))

/-- Original finite-rank sampling with arbitrary measurable tuple tests,
including unbounded nonnegative tests. -/
theorem truncation_factorial_tuple_integral (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1)
    (N k : ℕ) (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∑' J : Finset ℕ, ((diagonalLaw p hp).map (prefixSelection N)) {J} *
        ∫⁻ x, ∑ e : Fin k ↪ Fin J.card, f (takeLabels e x) ∂labelled J) =
      ∫⁻ x, ENNReal.ofReal ((Matrix.of fun i j => kernel (fun v : Fin N => feature p v.val) (x i) (x j)).det.re) * f x
        ∂(Measure.pi fun _ : Fin k => frequencyMeasure) := by
  have h := continuum_factorial_tuple_integral (finiteSchedule p hp N) k f hf
  simp only [finiteSchedule_modes,densityAt,finiteSchedule_kernel] at h
  exact h

end RiemannResearch.RH.Pareto.OccupationLaw
