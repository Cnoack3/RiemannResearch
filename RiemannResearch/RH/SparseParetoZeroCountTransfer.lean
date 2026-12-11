import RiemannResearch.RH.SparseParetoZeroSelection
import RiemannResearch.RH.SparseParetoGlobalCount

/-!
# Actual occurrence quadrature and the global sparse count

The unmarked determinant sampled at every actual occurrence has the
count generating function of the global sparse law as its limit after
shifting the parameter by one. The randomized L-ensemble on occurrence
labels instead has the ratio of two explicitly identified expectations.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature

open OccupationLaw
open RiemannResearch.Analysis.ActualZeroOrdinate (Copies)

variable {L : Measure (Measure ℝ)} (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L)

include hL

private theorem unitWindow_moment (w : ℂ) :
    (∫ c, (1 + w) ^ count (Ioc (0 : ℝ) 1) c ∂L) = localFredholm (Ioc 0 1) w := by
  rw [hL.sparse_count_pgf unitWindow_subset_box measurableSet_Ioc,
    show 1 + w - 1 = w by ring]

/-- No joint rate condition on the rank and the height is required. -/
theorem occurrenceDet_tendsto_global_count {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop)
    (z : ℂ) :
    Tendsto (fun T => occurrenceDet (rank T) T (z - 1) 1) atTop
      (𝓝 (∫ c, z ^ count (Ioc (0 : ℝ) 1) c ∂L)) := by
  rw [hL.sparse_count_pgf unitWindow_subset_box measurableSet_Ioc]
  exact occurrenceDet_tendsto_fredholm hr _

omit hL in
private theorem zero_count_integral (B : Set ℝ) (hB : MeasurableSet B) :
    (∫ c, (0 : ℂ) ^ count B c ∂L) = (L.real {c | count B c = 0} : ℂ) := by
  let A := {c : Measure ℝ | count B c = 0}
  have hA : MeasurableSet A := (measurable_count hB) (measurableSet_singleton 0)
  have h : (fun c : Measure ℝ => (0 : ℂ) ^ count B c) = A.indicator (fun _ => (1 : ℂ)) := by
    funext c
    by_cases hc : count B c = 0 <;> simp [A, hc, zero_pow]
  rw [h, integral_indicator_const _ hA]
  simp [A, Complex.real_smul]

/-- The signed determinant at −1 tends to the actual hole probability of
the global sparse process on the macroscopic unit window. -/
theorem occurrenceDet_tendsto_global_hole {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) :
    Tendsto (fun T => occurrenceDet (rank T) T (-1) 1) atTop
      (𝓝 (L.real {c | count (Ioc (0 : ℝ) 1) c = 0} : ℂ)) := by
  simpa only [zero_sub, zero_count_integral (L := L) _ measurableSet_Ioc] using
    occurrenceDet_tendsto_global_count hL hr (0 : ℂ)

/-- The determinant at −2 recovers the global expected signed parity. -/
theorem occurrenceDet_tendsto_global_parity {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) :
    Tendsto (fun T => occurrenceDet (rank T) T (-2) 1) atTop
      (𝓝 (∫ c, (-1 : ℂ) ^ count (Ioc (0 : ℝ) 1) c ∂L)) := by
  convert occurrenceDet_tendsto_global_count hL hr (-1 : ℂ) using 1
  norm_num

/-- The numerator at z is the global expectation of (1+z)^count and the
denominator is the exponential moment at two. -/
theorem subsetCountPGF_tendsto_global_ratio {rank : ℝ → ℕ}
    (hr : Tendsto rank atTop atTop) (z : ℂ) :
    Tendsto (fun T => subsetCountPGF (rank T) T z) atTop
      (𝓝 ((∫ c, (1 + z) ^ count (Ioc (0 : ℝ) 1) c ∂L) /
        ∫ c, (2 : ℂ) ^ count (Ioc (0 : ℝ) 1) c ∂L)) := by
  have hd := unitWindow_moment hL (1 : ℂ)
  norm_num only [one_add_one_eq_two] at hd
  rw [unitWindow_moment hL z, hd]
  exact subsetCountPGF_tendsto hr z

theorem emptySelection_tendsto_global_ratio {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) :
    Tendsto (fun T => ((occurrenceSubsetLaw (rank T) T ∅).toReal : ℂ)) atTop
      (𝓝 (∫ c, (2 : ℂ) ^ count (Ioc (0 : ℝ) 1) c ∂L)⁻¹) := by
  have hd := unitWindow_moment hL (1 : ℂ)
  norm_num only [one_add_one_eq_two] at hd
  rw [hd]
  exact emptySelection_tendsto hr

theorem signedParity_tendsto_global_hole_ratio {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) :
    Tendsto (fun T => ∑ s : Finset (Copies T),
      (-1 : ℂ) ^ s.card * (((occurrenceSubsetLaw (rank T) T s).toReal : ℝ) : ℂ)) atTop
      (𝓝 ((L.real {c | count (Ioc (0 : ℝ) 1) c = 0} : ℂ) /
        ∫ c, (2 : ℂ) ^ count (Ioc (0 : ℝ) 1) c ∂L)) := by
  have hn := unitWindow_moment hL (-1 : ℂ)
  rw [add_neg_cancel, zero_count_integral (L := L) _ measurableSet_Ioc] at hn
  have hd := unitWindow_moment hL (1 : ℂ)
  norm_num only [one_add_one_eq_two] at hd
  rw [hn, hd]
  exact signedParity_tendsto hr

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
