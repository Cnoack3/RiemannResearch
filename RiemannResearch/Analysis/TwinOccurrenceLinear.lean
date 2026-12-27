import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwinOccurrenceExact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Reducing the comparison to a linear zero statistic

The correction contains no quadratic zero sum or prime-pair count.
Composite Mangoldt samples (proper powers) enter the auxiliary wave.
-/
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.TwinLogFilter
open CalibratedTwins

def linearTerm (X u : ℝ) : ℝ :=
  let f := modulated (logTaper X) (X*u)
  let M := correctionWave X (X*u)
  signedWeight X u * (archTerm (autoTest f) - totalWave f * conj M -
    M * conj (totalWave f) + M * conj M).re

def linearCost (X : ℝ) := (∫ u, linearTerm X u) / (2*Real.pi)

/-- Only absolute integrability of the linear correction is needed to
separate the two integrals. -/
theorem off_add_linear (rh : RiemannHypothesis) :
    ∀ᶠ X in atTop, Integrable (linearTerm X) →
      Integrable (fun u => signedWeight X u * (offAt (modulated (logTaper X) (X*u))).re) ∧
      Qoff (logTaper X) X + linearCost X = ((hits X).card : ℝ) := by
  filter_upwards [compensated_integral rh] with X hx
  intro hl
  have he : (fun u => signedWeight X u * (offAt (modulated (logTaper X) (X*u))).re) =
      (fun u => signedWeight X u * (compensated X (X*u)).re - linearTerm X u) := by
    funext u
    simp only [compensated, linearTerm, Complex.add_re, Complex.sub_re]
    ring
  refine ⟨by rw [he]; exact hx.1.sub hl, ?_⟩
  rw [Qoff, he, integral_sub hx.1 hl, linearCost, ← hx.2, compensatedOff]
  ring

/-- A bound on a linear zero statistic, with no twin counts in its definition. -/
def LinearEstimate : Prop :=
  ∀ᶠ X in atTop, Integrable (linearTerm X) ∧
    |Real.log X ^ 2 / X * linearCost X - background (Real.log X) (degree X)| ≤
      1/(48*Real.log X)

theorem comparison_of_linear (rh : RiemannHypothesis) (h : LinearEstimate) :
    Comparison logTaper := by
  filter_upwards [logTaper_admissible, off_add_linear rh, h] with X ha he hl
  rw [← Qoff_eq_weil rh ha.1 ha.2.1 ha.2.2, normCount, ← (he hl.1).2,
    show Real.log X ^ 2 / X * Qoff (logTaper X) X -
        Real.log X ^ 2 / X * (Qoff (logTaper X) X + linearCost X) +
          background (Real.log X) (degree X) =
        -(Real.log X ^ 2 / X * linearCost X - background (Real.log X) (degree X)) by ring,
    abs_neg]
  exact hl.2

theorem off_strict_iff_order (rh : RiemannHypothesis) (h : LinearEstimate) :
    ((-c₀ : ℝ) : EReal) < upper (normOff logTaper) ↔ PositiveOrder :=
  taper_strict_iff rh (comparison_of_linear rh h)

theorem off_strict_twins (rh : RiemannHypothesis) (h : LinearEstimate)
    (hs : ((-c₀ : ℝ) : EReal) < upper (normOff logTaper)) : Twins :=
  twins_of_order ((off_strict_iff_order rh h).mp hs)

end RiemannResearch.Analysis.TwinLogFilter

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinLogFilter.auto_regular,
      ``RiemannResearch.Analysis.TwinLogFilter.reflect_transform,
      ``RiemannResearch.Analysis.TwinLogFilter.auto_transform,
      ``RiemannResearch.Analysis.TwinLogFilter.auto_vanish,
      ``RiemannResearch.Analysis.TwinLogFilter.auto_no_primes,
      ``RiemannResearch.Analysis.TwinLogFilter.actual_gamma,
      ``RiemannResearch.Analysis.TwinLogFilter.total_actual,
      ``RiemannResearch.Analysis.TwinLogFilter.diagonal_actual,
      ``RiemannResearch.Analysis.TwinLogFilter.off_actual,
      ``RiemannResearch.Analysis.TwinLogFilter.modulated_value,
      ``RiemannResearch.Analysis.TwinLogFilter.modulated_regular,
      ``RiemannResearch.Analysis.TwinLogFilter.Qoff_eq_weil,
      ``RiemannResearch.Analysis.TwinLogFilter.diagonalMoment_bounds,
      ``RiemannResearch.Analysis.TwinLogFilter.diagonalMoment_limit,
      ``RiemannResearch.Analysis.TwinLogFilter.background_bounds,
      ``RiemannResearch.Analysis.TwinLogFilter.degree_ge_log,
      ``RiemannResearch.Analysis.TwinLogFilter.off_sandwich,
      ``RiemannResearch.Analysis.TwinLogFilter.pointwise_strict,
      ``RiemannResearch.Analysis.TwinLogFilter.off_floor,
      ``RiemannResearch.Analysis.TwinLogFilter.strict_iff_order,
      ``RiemannResearch.Analysis.TwinLogFilter.twins_of_order,
      ``RiemannResearch.Analysis.TwinLogFilter.twins_of_strict,
      ``RiemannResearch.Analysis.TwinLogFilter.boundary_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.movingOrder_eq,
      ``RiemannResearch.Analysis.TwinLogFilter.order_iff_moving,
      ``RiemannResearch.Analysis.TwinLogFilter.strict_iff_moving,
      ``RiemannResearch.Analysis.TwinLogFilter.rigid_of_strict,
      ``RiemannResearch.Analysis.TwinLogFilter.taper_range,
      ``RiemannResearch.Analysis.TwinLogFilter.taper_one,
      ``RiemannResearch.Analysis.TwinLogFilter.taper_support,
      ``RiemannResearch.Analysis.TwinLogFilter.taper_integer,
      ``RiemannResearch.Analysis.TwinLogFilter.logTaper_support,
      ``RiemannResearch.Analysis.TwinLogFilter.logTaper_diff,
      ``RiemannResearch.Analysis.TwinLogFilter.logTaper_admissible,
      ``RiemannResearch.Analysis.TwinLogFilter.prime_polynomial,
      ``RiemannResearch.Analysis.TwinLogFilter.taper_strict_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.taper_twins,
      ``RiemannResearch.Analysis.TwinLogFilter.prime_split,
      ``RiemannResearch.Analysis.TwinLogFilter.power_complex,
      ``RiemannResearch.Analysis.TwinLogFilter.compensated_eq,
      ``RiemannResearch.Analysis.TwinLogFilter.compensated_integral,
      ``RiemannResearch.Analysis.TwinLogFilter.compensated_iff,
      ``RiemannResearch.Analysis.TwinLogFilter.off_add_linear,
      ``RiemannResearch.Analysis.TwinLogFilter.comparison_of_linear,
      ``RiemannResearch.Analysis.TwinLogFilter.off_strict_iff_order,
      ``RiemannResearch.Analysis.TwinLogFilter.off_strict_twins] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected axiom for {decl}: {ax}"
