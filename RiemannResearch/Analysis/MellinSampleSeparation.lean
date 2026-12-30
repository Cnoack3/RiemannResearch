import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separation of the lattice and ordinary reading laws

Source: *Mellin sampling at zeta ordinates*, page 8. The boundedness of the
lattice reading, the unbounded counts of the ordinary process and the
conditional product bound are hypotheses. No point process is constructed.
-/

noncomputable section
open MeasureTheory Set Filter

namespace RiemannResearch.Analysis.MellinSampleSeparation

/-- For a fixed shift, the conditional void probability is bounded using
the number of available sites. -/
theorem conditional_void_bound {D p : ℝ} {n : ℕ}
    (hn : 4 * D - 1 ≤ (n : ℝ)) (hp : p ≤ (1 / 2 : ℝ) ^ n) :
    p ≤ Real.exp (1 - 2 * D) := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2))]
  apply hp.trans
  apply (pow_le_pow_left₀ (by positivity) h n).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {ν : Measure Ω'}

def below (r : ℝ) := {y : unitInterval | (y : ℝ) < r}

theorem measurable_below (r : ℝ) : MeasurableSet (below r) :=
  measurableSet_lt measurable_subtype_coe measurable_const

/-- A bounded exponent forces the entire reading law above a fixed
strictly positive threshold. -/
theorem lattice_gap {Y : Ω → unitInterval} {H : Ω → ℝ} {K : ℝ}
    (hm : Measurable Y) (hy : ∀ᵐ x ∂μ, (Y x : ℝ) = Real.exp (-H x))
    (hk : ∀ᵐ x ∂μ, H x ≤ K) :
    (μ.map Y) (below (Real.exp (-K))) = 0 := by
  rw [Measure.map_apply hm (measurable_below _)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hy, hk] with x hx hx'
  change ¬ (Y x : ℝ) < Real.exp (-K)
  rw [hx, Real.exp_lt_exp]
  linarith

/-- The positive probability of arbitrarily large counts forces the
ordinary reading below every positive threshold with positive probability. -/
theorem ordinary_near_zero {Y : Ω → unitInterval} {H : Ω → ℝ} {count : Ω → ℕ} {c : ℝ}
    (hm : Measurable Y) (hy : ∀ᵐ x ∂μ, (Y x : ℝ) = Real.exp (-H x))
    (hc : 0 < c) (hb : ∀ᵐ x ∂μ, c * count x ≤ H x)
    (hu : ∀ n : ℕ, 0 < μ {x | n ≤ count x})
    {r : ℝ} (hr : 0 < r) :
    0 < (μ.map Y) (below r) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((-Real.log r) / c)
  rw [div_lt_iff₀ hc, mul_comm] at hn
  rw [Measure.map_apply hm (measurable_below _)]
  refine (hu n).trans_le (measure_mono_ae ?_)
  filter_upwards [hy, hb] with x hx hx'
  intro hnx
  have hnc : (n : ℝ) ≤ (count x : ℝ) := by exact_mod_cast (show n ≤ count x from hnx)
  change (Y x : ℝ) < r
  rw [hx, ← Real.exp_log hr, Real.exp_lt_exp]
  linarith [mul_le_mul_of_nonneg_left hnc hc.le]

/-- A single Borel set separates the two pushforwards on the unit interval. -/
theorem laws_ne {L : Ω → unitInterval} {Y : Ω' → unitInterval}
    {H : Ω → ℝ} {G : Ω' → ℝ} {K c : ℝ} {count : Ω' → ℕ}
    (hl : Measurable L) (he : ∀ᵐ x ∂μ, (L x : ℝ) = Real.exp (-H x))
    (hk : ∀ᵐ x ∂μ, H x ≤ K)
    (hm : Measurable Y) (hy : ∀ᵐ x ∂ν, (Y x : ℝ) = Real.exp (-G x))
    (hc : 0 < c) (hb : ∀ᵐ x ∂ν, c * count x ≤ G x)
    (hu : ∀ n : ℕ, 0 < ν {x | n ≤ count x}) :
    μ.map L ≠ ν.map Y := by
  intro heq
  have hpos := ordinary_near_zero hm hy hc hb hu (Real.exp_pos (-K))
  rw [← heq, lattice_gap hl he hk] at hpos
  exact lt_irrefl _ hpos

end RiemannResearch.Analysis.MellinSampleSeparation
