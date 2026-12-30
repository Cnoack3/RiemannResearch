import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TiltedConverse
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.Analysis.CriticalLineFamilies
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Tactic.NormNum

/-!
# Joint criteria for zeros and fixed prime patterns

The silent specialization of the twin test recovers the RH input to the
converse. A separate cyclotomic line condition supplies Dirichlet GRH.
The offset convention is that of TiltedPrimeOrdinate. The pattern is
fixed before the scale tends to infinity. Neither input is discharged here.
-/

namespace RiemannResearch.Analysis.TiltedPrimeOrdinate
open UnifiedPrimeOrdinate ArithmeticKPZ AllConductorPrimorial
open RiemannResearch.NumberTheory.GRHProgressions

/-- No background RH assumption is needed in the twin equivalence. -/
theorem twin_bound_iff_with_rh :
    Bound twin ↔ RiemannHypothesis ∧ Silent.SimpleZeros ∧ GUE ∧ HardyLittlewood twin := by
  constructor
  · intro h
    obtain ⟨X, ht⟩ := (h silent (4 / Silent.S) (div_pos (by norm_num) Silent.S_pos)).exists
    have rh := (Silent.critical_simple (X := X) ht.frequently).1
    exact ⟨rh, (twin_bound_iff rh).mp h⟩
  · rintro ⟨rh, rest⟩
    exact (twin_bound_iff rh).mpr rest

/-- All anchored positive patterns, without a uniformity assertion in D. -/
theorem pattern_bounds_iff :
    (∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Bound D) ↔
      RiemannHypothesis ∧ Silent.SimpleZeros ∧ GUE ∧
        ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → HardyLittlewood D := by
  constructor
  · intro h
    obtain ⟨rh, hs, hg, _⟩ := twin_bound_iff_with_rh.mp
      (h twin (by simp [twin]) (by simp [twin]))
    exact ⟨rh, hs, hg, fun D h₁ h₀ => hl_of_bound (h D h₁ h₀)⟩
  · rintro ⟨rh, hs, hg, hl⟩ D h₁ h₀
    exact bound_of_conclusions rh hs hg (hl D h₁ h₀)

/-- The conductor condition is explicit. No zero-line assertion about
Dirichlet characters is inferred from the tilted zeta test alone. -/
theorem five_goals_iff :
    ((∀ (q : ℕ) [NeZero q] (Z : ℂ → ℂ),
        ContinuedZeta (CyclotomicField q ℚ) Z → StripLine Z) ∧
      (∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Bound D)) ↔
    Goldbach.GRH ∧ RiemannHypothesis ∧ Silent.SimpleZeros ∧ GUE ∧
      ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → HardyLittlewood D :=
  and_congr grh_iff_cyclotomic_lines.symm pattern_bounds_iff

#print axioms twin_bound_iff_with_rh
#print axioms pattern_bounds_iff
#print axioms five_goals_iff

end RiemannResearch.Analysis.TiltedPrimeOrdinate
