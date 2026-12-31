/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RootedPalmLaplace
import RiemannResearch.Analysis.TiltedJointCriteria
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import Lean.Util.CollectAxioms

/-!
# The reduced Palm consequence in the tilted energy criteria

Source: *Tilted Energy and the Five Goals*, §§1.1 and 4.1. Both criteria
keep the full rooted GUE assertion and now include the reduced Laplace law.
The unresolved hypotheses are the respective tilted bounds.
-/

namespace RiemannResearch.Analysis.RootedPalm
open UnifiedPrimeOrdinate
open TiltedPrimeOrdinate

/-- The four-goal criterion for all fixed patterns, now including (4.1).
The bounds on the left remain open. The reverse direction projects away
the Palm consequence and retains the full rooted correlation law. -/
theorem pattern_bounds_iff_with_palm :
    (∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → Bound D) ↔
      RiemannHypothesis ∧ Silent.SimpleZeros ∧ GUE ∧
        (∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → HardyLittlewood D) ∧ PalmLimit := by
  rw [pattern_bounds_iff]
  exact ⟨fun ⟨rh, hs, hg, hl⟩ => ⟨rh, hs, hg, hl, palmLimit_of_gue hg⟩,
    fun ⟨rh, hs, hg, hl, _⟩ => ⟨rh, hs, hg, hl⟩⟩

/-- The gap-two specialization needs only the corresponding tilted test. -/
theorem twin_bound_iff_with_palm :
    Bound twin ↔ RiemannHypothesis ∧ Silent.SimpleZeros ∧ GUE ∧
      HardyLittlewood twin ∧ PalmLimit := by
  rw [twin_bound_iff_with_rh]
  exact ⟨fun ⟨rh, hs, hg, hl⟩ => ⟨rh, hs, hg, hl, palmLimit_of_gue hg⟩,
    fun ⟨rh, hs, hg, hl, _⟩ => ⟨rh, hs, hg, hl⟩⟩

#print axioms pattern_bounds_iff_with_palm
#print axioms twin_bound_iff_with_palm

end RiemannResearch.Analysis.RootedPalm
