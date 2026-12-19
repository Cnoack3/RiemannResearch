import RiemannResearch.Analysis.CriticalLineFamilies

/-!
# From the external theorem signatures to mixed growth

See openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean.
The set of excluded integers is arbitrary. No parity case split is necessary.
-/

namespace RiemannResearch.Analysis.ArithmeticKPZ
open MeasureTheory Set IntegratedThetaHeatTrace PrimePhasePassage.SharedArray IntegratedThetaPrimePassage

theorem strip_avoids_integers {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (T : Set ℤ) :
    s ∉ (Int.cast : ℤ → ℂ) '' T := by
  rintro ⟨n, _, rfl⟩
  rw [Complex.intCast_re] at h0 h1
  have hn : (0 : ℤ) < n := by exact_mod_cast h0
  have hm : n < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- The two proof arguments match the public declarations, with ERH
specialized to universe zero as in FamilyMember. -/
theorem lines_of_external
    (T : ∀ {q : ℕ}, DirichletCharacter ℂ q → Set ℤ)
    (grh : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ s : ℂ, χ.LFunction s = 0 → s ∉ Int.cast '' T χ → s.re = 1 / 2)
    (erh : ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ),
      (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) :
    PrimitiveLines ∧ FieldLines := by
  refine ⟨?_, erh⟩
  intro q hq χ hp s h0 h1 hz
  exact grh q χ hp s hz (strip_avoids_integers h0 h1 _)

/-- A single specialization supplies both estimates for every family and mask. -/
def FamilyGrowth.{u} : Prop :=
  ∀ {ι : ℕ → Type u} (a : ∀ j, TraceRow (ι j)), (∀ j, FamilyMember (a j).Z) →
    MassBand (familyMass (fun j => (a j).profile)) 2 ∧
    ∀ (keep : ℝ → ℕ → Bool) {K : ℝ → ℝ → ℝ}, Shape K → (∀ s, Measurable (K s)) →
      let g := fun s j => if keep s j then (a j).profile else fun _ => (0 : ℝ)
      Speed (fun s => airy (familyMass (g s)) K s) 0 ∧
      Speed (fun s => kpz (familyMass (g s)) K s) 0

theorem growth_of_lines (h : PrimitiveLines ∧ FieldLines) : FamilyGrowth := by
  intro ι a hm
  exact ⟨mixed_band a h.1 h.2 hm, fun keep _ hK hk => mixed_speeds a h.1 h.2 hm keep hK hk⟩

end RiemannResearch.Analysis.ArithmeticKPZ
