import RiemannResearch.Analysis.SelectedRecovery
import RiemannResearch.Analysis.SharpStationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A common selection scale for every dyadic block

The arithmetic and signed integral estimates can have unrelated constants.
Once both estimates apply, the selected heights can depend on the arm. The
finite initial segment is handled by the uniform quadratic theorem under RH.
-/
noncomputable section
open Filter Finset Zeta23
namespace RiemannResearch.Analysis.SelectedRecovery
open TwinPowerTransfer StationaryTwinAnchors GrowingStationary SquareCubeMass

theorem SupportBounds.mono {A B : ℝ} {X : ℕ} {V W : Finset ℕ}
    (h : SupportBounds A X V W) (hab : A ≤ B) (hx : 3 ≤ X) :
    SupportBounds B X V W := by
  have hs : 0 ≤ size X := (SharpStationary.scale_pos hx).le
  exact ⟨h.card.trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _)),
    h.gap.trans (mul_le_mul_of_nonneg_right hab hs),
    h.edge.trans (mul_le_mul_of_nonneg_right hab hs)⟩

theorem IntegralBound.mono {A B U : ℝ} {X : ℕ} (h : IntegralBound A X U)
    (hab : A ≤ B) (hu : 1 ≤ U) : IntegralBound B X U := by
  intro n hn m hm hne
  have hu0 : 0 ≤ U := zero_le_one.trans hu
  have hlog := Real.log_nonneg hu
  have hp : 0 < corner n m := by
    have h₁ := mem_Ioc.mp hn
    have h₂ := mem_Ioc.mp hm
    unfold corner
    rw [sub_pos]
    exact_mod_cast (show max n m < 2 * min n m by omega)
  exact (h n hn m hm hne).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hu0) (by positivity))

/-- No equality of the two support constants and the integral constant is required. -/
theorem eventually_both_separate {A D B : ℝ}
    (hs : ∀ᶠ X : ℕ in atTop, SupportBounds A X (row X) (starts X))
    (hm : ∀ᶠ X : ℕ in atTop, SupportBounds D X (powers X) (powers X))
    (hi : ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, (size X)^2 ≤ U → IntegralBound B X U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, C * (size X)^2 ≤ U →
      (∃ t ∈ Set.Icc U (2 * U), round (measured X 0 t).re = (TwinDelta.delta X : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), round (sample X (countGate X) 0 t).re = (TwinDelta.delta X : ℤ)) := by
  let K := max (max 1 B) (max A D)
  have h₁ : max 1 B ≤ K := le_max_left _ _
  have h₂ : max A D ≤ K := le_max_right _ _
  apply eventually_both K ((le_max_left _ _).trans h₁)
  · filter_upwards [hs, hm, eventually_ge_atTop (3:ℕ)] with X hX hM hx
    exact ⟨hX.mono ((le_max_left _ _).trans h₂) hx, hM.mono ((le_max_right _ _).trans h₂) hx⟩
  · filter_upwards [hi, eventually_ge_atTop (3:ℕ)] with X hX hx
    intro U hU
    have hscale : 1 ≤ size X := SharpStationary.scale_one hx
    have hu : 1 ≤ U := (show 1 ≤ (size X)^2 by nlinarith).trans hU
    exact IntegralBound.mono (hX U hU) ((le_max_right _ _).trans h₁) hu

theorem eventually_both_of_bounds {A B : ℝ}
    (ha : ∀ᶠ X : ℕ in atTop, SupportBounds A X (row X) (starts X) ∧
      SupportBounds A X (powers X) (powers X))
    (hi : ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, (size X)^2 ≤ U → IntegralBound B X U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, C * (size X)^2 ≤ U →
      (∃ t ∈ Set.Icc U (2 * U), round (measured X 0 t).re = (TwinDelta.delta X : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), round (sample X (countGate X) 0 t).re = (TwinDelta.delta X : ℤ)) :=
  eventually_both_separate (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) hi

/-- Use the fixed quadratic theorem on every block below the eventual threshold. -/
theorem globalize_both (rh : RiemannHypothesis)
    (h : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, C * (size X)^2 ≤ U →
      (∃ t ∈ Set.Icc U (2 * U), round (measured X 0 t).re = (TwinDelta.delta X : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), round (sample X (countGate X) 0 t).re = (TwinDelta.delta X : ℤ))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 3 ≤ X → ∀ U : ℝ, C * (size X)^2 ≤ U →
      (∃ t ∈ Set.Icc U (2 * U), round (measured X 0 t).re = (TwinDelta.delta X : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), round (sample X (countGate X) 0 t).re = (TwinDelta.delta X : ℤ)) := by
  obtain ⟨C, hC, hev⟩ := h
  obtain ⟨X₀, h₀⟩ := eventually_atTop.mp hev
  obtain ⟨Q, hQ, hquad⟩ := SharpStationary.quadratic_round rh
  let K := max C (Q * (X₀ : ℝ)^2)
  have hc : C ≤ K := le_max_left _ _
  have hk : 1 ≤ K := hC.trans hc
  refine ⟨K, hk, ?_⟩
  intro X hx U hU
  rcases le_total X₀ X with hbig | hsmall
  · exact h₀ X hbig U ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans hU)
  · have hs : 1 ≤ size X := SharpStationary.scale_one hx
    have hku : K ≤ U := (le_mul_of_one_le_right (zero_le_one.trans hk)
      (show 1 ≤ (size X)^2 by nlinarith)).trans hU
    have hq : Q * (X₀ : ℝ)^2 ≤ U := (le_max_right C _).trans hku
    have hmem : U ∈ Set.Icc U (2 * U) := ⟨le_rfl, by linarith⟩
    have hc' := hquad X₀ X hx hsmall U hq
    exact ⟨⟨U, hmem, hc'.1⟩, ⟨U, hmem, hc'.2⟩⟩

theorem global_both_separate (rh : RiemannHypothesis) {A D B : ℝ}
    (hs : ∀ᶠ X : ℕ in atTop, SupportBounds A X (row X) (starts X))
    (hm : ∀ᶠ X : ℕ in atTop, SupportBounds D X (powers X) (powers X))
    (hi : ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, (size X)^2 ≤ U → IntegralBound B X U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 3 ≤ X → ∀ U : ℝ, C * (size X)^2 ≤ U →
      (∃ t ∈ Set.Icc U (2 * U), round (measured X 0 t).re = (TwinDelta.delta X : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), round (sample X (countGate X) 0 t).re = (TwinDelta.delta X : ℤ)) :=
  globalize_both rh (eventually_both_separate hs hm hi)

theorem global_both (rh : RiemannHypothesis) {A B : ℝ}
    (ha : ∀ᶠ X : ℕ in atTop, SupportBounds A X (row X) (starts X) ∧
      SupportBounds A X (powers X) (powers X))
    (hi : ∀ᶠ X : ℕ in atTop, ∀ U : ℝ, (size X)^2 ≤ U → IntegralBound B X U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 3 ≤ X → ∀ U : ℝ, C * (size X)^2 ≤ U →
      (∃ t ∈ Set.Icc U (2 * U), round (measured X 0 t).re = (TwinDelta.delta X : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), round (sample X (countGate X) 0 t).re = (TwinDelta.delta X : ℤ)) :=
  globalize_both rh (eventually_both_of_bounds ha hi)

end RiemannResearch.Analysis.SelectedRecovery
