import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Moving-wheel character coefficient budget
Source: user research program PO-05, paper-261. Finite orthogonality gives
a signed complement formula and an explicit coefficient norm budget.
The general statement takes orthogonality and the equal cardinality of
the finite group and its character set as hypotheses. This does not
prove a prime-character sum estimate or higher-pattern cancellation.
-/

open scoped BigOperators
namespace RiemannResearch.Analysis.MovingWheelCharacterBudget

/-- The nonprincipal good-set numerator is the negative of the
excluded-set numerator, with no estimate or sign discarded. -/
theorem complement_numerator {G : Type*} [DecidableEq G]
    (s E : Finset G) (z : G → ℂ) (hE : E ⊆ s)
    (hz : (∑ x ∈ s, z x) = 0) :
    (∑ x ∈ s \ E, z x) = -(∑ x ∈ E, z x) := by
  have hs := Finset.sum_sdiff hE (f := z)
  rw [hz] at hs
  calc
    _ = ((∑ x ∈ s \ E, z x) + ∑ x ∈ E, z x) - ∑ x ∈ E, z x := by ring
    _ = _ := by rw [hs]; ring

/-- Exact finite upper budget before the normalization by the number
of units. Principal and nonprincipal numerators are treated separately. -/
theorem numerator_budget {G C : Type*} [DecidableEq G] [DecidableEq C]
    (s E : Finset G) (t : Finset C) (c₀ : C) (z : C → G → ℂ)
    (hE : E ⊆ s) (hc₀ : c₀ ∈ t)
    (hunit : ∀ c ∈ t, ∀ x ∈ s, ‖z c x‖ ≤ 1)
    (horth : ∀ c ∈ t, c ≠ c₀ → (∑ x ∈ s, z c x) = 0) :
    (∑ c ∈ t, ‖∑ x ∈ s \ E, z c x‖) ≤
      ((s \ E).card : ℝ) + ((t.erase c₀).card : ℝ) * (E.card : ℝ) := by
  have hb (c : C) (hc : c ∈ t) (u : Finset G) (hu : u ⊆ s) :
      ‖∑ x ∈ u, z c x‖ ≤ (u.card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ u, ‖z c x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ u, (1 : ℝ) :=
        Finset.sum_le_sum (fun x hx => hunit c hc x (hu hx))
      _ = _ := by simp
  have h₀ := hb c₀ hc₀ (s \ E) Finset.sdiff_subset
  have hn : ∀ c ∈ t.erase c₀, ‖∑ x ∈ s \ E, z c x‖ ≤ (E.card : ℝ) := by
    intro c hc
    obtain ⟨hne, hct⟩ := Finset.mem_erase.mp hc
    rw [complement_numerator s E (z c) hE (horth c hct hne), norm_neg]
    exact hb c hct E hE
  have hsplit := Finset.sum_erase_add t (fun c => ‖∑ x ∈ s \ E, z c x‖) hc₀
  rw [← hsplit]
  calc
    _ ≤ (∑ _c ∈ t.erase c₀, (E.card : ℝ)) + ((s \ E).card : ℝ) :=
      add_le_add (Finset.sum_le_sum hn) h₀
    _ = _ := by simp [add_comm]

/-- Normalized finite character budget: when the character set has
the same cardinality as the unit group, the bound is one plus the
number of excluded units. -/
theorem normalized_budget {G C : Type*} [DecidableEq G]
    (s E : Finset G) (t : Finset C) (c₀ : C) (z : C → G → ℂ)
    (hE : E ⊆ s) (hc₀ : c₀ ∈ t) (hcard : t.card = s.card)
    (hunit : ∀ c ∈ t, ∀ x ∈ s, ‖z c x‖ ≤ 1)
    (horth : ∀ c ∈ t, c ≠ c₀ → (∑ x ∈ s, z c x) = 0) :
    (∑ c ∈ t, ‖(∑ x ∈ s \ E, z c x) / (s.card : ℂ)‖) ≤
      1 + (E.card : ℝ) := by
  classical
  have hs : 0 < s.card := by
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨c₀, hc₀⟩
  have hsR : (0 : ℝ) < s.card := by exact_mod_cast hs
  have hnorm (c : C) :
      ‖(∑ x ∈ s \ E, z c x) / (s.card : ℂ)‖ =
        ‖∑ x ∈ s \ E, z c x‖ * (s.card : ℝ)⁻¹ := by
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
  simp_rw [hnorm]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  apply (div_le_iff₀ hsR).2
  have h1 : ((s \ E).card : ℝ) ≤ (s.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : s \ E ⊆ s)
  have h2 : ((t.erase c₀).card : ℝ) ≤ (s.card : ℝ) := by
    rw [← hcard]
    exact_mod_cast Finset.card_le_card (Finset.erase_subset c₀ t)
  calc
    _ ≤ ((s \ E).card : ℝ) + ((t.erase c₀).card : ℝ) * (E.card : ℝ) :=
      numerator_budget s E t c₀ z hE hc₀ hunit horth
    _ ≤ (s.card : ℝ) + (s.card : ℝ) * (E.card : ℝ) :=
      add_le_add h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
    _ = _ := by ring

/--
info: 'RiemannResearch.Analysis.MovingWheelCharacterBudget.complement_numerator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complement_numerator

/--
info: 'RiemannResearch.Analysis.MovingWheelCharacterBudget.numerator_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms numerator_budget

/--
info: 'RiemannResearch.Analysis.MovingWheelCharacterBudget.normalized_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalized_budget

end RiemannResearch.Analysis.MovingWheelCharacterBudget
