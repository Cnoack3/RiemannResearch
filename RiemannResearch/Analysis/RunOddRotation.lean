import RiemannResearch.Analysis.RunObservationDensity
import RiemannResearch.Analysis.RunOddApprox
import RiemannResearch.Analysis.RunUniformDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Shrinking targets on the odd half-steps of a rotation

Source: user-provided argument. For the irrational case, spacing replaces
equidistribution. No rate of shrinking is required. The rational case gives
a denominator-dependent lower bound, including at all nonzero phases of
an odd resonance.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

/-- The error need only tend to zero along the observed positions. -/
def ShrinkingPhase (θ : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, P r →
    |Real.cos (((r : ℝ) + 1/2) * θ)| < ε

theorem ShrinkingPhase.irrational {θ : ℝ} {P : ℕ → Prop} (h : ShrinkingPhase θ P)
    (hx : Irrational (θ / Real.pi)) : UniformNegligible P := by
  apply uniform_of_no_fixed_gap
  intro d hd
  have hn : Real.sin (d * θ) ≠ 0 := by
    intro hs
    obtain ⟨n,he⟩ := Real.sin_eq_zero_iff.mp hs
    apply hx.ne_rational n (d : ℤ)
    push_cast
    rw [div_eq_div_iff Real.pi_ne_zero (by positivity)]
    linarith only [he]
  have hp := abs_pos.mpr hn
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h _ (half_pos hp))
  filter_upwards [eventually_ge_atTop A] with r hr
  rintro ⟨h₁,h₂⟩
  have hu := add_lt_add (hA r hr h₁) (hA (r+d) (by omega) h₂)
  rw [add_halves] at hu
  apply hu.not_ge
  let x := ((r : ℝ) + 1/2) * θ
  let y := (((r+d : ℕ) : ℝ) + 1/2) * θ
  have he : (d : ℝ) * θ = y - x := by unfold x y; push_cast; ring
  change |Real.sin (d * θ)| ≤ |Real.cos x| + |Real.cos y|
  rw [he, Real.sin_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- With reduced denominator D the orbit either hits an odd phase exactly
or its absolute cosine is at least 1/D. -/
theorem rational_phase_exact {θ : ℝ} {x : ℚ} (hx : θ / Real.pi = (x : ℝ)) (r : ℕ)
    (h : |Real.cos (((r : ℝ) + 1/2) * θ)| < 1 / (x.den : ℝ)) :
    ∃ m : ℤ, Odd m ∧ (θ / Real.pi) * (2 * (r : ℝ) + 1) = (m : ℝ) := by
  obtain ⟨m, hm, he⟩ := odd_approx_cos ((θ / Real.pi) * (2 * (r : ℝ) + 1))
  rw [show θ / Real.pi * (2 * (r : ℝ) + 1) * Real.pi / 2 =
      ((r : ℝ) + 1/2) * θ by field_simp] at he
  have hp : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  have hu := (lt_div_iff₀ hp).mp (he.trans_lt h)
  rw [hx, Rat.cast_def] at hu ⊢
  have ht : |(((x.num * (2 * (r : ℤ) + 1) - m * (x.den : ℤ)) : ℤ) : ℝ)| < 1 := by
    have eid : (x.num : ℝ) * (2 * (r : ℝ) + 1) - (m : ℝ) * x.den =
        ((x.num : ℝ) / x.den * (2 * (r : ℝ) + 1) - m) * x.den := by
      field_simp
      <;> ring
    push_cast
    rw [eid, abs_mul, abs_of_pos hp]
    exact hu
  have hi : |x.num * (2 * (r : ℤ) + 1) - m * (x.den : ℤ)| < (1 : ℤ) := by
    exact_mod_cast ht
  rw [abs_lt] at hi
  refine ⟨m,hm,?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
  exact_mod_cast (show x.num * (2 * (r : ℤ) + 1) = m * (x.den : ℤ) by omega)

def OddRatio (x : ℝ) : Prop :=
  ∃ q m : ℤ, Odd q ∧ Odd m ∧ x * q = (m : ℝ)

theorem ShrinkingPhase.rational {θ : ℝ} {x : ℚ} {P : ℕ → Prop}
    (h : ShrinkingPhase θ P) (hx : θ / Real.pi = (x : ℝ))
    (hn : ¬ OddRatio (θ / Real.pi)) : ∀ᶠ r : ℕ in atTop, ¬ P r := by
  have hp : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  filter_upwards [h (1 / x.den) (by positivity)] with r hr
  intro hP
  obtain ⟨m,hm,he⟩ := rational_phase_exact hx r (hr hP)
  exact hn ⟨2 * (r : ℤ) + 1,m,⟨(r : ℤ),rfl⟩,hm,by push_cast; exact he⟩

theorem ShrinkingPhase.oddRatio {θ : ℝ} {P : ℕ → Prop} (h : ShrinkingPhase θ P)
    (hd : ¬ UniformNegligible P) : OddRatio (θ / Real.pi) := by
  by_cases hx : Irrational (θ / Real.pi)
  · exact (hd (h.irrational hx)).elim
  have hm : θ / Real.pi ∈ Set.range (Rat.cast : ℚ → ℝ) := not_not.mp hx
  obtain ⟨x,he⟩ := hm
  by_contra hn
  apply hd
  apply uniform_of_no_fixed_gap
  intro d _
  filter_upwards [h.rational he.symm hn] with r hr
  exact fun h' => hr h'.1

#print axioms ShrinkingPhase.irrational
#print axioms rational_phase_exact
#print axioms ShrinkingPhase.rational
#print axioms ShrinkingPhase.oddRatio
end RiemannResearch.Analysis.PrimeRuns
