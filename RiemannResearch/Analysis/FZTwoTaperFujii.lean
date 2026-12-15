import RiemannResearch.Analysis.FZTaperPowers
import Mathlib.Tactic

/-!
# Two fixed taper exponents suffice at every nonzero real scale

Explicit specialization of the estimate compared with Fujii's bound
in Ford–Soundararajan–Zaharescu, p. 3 (https://arxiv.org/abs/0805.2745).
The two scalar analytic inputs are exposed as hypotheses. See
RH/FZVerticalAssembly.md for the use of Li–Radziwiłł and Remez.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


def stripHeight (a : ℝ) := 24 + 1 / a

theorem verticalMoment_two_tapers {α : ℝ} (ha : 0 < α)
    (hx : PeriodInputs α (stripHeight α + 1 / α) (taperPower (1 / 3)))
    (hy : PeriodInputs α (stripHeight α + 1 / α) (taperPower (2 / 5))) :
    VerticalMoment α (stripHeight α) 8 (stripHeight α) := by
  have hk : 24 < stripHeight α := lt_add_of_pos_right _ (by positivity)
  have hk0 : 0 < stripHeight α := by linarith
  exact verticalMoment_of_periods (p := 1 / 3) (q := 2 / 5) ha (by linarith)
    ((div_lt_iff₀ hk0).mpr (by linarith))
    (by norm_num) (by norm_num) hx hy

theorem fujii_two_tapers {α : ℝ} (ha : α ≠ 0)
    (hx : PeriodInputs |α| (stripHeight |α| + 1 / |α|) (taperPower (1 / 3)))
    (hy : PeriodInputs |α| (stripHeight |α| + 1 / |α|) (taperPower (2 / 5))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |sharp α T x y| ≤ B ∧ T / (Ncount 0 T : ℝ) * |sharp α T x y| ≤ B / Real.log T := by
  have hp := abs_pos.mpr ha
  have hk : 24 < stripHeight |α| := lt_add_of_pos_right _ (by positivity)
  have hk0 : 0 < stripHeight |α| := by linarith
  refine fujii_improvement_of_moment ha (by linarith) ?_ (by norm_num) (by linarith) ?_
    (verticalMoment_two_tapers hp hx hy)
  · unfold stripHeight
    field_simp
    <;> linarith
  rw [show 2 * (1 / stripHeight |α|) * stripHeight |α| ^ 2 = 2 * stripHeight |α| by field_simp]
  linarith

end RiemannResearch.Analysis.FZInterval
