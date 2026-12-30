import RiemannResearch.Analysis.UnitProbeDeficit
import RiemannResearch.Analysis.UnitPoissonReadings
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating the majorant for repeated cells

The first coordinate either pays the full profile or lies within a
quarter unit of a remaining coordinate. Integrating in that coordinate
therefore costs the profile mass plus one half per remaining coordinate.

Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.UnitProbe.VoidAverage

def bump (x y : ℝ) : ℝ :=
  (Icc (y-1/4) (y+1/4)).indicator (fun _ => (1 : ℝ)) x

theorem bump_nonneg (x y : ℝ) : 0 ≤ bump x y := by
  unfold bump
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem bump_mass (y : ℝ) : (∫ x, bump x y) = 1/2 := by
  unfold bump
  rw [integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith : y-1/4 ≤ y+1/4), smul_eq_mul]
  ring

theorem bump_integrable (y : ℝ) : Integrable (fun x => bump x y) := by
  by_contra h
  have he := (bump_mass y).symm.trans (integral_undef h)
  linarith

private theorem bump_measurable {k : ℕ} (j : Fin k) :
    Measurable (fun p : ℝ × (Fin k → ℝ) => bump p.1 (p.2 j)) := by
  let U : Set (ℝ × (Fin k → ℝ)) := {p | p.2 j - 1/4 ≤ p.1 ∧ p.1 ≤ p.2 j + 1/4}
  have hj : Measurable (fun p : ℝ × (Fin k → ℝ) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hu : MeasurableSet U :=
    (measurableSet_le (hj.sub measurable_const) measurable_fst).inter
      (measurableSet_le measurable_fst (hj.add measurable_const))
  have he : (fun p : ℝ × (Fin k → ℝ) => bump p.1 (p.2 j)) =
      U.indicator (fun _ => (1 : ℝ)) := by
    funext p
    simp only [bump, Set.indicator, mem_Icc, U, mem_ofPred_eq]
  rw [he]
  exact measurable_const.indicator hu

def guardRow (s : Finset Center) : (k : ℕ) → (Fin k → ℝ) → ℝ
  | 0, _ => 1
  | k+1, z => guardRow s k (fun j : Fin k => z j.succ) *
      (profile s (z 0) + ∑ j : Fin k, bump (z 0) (z j.succ))

theorem guardRow_nonneg (s : Finset Center) (k : ℕ) (z : Fin k → ℝ) :
    0 ≤ guardRow s k z := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    rw [guardRow]
    exact mul_nonneg (ih _) (add_nonneg (profile_bounds s _).1
      (Finset.sum_nonneg fun _ _ => bump_nonneg _ _))

private def guardStep (s : Finset Center) (k : ℕ) (p : ℝ × (Fin k → ℝ)) : ℝ :=
  guardRow s k p.2 * (profile s p.1 + ∑ j, bump p.1 (p.2 j))

private theorem guardStep_slice (s : Finset Center) (k : ℕ) (z : Fin k → ℝ) :
    (∫ x, guardStep s k (x,z)) = guardRow s k z * ((s.card : ℝ) + (k : ℝ)/2) := by
  have h (j : Fin k) (_ : j ∈ Finset.univ) := bump_integrable (z j)
  simp only [guardStep]
  rw [integral_const_mul, integral_add (profile_int s) (integrable_finsetSum _ h),
    profile_mass, integral_finsetSum _ h]
  simp only [bump_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem guardStep_integrable (s : Finset Center) (k : ℕ)
    (ih : Integrable (guardRow s k)) :
    Integrable (guardStep s k) (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × (Fin k → ℝ) =>
      profile s p.1 + ∑ j, bump p.1 (p.2 j)) :=
    ((profile_cont s).measurable.comp measurable_fst).add
      (Finset.measurable_sum _ fun j _ => bump_measurable j)
  have ha : AEStronglyMeasurable (guardStep s k) (volume.prod volume) :=
    ih.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable
  rw [integrable_prod_iff' ha]
  constructor
  · refine ae_of_all _ fun z => ?_
    exact ((profile_int s).add (integrable_finsetSum Finset.univ
      (fun j _ => bump_integrable (z j)))).const_mul (guardRow s k z)
  · refine (ih.mul_const ((s.card : ℝ) + (k : ℝ)/2)).congr (ae_of_all _ fun z => ?_)
    have hn (x : ℝ) : 0 ≤ guardStep s k (x,z) :=
      mul_nonneg (guardRow_nonneg s k z) (add_nonneg (profile_bounds s x).1
        (Finset.sum_nonneg fun _ _ => bump_nonneg _ _))
    simp_rw [fun x => Real.norm_of_nonneg (hn x)]
    exact (guardStep_slice s k z).symm

private theorem guardRow_split (s : Finset Center) (k : ℕ) :
    guardRow s (k+1) =
      guardStep s k ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0 := by
  funext z
  exact rfl

private theorem empty_product_probability :
    IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
  ⟨Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))⟩

theorem guardRow_integrable (s : Finset Center) (k : ℕ) :
    Integrable (guardRow s k) := by
  induction k with
  | zero =>
    have := empty_product_probability
    change Integrable (fun _ : Fin 0 → ℝ => (1 : ℝ))
    exact integrable_const (1 : ℝ)
  | succ k ih =>
    rw [guardRow_split]
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    exact he.integrable_comp_of_integrable (guardStep_integrable s k ih)

theorem guardRow_mass_zero (s : Finset Center) :
    (∫ z, guardRow s 0 z) = 1 := by
  have := empty_product_probability
  simp [guardRow]

theorem guardRow_mass (s : Finset Center) (k : ℕ) :
    (∫ z, guardRow s (k+1) z) = (∫ z, guardRow s k z) *
      ((s.card : ℝ) + (k : ℝ)/2) := by
  rw [guardRow_split]
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  refine (he.integral_comp' (guardStep s k)).trans ?_
  change (∫ p, guardStep s k p ∂volume.prod volume) = _
  rw [integral_prod_symm _ (guardStep_integrable s k (guardRow_integrable s k))]
  simp_rw [guardStep_slice]
  exact integral_mul_const _ _

end RiemannResearch.Analysis.UnitProbe.VoidAverage

end
