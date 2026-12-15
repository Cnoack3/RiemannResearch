/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GUEGapRigidity
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.SinePalmGapResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Resolvent at the reciprocal occurrence-count scale

The chronological list includes all analytic copies. The exact decomposition
separates repetitions, distinct zeros sharing a height and the regularized
contribution of all other gaps. See GUEGapRigidity for the related
square-root scale and the spacing convention of Arias de Reyna and Rodgers
(https://arxiv.org/abs/2311.13441, Theorem 2(iv)).
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.GUEGapRigidity
open ActualZeroOrdinate ThreePrimeFirstGap AriasRodgersSpacing

/-- The scale can be chosen independently of the number of gaps. -/
def scoreAt (T : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (size T), 1 / (1 + (k : ℝ) * gap j ^ 2)

def remainderAt (T : ℝ) (k : ℕ) : ℝ := by
  classical
  exact ∑ j ∈ (Finset.range (size T)).filter (fun j => ¬ tied j),
    1 / (1 + (k : ℝ) * gap j ^ 2)

theorem scoreAt_split (T : ℝ) (k : ℕ) :
    scoreAt T k = repeats T + (distinctExcess T : ℝ) + remainderAt T k := by
  classical
  have ht : (∑ j ∈ (Finset.range (size T)).filter tied,
      1 / (1 + (k : ℝ) * gap j ^ 2)) = (zeroInteriorGapCount T : ℝ) := by
    calc
      _ = ∑ _j ∈ (Finset.range (size T)).filter tied, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [gap_eq_zero_of_tied j (Finset.mem_filter.mp hj).2]
      _ = _ := by rw [← ties_eq_cutoff]; simp [GapResolvent.ties]
  unfold scoreAt
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (size T)) tied,
      ht, tie_split, Nat.cast_add]
  rfl

theorem remainderAt_nonneg (T : ℝ) (k : ℕ) : 0 ≤ remainderAt T k := by
  unfold remainderAt
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- No spacing law or rate is assumed for this implication. -/
theorem rh_and_simple_of_scoreAt {k : ℝ → ℕ}
    (h : ∃ᶠ T : ℝ in atTop, scoreAt T (k T) < 1) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply rh_and_simple_iff_cofinal_zeroGapCount.mpr
  apply frequently_atTop.mp
  refine h.mono fun T ht => ?_
  rw [scoreAt_split, ← Nat.cast_add, ← tie_split] at ht
  have hlt : (zeroInteriorGapCount T : ℝ) < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (remainderAt_nonneg T _)) ht
  exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)

/-- At this resolution one exceptional gap has weight one, whereas the
entire Palm reference has weight at most a constant divided by N. -/
def fineScore (T : ℝ) : ℝ := scoreAt T (Ncount 0 T ^ 2)

theorem rh_and_simple_of_fineScore (h : ∃ᶠ T : ℝ in atTop, fineScore T < 1) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 :=
  rh_and_simple_of_scoreAt (k := fun T => Ncount 0 T ^ 2) h

/-- The unnormalized model prediction, expressed using the existing regularized
inverse-square moments of the first Palm gap. -/
def fineReference (P : ProbabilityMeasure (ℕ → ℝ)) (T : ℝ) : ℝ :=
  (size T : ℝ) * reference P (Ncount 0 T ^ 2) / (Ncount 0 T : ℝ)^2

variable {P : ProbabilityMeasure (ℕ → ℝ)}

theorem fineReference_integral (P : ProbabilityMeasure (ℕ → ℝ)) (T : ℝ) :
    fineReference P T = (size T : ℝ) * ∫ x : ℝ,
      1 / (1 + (Ncount 0 T : ℝ)^2 * x^2) ∂(firstPalmLaw P) := by
  by_cases hn : Ncount 0 T = 0
  · simp [fineReference, size, hn]
  have hp : (Ncount 0 T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [fineReference, mul_div_assoc, reference, GapResolvent.model, ← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [GapResolvent.kernel, Nat.cast_pow]
  field_simp

theorem fineReference_bound (h : GUESpacings P) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ fineReference P T ∧
      fineReference P T ≤ C / (Ncount 0 T : ℝ) := by
  obtain ⟨M,hM⟩ := SinePalmGapResolvent.model_bdd h
  refine ⟨max M 1, by positivity, fun T => ⟨?_,?_⟩⟩
  · rw [fineReference_integral]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  · by_cases hn : Ncount 0 T = 0
    · simp [fineReference, hn]
    have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hu : reference P (Ncount 0 T ^ 2) ≤ max M 1 :=
      le_trans (hM ⟨Ncount 0 T ^ 2, rfl⟩) (le_max_left _ _)
    have hh : (size T : ℝ) ≤ (Ncount 0 T : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    calc
      _ ≤ ((Ncount 0 T : ℝ) * max M 1) / (Ncount 0 T : ℝ)^2 :=
        div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hh (by positivity))) (by positivity)
      _ = _ := by field_simp

theorem fineReference_tendsto (h : GUESpacings P) :
    Tendsto (fineReference P) atTop (𝓝 0) := by
  obtain ⟨C,_,hh⟩ := fineReference_bound h
  have hc : Tendsto (fun T : ℝ => Ncount 0 T) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.sub_le _ _) size_tendsto
  exact squeeze_zero (fun T => (hh T).1) (fun T => (hh T).2)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hc))

/-- One-sided arithmetic comparison at a moving scale. Only the reference
requires the model law. The comparison remains a separate hypothesis. -/
theorem rh_and_simple_of_fine_comparison (h : GUESpacings P) {b : ℝ} (hb : b < 1)
    (hu : ∃ᶠ T : ℝ in atTop, fineScore T - fineReference P T ≤ b) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply rh_and_simple_of_fineScore
  refine (hu.and_eventually ((fineReference_tendsto h).eventually
    (gt_mem_nhds (sub_pos.mpr hb)))).mono ?_
  rintro T ⟨hl,hr⟩
  change fineReference P T < 1 - b at hr
  linarith

/-- info: 'RiemannResearch.Analysis.GUEGapRigidity.scoreAt_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scoreAt_split
/-- info: 'RiemannResearch.Analysis.GUEGapRigidity.rh_and_simple_of_fineScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rh_and_simple_of_fineScore
/-- info: 'RiemannResearch.Analysis.GUEGapRigidity.fineReference_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fineReference_integral
/-- info: 'RiemannResearch.Analysis.GUEGapRigidity.fineReference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fineReference_bound
/-- info: 'RiemannResearch.Analysis.GUEGapRigidity.rh_and_simple_of_fine_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rh_and_simple_of_fine_comparison

end RiemannResearch.Analysis.GUEGapRigidity
