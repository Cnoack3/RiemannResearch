/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeParetoArea
import RiemannResearch.Analysis.PrimeParetoInversion
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.DyadicVoidStopLoss
import RiemannResearch.Analysis.SignedCoveragePalmLaw
import RiemannResearch.Analysis.SinePalmDilationModel
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.UniformLabelLimits
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The missing comparison for all Pareto widths

Use every pair of labels strictly inside the block, plus the last
start's global successor. The limiting pair sum is an explicit input.
See PRIME_PARETO_PACKING.md for the application of Montgomery (1973),
Theorem (2) and Fourier identity (3), to the half-bandwidth majorant.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePareto.Interior
open DyadicVoid DyadicFirstGapContour SinePalmGapBlockSieve

def count (T : ℝ) := Ncount T (2*T)

def step (T : ℝ) (i : ℕ) := gap T (Ncount 0 T + i)

/-- Contributions of internal pairs with at least one intervening label,
including repeated ordinates. -/
def inside (M : ℝ → ℝ → ℝ) (T a : ℝ) :=
  (∑ i ∈ Finset.range (count T), ∑ j ∈ Finset.Ico (i+2) (count T),
    M a (∑ k ∈ Finset.Ico i j, step T k)) / (count T : ℝ)

def pairs (M : ℝ → ℝ → ℝ) (T a : ℝ) :=
  inside M T a + (∑ i ∈ Finset.range (count T), M a (step T i)) / (count T : ℝ)

/-- Only the majorant error remains on adjacent pairs. -/
def credit (M : ℝ → ℝ → ℝ) (T a : ℝ) :=
  inside M T a + (∑ i ∈ Finset.range (count T),
    (M a (step T i) - (1 - transform a (step T i)))) / (count T : ℝ)

theorem credit_nonneg {M : ℝ → ℝ → ℝ} {a : ℝ}
    (h : ∀ x : ℝ, 1 - transform a x ≤ M a x) (T : ℝ) :
    0 ≤ credit M T a := by
  have hM (x : ℝ) : 0 ≤ M a x := by
    apply le_trans _ (h x)
    apply sub_nonneg.mpr
    unfold transform
    by_cases hz : a^2+x^2 = 0
    · rw [hz]; simp
    exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr (by nlinarith)
  exact add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hM _) (Nat.cast_nonneg _))
    (div_nonneg (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (h _)) (Nat.cast_nonneg _))

theorem exact_split (M : ℝ → ℝ → ℝ) {T a : ℝ} (ht : 0 < count T) (ha : 0 < a) :
    reading (dyadicLaw T) a = 1 - pairs M T a + credit M T a := by
  have hf : Continuous (transform a) := by
    unfold transform
    fun_prop (disch := intros; positivity)
  have he : reading (dyadicLaw T) a =
      (∑ i ∈ Finset.range (count T), transform a (step T i)) / (count T : ℝ) := by
    rw [reading, SignedCoverageRanks.dyadic_uniform]
    exact UniformLabels.integral_law _ ht (step T) _ hf.measurable
  have hn : (count T : ℝ) ≠ 0 := by positivity
  rw [he, pairs, credit, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  <;> ring

def Comparison (M : ℝ → ℝ → ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
    B a - 1 + reading sineFirstGapLaw a ≤ credit M T a + ε

/-- The all-width comparison needed for the true successor distribution.
Pair convergence is a hypothesis, separate from the remaining inequality. -/
theorem comparison_iff_gap {M : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hb : ∀ a : ℝ, 0 < a → Tendsto (fun T => pairs M T a) atTop (𝓝 (B a))) :
    Comparison M B ↔ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  rw [← lower_iff_gap]
  have hpos : ∀ᶠ T in atTop, 0 < count T := eventually_pos
  constructor
  · intro h a ha ε he
    filter_upwards [hpos, h a ha (ε/2) (by positivity),
      (hb a ha).eventually_lt_const (lt_add_of_pos_right (B a) (half_pos he))] with T ht hc hp
    rw [exact_split M ht ha]
    linarith only [hc, hp]
  · intro h a ha ε he
    filter_upwards [hpos, h a ha (ε/2) (by positivity),
      (hb a ha).eventually_const_lt (sub_lt_self (B a) (half_pos he))] with T ht hc hp
    rw [exact_split M ht ha] at hc
    linarith only [hc, hp]

open Lean in
run_cmd do
  for decl in [``credit_nonneg, ``exact_split, ``comparison_iff_gap] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.PrimePareto.Interior
