import RiemannResearch.Analysis.MellinMarkedFredholm
import Mathlib.MeasureTheory.Measure.Real

/-!
# A fixed horizontal Mellin mark in two coupled edge statistics

Only a comparison of the marked and unmarked statistics on the same samples
uses their coupling. Equality of their limiting marginal CDFs cannot accept
a positive persistent shift in probability. This applies to a continuous
Tracy–Widom marginal once both marginal limits and the arithmetic comparison
are proved. No edge limit for a new arithmetic statistic is asserted here.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.Analysis.MellinMarkedEdgeComparison

/-- A positive CDF increment gives a lower bound on failures of a proposed
pointwise shift, with arbitrary dependence between the two observations. -/
theorem cdf_gap_le_failure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X Y : Ω → ℝ) (a d : ℝ) :
    μ.real {ω | Y ω ≤ a} - μ.real {ω | X ω ≤ a-d} ≤ μ.real {ω | Y ω-X ω < d} := by
  have hsub : {ω | Y ω ≤ a} ⊆ {ω | X ω ≤ a-d} ∪ {ω | Y ω-X ω < d} := by
    intro ω hω
    change Y ω ≤ a at hω
    by_cases h : X ω ≤ a-d
    · exact Or.inl h
    · exact Or.inr (by change Y ω-X ω < d; linarith)
  have hu := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith only [hu]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  (X Y : (n : ℕ) → Ω n → ℝ)

theorem positive_gap_prevents_common_cdf {a d Fx Fy : ℝ} (hsep : Fx < Fy)
    (hx : Tendsto (fun n => (μ n).real {ω | X n ω ≤ a-d}) atTop (𝓝 Fx))
    (hy : Tendsto (fun n => (μ n).real {ω | Y n ω ≤ a}) atTop (𝓝 Fy)) :
    ¬ Tendsto (fun n => (μ n).real {ω | Y n ω-X n ω < d}) atTop (𝓝 0) := by
  intro h
  have hu : Fy-Fx ≤ 0 := le_of_tendsto_of_tendsto' (hy.sub hx) h
    (fun n => cdf_gap_le_failure (μ n) (X n) (Y n) a d)
  linarith

open ActualZeroOrdinate MontgomeryFormFactor MellinMarkedFredholm

/-- The fixed-zero test is unnormalised. The final hypothesis is an open
arithmetic coupling when the two observations are proposed passage fields. -/
theorem critical_of_marked_edge_transfer {ρ : ℂ} {H L t : ℝ} (hρ : ρ ∈ cutoff H)
    (hL : 0 < L) (ht : 0 < t) (height : ℕ → ℝ) (hh : ∀ᶠ n in atTop, H ≤ height n)
    (F : ℝ → ℝ) (hsep : ∀ d : ℝ, 0 < d → ∃ a, F (a-d) < F a)
    (hx : ∀ a : ℝ, Tendsto (fun n => (μ n).real {ω | X n ω ≤ a}) atTop (𝓝 (F a)))
    (hy : ∀ a : ℝ, Tendsto (fun n => (μ n).real {ω | Y n ω ≤ a}) atTop (𝓝 (F a)))
    (htransfer : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => (μ n).real {ω | Y n ω-X n ω < actualDet (height n) L t-1-ε})
      atTop (𝓝 0)) : ρ.re = 1/2 := by
  by_contra hoff
  let d := t*(L*|ρ.re-1/2|)^2/2
  have hd : 0 < d := by
    have h := abs_pos.mpr (sub_ne_zero.mpr hoff)
    dsimp [d]
    positivity
  obtain ⟨a,ha⟩ := hsep d hd
  apply positive_gap_prevents_common_cdf μ X Y ha (hx (a-d)) (hy a)
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) _ (htransfer d hd)
  filter_upwards [hh] with n hn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change Y n ω-X n ω < d at hω
  change Y n ω-X n ω < actualDet (height n) L t-1-d
  have h := actualDet_persistent hρ hL.le ht.le hn
  dsimp [d] at hω ⊢
  linarith

end RiemannResearch.Analysis.MellinMarkedEdgeComparison

/--
info: 'RiemannResearch.Analysis.MellinMarkedEdgeComparison.cdf_gap_le_failure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.Analysis.MellinMarkedEdgeComparison.cdf_gap_le_failure

/--
info: 'RiemannResearch.Analysis.MellinMarkedEdgeComparison.critical_of_marked_edge_transfer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.Analysis.MellinMarkedEdgeComparison.critical_of_marked_edge_transfer
