/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergUnit
import RiemannResearch.Analysis.QuadraticSelbergContour
import RiemannResearch.Analysis.QuadraticSelbergModes
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.ZeroSummability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Uniform L¹ tails on the moving vertical line

The height cutoff is independent of the dyadic index. Unit intervals
are disjoint with the same endpoint convention used in the zero counts.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private def piecesAt (U : ℝ) (k : ℤ) : Set ℝ :=
  Ioc (k : ℝ) ((k : ℝ) + 1) ∩ (Icc (-U) U)ᶜ

private theorem disjoint_pieces (U : ℝ) :
    Pairwise (Function.onFun Disjoint (piecesAt U)) := by
  have he {k l : ℤ} (h : k < l) : Disjoint (piecesAt U k) (piecesAt U l) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    have hh : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
    exact (not_lt_of_ge (ht.1.2.trans hh)) ht'.1.1
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact he h
  · exact (he h).symm

private theorem cover (U : ℝ) : (⋃ k : ℤ, piecesAt U k) = (Icc (-U) U)ᶜ := by
  ext t
  simp only [mem_iUnion, piecesAt, mem_inter_iff]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h =>
    ⟨WeilEF.key t, ⟨WeilEF.key_lt _, WeilEF.le_key_add_one _⟩, h⟩⟩

theorem density_tail (rh : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ j : ℕ, 2 < scale j →
      (∫ t in (Icc (-U) U)ᶜ, ‖density j t‖) ≤ ε := by
  classical
  obtain ⟨C, hC, hb⟩ := unit_bound rh
  let b (k : ℤ) := C * envelope k
  have hs : Summable b := summable_envelope.mul_left C
  have hp (k : ℤ) : 0 ≤ b k := mul_nonneg hC.le (envelope_nonneg k)
  obtain ⟨F, hF⟩ := (hs.hasSum.eventually
    (lt_mem_nhds (sub_lt_self (∑' k, b k) hε))).exists
  change (∑' k, b k) - ε < ∑ k ∈ F, b k at hF
  let U := (∑ k ∈ F, |(k : ℝ)|) + 7
  have hu : 7 ≤ U := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨U, by linarith, fun j hj => ?_⟩
  let w (k : ℤ) := ∫ t in piecesAt U k, ‖density j t‖
  have hn (k : ℤ) (hk : |(k : ℝ)| + 1 ≤ U) : w k = 0 := by
    have he : piecesAt U k = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro t ht
      apply ht.2
      exact ⟨by linarith [ht.1.1, neg_le_abs (k : ℝ)],
        by linarith [ht.1.2, le_abs_self (k : ℝ)]⟩
    simp [w, he]
  have hw (k : ℤ) : w k ≤ b k := by
    by_cases h : |(k : ℝ)| + 1 ≤ U
    · exact (hn k h).trans_le (hp _)
    apply le_trans _ (hb k (by linarith) j hj)
    exact setIntegral_mono_set (density_integrable rh hj).norm.integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx => hx.1)
  have hi : HasSum w (∫ t in (Icc (-U) U)ᶜ, ‖density j t‖) := by
    rw [← cover]
    exact hasSum_integral_iUnion (fun _ => measurableSet_Ioc.inter measurableSet_Icc.compl)
      (disjoint_pieces U) (density_integrable rh hj).norm.integrableOn
  apply le_of_tendsto hi
  filter_upwards [eventually_ge_atTop F] with S hS
  change (∑ k ∈ S, w k) ≤ ε
  have hz : ∑ k ∈ F, w k = 0 := Finset.sum_eq_zero fun k hk =>
    hn k (by
      have ht := Finset.single_le_sum (f := fun n : ℤ => |(n : ℝ)|)
        (fun _ _ => abs_nonneg _) hk
      unfold U
      linarith)
  rw [← Finset.sum_sdiff hS, hz, add_zero]
  apply (Finset.sum_le_sum fun k _ => hw k).trans
  have hl := hs.sum_le_tsum S (fun k _ => hp k)
  rw [← Finset.sum_sdiff hS] at hl
  linarith

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.density_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_tail

end RiemannResearch.Analysis.QuadraticSelbergWindow
