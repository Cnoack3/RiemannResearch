/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# Finite localization of a Mellin integral

A fixed compact interval has a finite subcover by open neighborhoods of
vanishing local L¹ error. Overlap is harmless by nonnegativity. This step
requires no lower bound on the distances between nearby zeros.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private theorem finite_cover_bound {ι : Type*} {g : ℝ → ℂ} (hg : Integrable g)
    (U : ι → Set ℝ) (hm : ∀ x, MeasurableSet (U x)) (s : Finset ι) :
    ∀ K : Set ℝ, K ⊆ ⋃ x ∈ s, U x →
      (∫ t in K, ‖g t‖) ≤ ∑ x ∈ s, ∫ t in U x, ‖g t‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro K hk
    have hz : K = ∅ := by simpa using hk
    simp [hz]
  | @insert x s hx ih =>
    intro K hk
    rw [Finset.sum_insert hx, ← integral_inter_add_sdiff (hm x) hg.norm.integrableOn]
    refine add_le_add (setIntegral_mono_set hg.norm.integrableOn
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ h => h.2)) (ih _ ?_)
    intro t ht
    obtain ⟨y, hy, hty⟩ := mem_iUnion₂.mp (hk ht.1)
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact (ht.2 hty).elim
    · exact mem_iUnion₂.mpr ⟨y, h, hty⟩

/-- Local vanishing on one neighborhood per point suffices on every fixed
compact set, even if the available radii depend on the point. -/
theorem compact_vanish {f : ℕ → ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hi : ∀ᶠ j in atTop, Integrable (f j))
    (h : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
      Tendsto (fun j => ∫ t in Icc (-r) r, ‖f j (x + t)‖) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t in K, ‖f j t‖) atTop (𝓝 0) := by
  classical
  choose r hr hl using fun x : K => h x x.property
  let U (x : K) := Ioo ((x : ℝ) + -r x) ((x : ℝ) + r x)
  have hc : K ⊆ ⋃ x : K, U x := by
    intro t ht
    let x : K := ⟨t, ht⟩
    apply mem_iUnion.mpr
    refine ⟨x, ?_⟩
    change (x : ℝ) + -r x < x ∧ (x : ℝ) < x + r x
    constructor <;> linarith only [hr x]
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun _ => isOpen_Ioo) hc
  have hlocal (x : K) : Tendsto (fun j => ∫ t in U x, ‖f j t‖) atTop (𝓝 0) := by
    apply (hl x).congr'
    refine Eventually.of_forall fun j => ?_
    have he := intervalIntegral.integral_comp_add_left
      (a := -r x) (b := r x) (fun t => ‖f j t‖) (x : ℝ)
    have hn : -r x ≤ r x := by linarith only [hr x]
    rw [intervalIntegral.integral_of_le hn, intervalIntegral.integral_of_le
      (by linarith only [hn] : (x : ℝ) + -r x ≤ x + r x)] at he
    dsimp only [U]
    rw [integral_Icc_eq_integral_Ioc, ← integral_Ioc_eq_integral_Ioo]
    exact he
  have hsum : Tendsto (fun j => ∑ x ∈ s, ∫ t in U x, ‖f j t‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s (fun x _ => hlocal x)
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) _ hsum
  exact hi.mono fun _ hj => finite_cover_bound hj U (fun _ => measurableSet_Ioo) s K hs

theorem compact_integral_vanish {f : ℕ → ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hi : ∀ᶠ j in atTop, Integrable (f j))
    (h : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
      Tendsto (fun j => ∫ t in Icc (-r) r, ‖f j (x + t)‖) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t in K, f j t) atTop (𝓝 0) :=
  squeeze_zero_norm' (Eventually.of_forall fun _ => norm_integral_le_integral_norm _)
    (compact_vanish hK hi h)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.compact_integral_vanish' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compact_integral_vanish

end RiemannResearch.Analysis.QuadraticSelbergWindow
