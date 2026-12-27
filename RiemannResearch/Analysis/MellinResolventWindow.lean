import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Finite regularized Mellin resolvent estimates

Mixed TP-06, paper-391. The actual distance sum and cofinal crossing are separate.
-/
open scoped BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow

theorem resolvent_nontwin_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (ha : r ≤ 1/16) : δ*r/(1-r+δ) ≤ (16/15)*δ*r := by
  apply (div_le_iff₀ (by linarith : 0 < 1-r+δ)).mpr
  have hden : (1:ℝ) ≤ (16/15)*(1-r+δ) := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hden (mul_nonneg hδ.le hr)]

theorem resolvent_weighted_sum {ι : Type*} (s : Finset ι)
    (w r : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1/16) :
    (∑ i ∈ s, w i * (δ*r i/(1-r i+δ))) ≤
      (16/15)*δ * ∑ i ∈ s, w i * r i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  calc
    _ ≤ w i * ((16/15)*δ*r i) := mul_le_mul_of_nonneg_left
      (resolvent_nontwin_le hδ (hr i hi).1 (hr i hi).2) (hw i hi)
    _ = _ := by ring

theorem resolvent_scaled_crossing {Y δ r A L : ℝ}
    (hδ : 0 < δ) (hscale : δ * Y^4 = 1)
    (hlo : 1/2 ≤ r) (hhi : r ≤ 1)
    (hgap : (1-r+δ)*Y^2 ≤ A) (hmargin : 2*A < L^2) :
    1 < Y^2 * L^2 * (δ*r/(1-r+δ)) := by
  rw [← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < 1-r+δ), one_mul]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg Y)
  calc
    _ ≤ A := hgap
    _ < L^2*r := by
      nlinarith only [hmargin, mul_le_mul_of_nonneg_left hlo (sq_nonneg L)]
    _ = (δ*Y^4)*(L^2*r) := by rw [hscale, one_mul]
    _ = _ := by ring

end RiemannResearch.Analysis.TwinMellinWindow

#print axioms RiemannResearch.Analysis.TwinMellinWindow.resolvent_nontwin_le
#print axioms RiemannResearch.Analysis.TwinMellinWindow.resolvent_weighted_sum
#print axioms RiemannResearch.Analysis.TwinMellinWindow.resolvent_scaled_crossing
run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinMellinWindow.resolvent_nontwin_le,
      ``RiemannResearch.Analysis.TwinMellinWindow.resolvent_weighted_sum,
      ``RiemannResearch.Analysis.TwinMellinWindow.resolvent_scaled_crossing] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"
