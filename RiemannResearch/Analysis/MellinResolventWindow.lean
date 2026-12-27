import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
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

namespace RiemannResearch.Analysis.TwinMellinWindow
/-- Mixed TP-06, paper-1099. Transfer first-moment errors through centering at slope `μ`. -/
theorem centered_first_moment {mass mom m μ ε η : ℝ}
    (hmass : abs (mass-m) ≤ ε) (hmom : abs (mom-μ*m) ≤ η) :
    abs (mom-μ*mass) ≤ η+abs (μ)*ε := by
  calc
    abs (mom-μ*mass) = abs ((mom-μ*m)+μ*(m-mass)) := by
      exact congrArg (fun x : ℝ => abs (x)) (by ring)
    _ ≤ abs (mom-μ*m) + abs (μ*(m-mass)) := abs_add_le _ _
    _ ≤ η+abs (μ)*ε := by
      rw [abs_mul, abs_sub_comm m mass]
      exact add_le_add hmom (mul_le_mul_of_nonneg_left hmass (abs_nonneg μ))

end RiemannResearch.Analysis.TwinMellinWindow
#print axioms RiemannResearch.Analysis.TwinMellinWindow.centered_first_moment

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinMellinWindow.resolvent_nontwin_le,
      ``RiemannResearch.Analysis.TwinMellinWindow.resolvent_weighted_sum,
      ``RiemannResearch.Analysis.TwinMellinWindow.resolvent_scaled_crossing,
      ``RiemannResearch.Analysis.TwinMellinWindow.centered_first_moment] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

namespace RiemannResearch.Analysis.TwinMellinWindow
/- Mixed Research Program, paper-489. -/
theorem squared_resolvent_nontwin_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (ha : r ≤ 1/16) : (δ*r/(1-r+δ))^2 ≤ (16/15:ℝ)^2*δ^2*r := by
  have hd : 0 < 1-r+δ := by linarith
  have hs := pow_le_pow_left₀ (div_nonneg (mul_nonneg hδ.le hr) hd.le)
    (resolvent_nontwin_le hδ hr ha) 2
  have hr2 : r^2 ≤ r := by nlinarith only [mul_nonneg hr (show 0 ≤ 1-r by linarith)]
  exact hs.trans (by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left hr2 (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem squared_resolvent_weighted {ι : Type*} (s : Finset ι)
    (w r : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1/16) :
    (∑ i ∈ s, w i * (δ*r i/(1-r i+δ))^2) ≤
      (16/15:ℝ)^2*δ^2 * ∑ i ∈ s, w i * r i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  calc
    _ ≤ w i * ((16/15:ℝ)^2*δ^2*r i) := mul_le_mul_of_nonneg_left
      (squared_resolvent_nontwin_le hδ (hr i hi).1 (hr i hi).2) (hw i hi)
    _ = _ := by ring
end RiemannResearch.Analysis.TwinMellinWindow

#print axioms RiemannResearch.Analysis.TwinMellinWindow.squared_resolvent_nontwin_le
#print axioms RiemannResearch.Analysis.TwinMellinWindow.squared_resolvent_weighted
run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinMellinWindow.squared_resolvent_nontwin_le,
      ``RiemannResearch.Analysis.TwinMellinWindow.squared_resolvent_weighted] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

namespace RiemannResearch.Analysis.TwinMellinWindow
/- Mixed Research Program, paper-564. -/
theorem resolvent_boundary_telescope {j : ℝ} (hj : 0 < j) :
    j / (j+1)^4 ≤ (1 / j^2 - 1 / (j+1)^2) / 2 := by
  have hp : 0 < j+1 := by linarith
  field_simp [hj.ne', hp.ne'] <;> nlinarith [sq_nonneg j]
end RiemannResearch.Analysis.TwinMellinWindow

#print axioms RiemannResearch.Analysis.TwinMellinWindow.resolvent_boundary_telescope
run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinMellinWindow.resolvent_boundary_telescope] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"
