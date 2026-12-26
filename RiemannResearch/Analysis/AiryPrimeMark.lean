import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace RiemannResearch.Analysis.AiryPrimeMark

noncomputable def deficit (z : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => deficit z xs * (1 - z*x) + z*x

theorem deficit_eq_product (z : ℝ) (xs : List ℝ) :
    deficit z xs = 1 - (xs.map (fun x => 1 - z*x)).prod := by
  induction xs with
  | nil => simp [deficit]
  | cons x xs ih => simp only [deficit, List.map_cons, List.prod_cons, ih]; ring

theorem finite_chord (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    0 ≤ deficit z xs ∧ deficit z xs ≤ 1 ∧
      z * deficit 1 xs ≤ deficit z xs ∧ deficit z xs ≤ z * xs.sum := by
  induction xs generalizing z with
  | nil => simp [deficit]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := fun y hy => h y (List.mem_cons_of_mem x hy)
    have hz := ih ht z hz₀ hz₁
    have hprod : 0 ≤ z*x := mul_nonneg hz₀ hx.1
    have hprod' : z*x ≤ 1 := (mul_le_mul_of_nonneg_right hz₁ hx.1).trans (by simpa using hx.2)
    have hn : 0 ≤ 1-z*x := sub_nonneg.mpr hprod'
    simp only [deficit, one_mul, List.sum_cons]
    refine ⟨add_nonneg (mul_nonneg hz.1 hn) hprod, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hz.2.1 hn]
    · have hbase := (ih ht 1 zero_le_one le_rfl).1
      have hl := mul_le_mul_of_nonneg_right hz.2.2.1 hn
      have he := mul_nonneg (mul_nonneg hprod (sub_nonneg.mpr hz₁)) hbase
      nlinarith
    · nlinarith [mul_nonneg hz.1 hprod, hz.2.2.2]

theorem relative_crossing {q d D e : ℝ} (h : |d-D| ≤ e) (he : e < q/2) :
    (D = 1 → 1-q/2 < d) ∧ (D = 1-q → d < 1-q/2) := by
  have h' := abs_le.mp h
  constructor <;> intro hD <;> linarith [h'.1, h'.2]

theorem directed_crossing {q d D : ℝ} :
    (D = 1 → D-d < q/2 → 1-q/2 < d) ∧
    (D = 1-q → d-D < q/2 → d < 1-q/2) := by
  constructor <;> intros <;> linarith

end RiemannResearch.Analysis.AiryPrimeMark

run_cmd do
  for decl in [``RiemannResearch.Analysis.AiryPrimeMark.deficit_eq_product,
      ``RiemannResearch.Analysis.AiryPrimeMark.finite_chord,
      ``RiemannResearch.Analysis.AiryPrimeMark.relative_crossing,
      ``RiemannResearch.Analysis.AiryPrimeMark.directed_crossing] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
