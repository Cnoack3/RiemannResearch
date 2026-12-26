import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace RiemannResearch.Analysis.AllPrimeCurvature

theorem weighted_filter_bounds {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (h : ι → ι → ℝ) (good : ι → ι → Prop) [DecidableRel good]
    {e : ℝ} (he : 0 ≤ e) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1)
    (hb : ∀ i ∈ s, ∀ j ∈ s, ¬good i j → -e ≤ h i j ∧ h i j ≤ 0) :
    let d := (∑ i ∈ s, w i * ∑ j ∈ s, w j * (if good i j then h i j else 0)) -
      ∑ i ∈ s, w i * ∑ j ∈ s, w j * h i j
    0 ≤ d ∧ d ≤ e := by
  let avg : (ι → ℝ) → ℝ := fun f => ∑ i ∈ s, w i * f i
  have bound (f g : ι → ℝ)
      (b : ∀ i ∈ s, 0 ≤ f i - g i ∧ f i - g i ≤ e) :
      0 ≤ avg f - avg g ∧ avg f - avg g ≤ e := by
    dsimp only [avg]
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    refine ⟨Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (b i hi).1), ?_⟩
    calc
      _ ≤ ∑ i ∈ s, w i * e :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (b i hi).2 (hw i hi))
      _ = e := by rw [← Finset.sum_mul, hs, one_mul]
  dsimp only
  refine bound (fun i => avg (fun j => if good i j then h i j else 0))
    (fun i => avg (h i)) ?_
  intro i hi
  refine bound (fun j => if good i j then h i j else 0) (h i) ?_
  intro j hj
  by_cases hij : good i j
  · simp [hij, he]
  · obtain ⟨h₁,h₂⟩ := hb i hi j hj hij
    rw [if_neg hij]
    constructor <;> linarith


theorem filter_sign {v a : ℝ} (ha : 0 ≤ a) (hv : v ≤ 0 ∨ 2 ≤ v) :
    v * (2 - v) * a ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg _ ha
  rcases hv with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem filter_strict_sign {v a : ℝ} (ha : 0 < a) (h₀ : 0 < v) (h₂ : v < 2) :
    0 < v * (2 - v) * a := mul_pos (mul_pos h₀ (sub_pos.mpr h₂)) ha

theorem gap_two_separation {X p q : ℝ} (hX : 1 ≤ X)
    (hq : q ≤ 2 * X + 2) (hgap : p + 4 ≤ q) :
    p * (X + 1) ≤ q * (X - 1) := by
  calc
    p * (X + 1) ≤ (q - 4) * (X + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ q * (X - 1) := by linarith

theorem leakage_reduce {u a e : ℝ} (hu : 1 ≤ u ^ 2)
    (ha : 0 ≤ a) (hdecay : u ^ 2 * a ≤ e) :
    -e ≤ (1 - u ^ 2) * a ∧ (1 - u ^ 2) * a ≤ 0 := by
  constructor
  · nlinarith
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ha

theorem positive_has_mark {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (h : ι → ι → ℝ) (good : ι → ι → Prop)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, ¬ good i j → h i j ≤ 0)
    (hp : 0 < ∑ i ∈ s, w i * ∑ j ∈ s, w j * h i j) :
    ∃ i ∈ s, ∃ j ∈ s, good i j := by
  classical
  by_contra hn
  have htotal : (∑ i ∈ s, w i * ∑ j ∈ s, w j * h i j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    apply mul_nonpos_of_nonneg_of_nonpos (hw i hi)
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonneg_of_nonpos (hw j hj)
      (hoff i hi j hj (fun hg => hn ⟨i, hi, j, hj, hg⟩))
  exact (not_lt_of_ge htotal) hp

theorem witness_margin {m total e witness threshold : ℝ}
    (hLeak : m - total ≤ e) (hWitness : witness ≤ m)
    (hMargin : threshold + e < witness) : threshold < total := by linarith

end RiemannResearch.Analysis.AllPrimeCurvature

-- Reject any transitive axiom outside the repository's standard allowlist.
run_cmd do
  for decl in [``RiemannResearch.Analysis.AllPrimeCurvature.weighted_filter_bounds,
      ``RiemannResearch.Analysis.AllPrimeCurvature.filter_sign,
      ``RiemannResearch.Analysis.AllPrimeCurvature.filter_strict_sign,
      ``RiemannResearch.Analysis.AllPrimeCurvature.gap_two_separation,
      ``RiemannResearch.Analysis.AllPrimeCurvature.leakage_reduce,
      ``RiemannResearch.Analysis.AllPrimeCurvature.positive_has_mark,
      ``RiemannResearch.Analysis.AllPrimeCurvature.witness_margin] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
