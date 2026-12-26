import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice obstruction for two prescribed dyadic descendants

The geometric part of an application of Lagarias and Rodgers, Theorem 1.8(i),
https://arxiv.org/abs/1907.03391. Their result supplies a process on a lattice
with sine correlations in a given frequency box. Here the lattice step is
adapted to the exact pair of cells, and every translate of this lattice is
proved to miss at least one cell. This says nothing adverse about zeta zeros.
-/

namespace RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy

theorem lattice_gap {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) :
    ∃ a : ℝ, 2 * δ ≤ a ∧ a ≤ 3 * δ ∧
      ∀ z : ℤ, (z : ℝ) * a ≤ ((q : ℝ) - 1) * δ ∨ ((q : ℝ) + 1) * δ ≤ (z : ℝ) * a := by
  let k := (q + 1) / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have h1 : (2 : ℝ) * k ≤ (q : ℝ) + 1 := by
    exact_mod_cast (show 2 * k ≤ q + 1 by dsimp [k]; omega)
  have h2 : (q : ℝ) + 1 ≤ 3 * (k : ℝ) := by
    exact_mod_cast (show q + 1 ≤ 3 * k by dsimp [k]; omega)
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let a := ((q : ℝ) + 1) * δ / k
  have he : (k : ℝ) * a = ((q : ℝ) + 1) * δ := by
    dsimp [a]
    field_simp
  have ha : 2 * δ ≤ a := by
    dsimp [a]
    rw [le_div_iff₀ hkp]
    nlinarith
  have hb : a ≤ 3 * δ := by
    dsimp [a]
    rw [div_le_iff₀ hkp]
    nlinarith
  refine ⟨a,ha,hb,?_⟩
  intro z
  have hpos : 0 ≤ a := by linarith
  rcases lt_or_ge z (k : ℤ) with hz|hz
  · left
    have hl : (z : ℝ) + 1 ≤ k := by exact_mod_cast (show z + 1 ≤ (k : ℤ) by omega)
    linarith [mul_le_mul_of_nonneg_right hl hpos]
  · right
    have hl : (k : ℝ) ≤ z := by exact_mod_cast hz
    exact he.symm.le.trans (mul_le_mul_of_nonneg_right hl hpos)

theorem prescribed_lattice {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    {q : ℕ} (hq : 0 < q) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 1 / (3 * δ) - 1 ≤ (1 - a) / a ∧
      ∀ (b t : ℝ) (i j : ℤ),
        b < t + (i : ℝ) * a → t + (i : ℝ) * a ≤ b + δ →
        b + q * δ < t + (j : ℝ) * a → t + (j : ℝ) * a ≤ b + q * δ + δ → False := by
  obtain ⟨a,ha,hb,hgap⟩ := lattice_gap hδ hq
  have hp : 0 < a := by linarith
  refine ⟨a,hp,by linarith,?_,?_⟩
  · rw [sub_div, div_self hp.ne']
    linarith [one_div_le_one_div_of_le hp hb]
  intro b t i j h1 h2 h3 h4
  have hg := hgap (j - i)
  rw [Int.cast_sub] at hg
  rcases hg with h|h <;> linarith

end RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
