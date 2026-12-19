import RiemannResearch.Analysis.VandermondeParity
import RiemannResearch.RH.ParetoGramParity
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Tactic

/-! # Cross factors with repeated ordinates

Source: the user's Vandermonde parity question. Keep only the cross
factors between endpoints and zero occurrences, so no division by a
singular within-block Vandermonde is needed.
-/
noncomputable section
open Zeta23 Zeta23.RvM Finset
open RiemannResearch.Analysis.VandermondeParity
namespace RiemannResearch.RH.Pareto

def crossFactor (L U a b : ℝ) : ℝ :=
  ∏ ρ ∈ (zerosIn_finite L U).toFinset, ((ρ.im-a)*(ρ.im-b)) ^ zeroMult ρ

theorem crossFactor_sign {L U a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hl : L ≤ a) (hu : b ≤ U) (hga : GoodHeight a) (hgb : GoodHeight b) :
    Real.sign (crossFactor L U a b) = twoSign a b := by
  classical
  let X := (zerosIn_finite L U).toFinset
  let p := fun ρ : ℂ => a < ρ.im ∧ ρ.im ≤ b
  have he : X.filter p = (zerosIn_finite a b).toFinset := by
    ext ρ
    simp only [X, mem_filter, Set.Finite.mem_toFinset, p]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
      ⟨⟨h.1,hl.trans_lt h.2.1,h.2.2.trans hu⟩,h.2⟩⟩
  rw [twoSign_count ha hab hga hgb, Ncount,
    finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b), ← he,
    ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter, ← orient_eq, crossFactor, map_prod]
  apply Finset.prod_congr rfl
  intro ρ hρ
  have hn := ((Set.Finite.mem_toFinset _).mp hρ).1
  rw [map_pow, pair_sign hab (hga ρ hn) (hgb ρ hn)]
  by_cases h : a < ρ.im ∧ ρ.im ≤ b <;> simp [h]

theorem crossParity {ι : Type*} [Fintype ι] {L U : ℝ} (a b : ι → ℝ)
    (hg : ∀ i, 1 ≤ a i ∧ a i < b i ∧ L ≤ a i ∧ b i ≤ U ∧
      GoodHeight (a i) ∧ GoodHeight (b i)) :
    Real.sign (∏ i, crossFactor L U (a i) (b i)) = ∏ i, twoSign (a i) (b i) := by
  rw [← orient_eq, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨ha,hab,hl,hu,hga,hgb⟩ := hg i
  rw [orient_eq, crossFactor_sign ha hab hl hu hga hgb]

end RiemannResearch.RH.Pareto
