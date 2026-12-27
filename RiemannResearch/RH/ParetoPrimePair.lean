import Lean.Util.CollectAxioms
import RiemannResearch.RH.ParetoTwinQuotient
import RiemannResearch.RH.ParetoDualGram
import RiemannResearch.RH.ParetoTwinNorm
import RiemannResearch.RH.MobiusCoefficientStabilization
import RiemannResearch.RH.ParetoNormalizedResidueHilbert
import RiemannResearch.RH.ArithmeticCumulativeBasic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Actual Pareto prime quotient and the normalized two-label Gram determinant

Source: Pareto Prime Atoms and Fredholm Holes, p. 5, supplied by the user.
The Riesz vector of the restricted coordinate is the orthogonal projection
of the ambient Riesz vector. We form the restriction directly.
-/

namespace RiemannResearch.RH.ParetoTwinQuotient
noncomputable section

open Pareto Pareto.CoefficientStabilization ArithmeticCumulative
open scoped RealInnerProductSpace

def atom (n : ℕ) : ThresholdHilbert :=
  if hn : 0 < n then normalizedResidueHilbert n hn else 0

theorem actual_coordinate (i : ℕ) (hi : 1 < i) (p : ℕ) (hp : p.Prime) :
    coefficientCLM i (atom p) = if i = p then 1 else 0 := by
  rw [atom, dif_pos hp.pos, coefficient_normalizedResidue i p hi hp.pos]

theorem prime_quotient_dim (s : Finset ℕ) :
    Module.finrank ℝ ((primeSpan atom) ⧸ deleted atom s) = (s.filter Nat.Prime).card :=
  deletion_finrank atom coefficientCLM actual_coordinate s

abbrev V : Submodule ℝ ThresholdHilbert := primeSpan atom

local instance : CompleteSpace V :=
  by
    have : IsClosed (V : Set ThresholdHilbert) := Submodule.isClosed_topologicalClosure _
    exact IsClosed.completeSpace_coe

def projected (n : ℕ) : V :=
  (InnerProductSpace.toDual ℝ V).symm ((coefficientCLM n).comp V.subtypeL)

theorem projected_eq (n : ℕ) (x : V) : ⟪projected n, x⟫ = coefficientCLM n x.val := by
  simp [projected, InnerProductSpace.toDual_symm_apply]

def gen (n : ℕ) (hn : n.Prime) : V := ⟨atom n, prime_mem atom hn⟩

theorem gen_eq (i : ℕ) (hi : 1 < i) {n : ℕ} (hn : n.Prime) :
    ⟪projected i, gen n hn⟫ = if i = n then 1 else 0 := by
  rw [projected_eq]
  exact actual_coordinate i hi n hn

theorem projected_zero {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) : projected n = 0 := by
  have hsub : V ≤ (coefficientCLM n).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (coefficientCLM n).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨p, h, rfl⟩
    change Nat.Prime p at h
    change coefficientCLM n (atom p) = 0
    rw [actual_coordinate n hn p h, if_neg (show n ≠ p from fun e => hp (e.symm ▸ h))]
  have hz : ⟪projected n, projected n⟫ = 0 := by
    rw [projected_eq]
    exact hsub (projected n).property
  exact inner_self_eq_zero.mp hz

def gramDet (n : ℕ) : ℝ := (dualGram (projected n) (projected (n + 2))).det

/-- The zero extension below label two lets us index partial products by range. -/
def factor (n : ℕ) : ℝ :=
  if 1 < n then 4 * gramDet n / ((n : ℝ) * (n + 2)) else 0

theorem off_pair {n : ℕ} (hp : ¬ (n.Prime ∧ (n + 2).Prime)) : factor n = 0 := by
  by_cases hn : 1 < n
  · by_cases h : n.Prime
    · have hh := projected_zero (by omega : 1 < n + 2) (fun h' => hp ⟨h,h'⟩)
      simp [factor, gramDet, gram_eq, hh]
    · simp [factor, gramDet, gram_eq, projected_zero hn h]
  · simp [factor, hn]

set_option maxHeartbeats 800000 in -- Both dual tests unfold the restricted Riesz map.
theorem dual_tests {n : ℕ} (hp : n.Prime) (hq : (n + 2).Prime) :
    1 ≤ gramDet n * ‖atom n‖ ^ 2 * ‖atom (n + 2)‖ ^ 2 ∧
    1 ≤ gramDet n * ‖atom n‖ ^ 2 * ‖atom n - atom (n + 2)‖ ^ 2 := by
  have h₀ : ⟪projected n, gen n hp⟫ = 1 := by rw [gen_eq _ hp.one_lt, if_pos rfl]
  have h₁ : ⟪projected n, gen (n + 2) hq⟫ = 0 := by rw [gen_eq _ hp.one_lt, if_neg (by omega)]
  have h₂ : ⟪projected (n + 2), gen n hp⟫ = 0 := by rw [gen_eq _ hq.one_lt, if_neg (by omega)]
  have h₃ : ⟪projected (n + 2), gen (n + 2) hq⟫ = 1 := by rw [gen_eq _ hq.one_lt, if_pos rfl]
  have hn : ‖gen n hp‖ = ‖atom n‖ := rfl
  have hn' : ‖gen (n + 2) hq‖ = ‖atom (n + 2)‖ := rfl
  have hs : ‖gen n hp - gen (n + 2) hq‖ = ‖atom n - atom (n + 2)‖ := rfl
  have a := biorthogonal_bound h₀ h₁ h₃
  have b := sheared_bound h₀ h₁ h₂ h₃
  rw [hn, hn'] at a
  rw [hn, hs] at b
  exact ⟨a,b⟩

theorem atom_upper {n : ℕ} (hp : n.Prime) : ‖atom n‖ ^ 2 < 4 / (3 * (n : ℝ)) := by
  rw [atom, dif_pos hp.pos]
  exact normalizedResidueHilbert_norm_sq_lt_four_thirds n hp.pos

private theorem gram_pos {n : ℕ} (hp : n.Prime) (hq : (n + 2).Prime) : 0 < gramDet n := by
  by_contra! h
  have hx := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖atom n‖)) (sq_nonneg ‖atom (n + 2)‖)
  linarith only [hx, (dual_tests hp hq).1]

theorem pair_bound {n : ℕ} (hp : n.Prime) (hq : (n + 2).Prime) : 9 / 4 < factor n := by
  have hn := hp.pos
  have hd := gram_pos hp hq
  have h₁ := atom_upper hp
  have h₂ := atom_upper hq
  rw [Nat.cast_add, Nat.cast_ofNat] at h₂
  have h : 1 < gramDet n * (4 / (3 * (n : ℝ))) * (4 / (3 * (n + 2 : ℝ))) := by
    refine (dual_tests hp hq).1.trans_lt ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁.le hd.le)
      (sq_nonneg _)) ?_
    exact mul_lt_mul_of_pos_left h₂ (by positivity)
  rw [factor, if_pos hp.one_lt]
  field_simp at h ⊢
  linarith only [h]

theorem factor_nonneg (n : ℕ) : 0 ≤ factor n := by
  by_cases hp : n.Prime ∧ (n + 2).Prime
  · exact le_trans (by norm_num) (pair_bound hp.1 hp.2).le
  · rw [off_pair hp]

theorem factor_pos_iff (n : ℕ) : 0 < factor n ↔ n.Prime ∧ (n + 2).Prime := by
  constructor
  · intro h
    by_contra hp
    rw [off_pair hp] at h
    exact (lt_irrefl 0) h
  · rintro ⟨hp,hq⟩
    exact lt_trans (by norm_num) (pair_bound hp hq)

theorem harmonic_gain {n : ℕ} (hp : n.Prime) (hq : (n + 2).Prime) :
    3 * (n : ℝ) * (n + 1) ≤
      4 * (n + 2) * (Real.log ((n : ℝ) + 1) + 3) * factor n := by
  have hn := hp.pos
  have hd := gram_pos hp hq
  have h₁ := atom_upper hp
  have h₂ : ‖atom n - atom (n + 2)‖ ^ 2 ≤
      4 * (Real.log ((n : ℝ) + 1) + 3) / ((n : ℝ) * (n + 1)) := by
    rw [atom, dif_pos hp.pos, atom, dif_pos hq.pos, le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact normalizedResidue_shift_two_log_bound n hn
  have h := (dual_tests hp hq).2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁.le hd.le) h₂ (sq_nonneg _) (by positivity))
  rw [factor, if_pos hp.one_lt]
  field_simp at h ⊢
  linarith only [h]

end
end RiemannResearch.RH.ParetoTwinQuotient

run_cmd do
  for decl in [``RiemannResearch.RH.ParetoTwinQuotient.actual_coordinate,
      ``RiemannResearch.RH.ParetoTwinQuotient.prime_quotient_dim,
      ``RiemannResearch.RH.ParetoTwinQuotient.projected_eq,
      ``RiemannResearch.RH.ParetoTwinQuotient.gen_eq,
      ``RiemannResearch.RH.ParetoTwinQuotient.projected_zero,
      ``RiemannResearch.RH.ParetoTwinQuotient.off_pair,
      ``RiemannResearch.RH.ParetoTwinQuotient.dual_tests,
      ``RiemannResearch.RH.ParetoTwinQuotient.atom_upper,
      ``RiemannResearch.RH.ParetoTwinQuotient.pair_bound,
      ``RiemannResearch.RH.ParetoTwinQuotient.factor_nonneg,
      ``RiemannResearch.RH.ParetoTwinQuotient.factor_pos_iff,
      ``RiemannResearch.RH.ParetoTwinQuotient.harmonic_gain] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
