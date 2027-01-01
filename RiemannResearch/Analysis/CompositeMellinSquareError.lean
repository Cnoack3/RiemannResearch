import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.CompositeMellinSquare
import RiemannResearch.Analysis.CompositeMellinZero
import RiemannResearch.Analysis.SilentPrimeTraceHeight
import RiemannResearch.Analysis.TwinJointNeighbours
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Error from the prime squares in the width-zero trace

Source: user-provided width-zero argument. The finite estimate uses Mathlib's
Chebyshev upper bound for the sum of log p, without a prime number theorem.
-/

noncomputable section
open Finset Filter

namespace RiemannResearch.Analysis.CompositeMellinTransfer
open TwinJointGram SilentPrimeTrace

/-- Every exceptional start comes from a prime in (√X, √(2X+2)].
The lower cutoff supplies a factor log X / 2 in the Chebyshev sum. -/
theorem squareStarts_log_bound {X : ℕ} (hx : 6 ≤ X) :
    ((squareStarts X).card : ℝ) * Real.log X ≤
      2 * Real.log 4 * Real.sqrt (2 * (X : ℝ) + 2) := by
  let R := Real.sqrt (2 * (X : ℝ) + 2)
  let Q := (Ioc 0 ⌊R⌋₊).filter Nat.Prime
  let P := Q.filter fun p => X < p ^ 2
  have hX : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hsub : squareStarts X ⊆ P.image (fun p => p ^ 2 - 2) := by
    intro n hn
    obtain ⟨hl, hu, _, p, hp, _, he⟩ := (mem_squareStarts hx).mp hn
    have hs : p ^ 2 ≤ 2 * X + 2 := by omega
    have hlp : (p : ℝ) ≤ R := Real.le_sqrt_of_sq_le (by exact_mod_cast hs)
    exact mem_image.mpr ⟨p, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hlp⟩, hp⟩, by omega⟩, by omega⟩
  have hcard : (squareStarts X).card ≤ P.card :=
    (card_le_card hsub).trans card_image_le
  have htheta : (∑ p ∈ P, Real.log p) ≤ Chebyshev.theta R := by
    change (∑ p ∈ P, Real.log p) ≤ ∑ p ∈ Q, Real.log p
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  calc
    _ ≤ (P.card : ℝ) * Real.log X :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg hX.le)
    _ = ∑ _p ∈ P, Real.log X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, 2 * Real.log p := by
      refine sum_le_sum fun p hp => ?_
      have h : (X : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (mem_filter.mp hp).2.le
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith) h
    _ = 2 * ∑ p ∈ P, Real.log p := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (Real.log 4 * R) :=
      mul_le_mul_of_nonneg_left (htheta.trans
        (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg _))) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

/-- An explicit uniform error at the original polynomial height. -/
theorem screened_zero_error :
    ∀ᶠ X : ℕ in atTop,
      |screenedTrace X 0 (height X) - ((twinSites X).card : ℝ)| ≤
        36 * Real.log 4 ^ 2 / ((X : ℝ) * Real.log X ^ 2) := by
  filter_upwards [eventually_ge_atTop 6, screened_error] with X hx herr
  have hs := Nat.sqrt_pos.mpr (show 0 < X by omega)
  have he := herr 0 (by norm_num <;> omega)
  rw [screened_zero_union hx, card_union_of_disjoint (squareStarts_disjoint X),
    Nat.cast_add, add_sub_cancel_left] at he
  have h6 : (6 : ℝ) ≤ X := by exact_mod_cast hx
  have hX : (0 : ℝ) < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hsq := pow_le_pow_left₀ (by positivity) (squareStarts_log_bound hx) 2
  rw [mul_pow (2 * Real.log 4), Real.sq_sqrt (by positivity : 0 ≤ 2 * (X : ℝ) + 2)] at hsq
  refine he.trans ?_
  calc
    _ = 3 * (((squareStarts X).card : ℝ) * Real.log X) ^ 2 /
        ((X : ℝ) * Real.log X) ^ 2 := by field_simp <;> ring
    _ ≤ 3 * ((2 * Real.log 4) ^ 2 * (3 * (X : ℝ))) /
        ((X : ℝ) * Real.log X) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (hsq.trans
        (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))) (by norm_num)
    _ = _ := by field_simp <;> ring

end RiemannResearch.Analysis.CompositeMellinTransfer

run_cmd do
  for decl in [``RiemannResearch.Analysis.CompositeMellinTransfer.squareStarts_log_bound,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.screened_zero_error] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
