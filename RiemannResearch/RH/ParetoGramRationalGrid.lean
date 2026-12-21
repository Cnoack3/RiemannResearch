import RiemannResearch.Analysis.XiRationalGrid
import RiemannResearch.Analysis.XiRationalFocus
import RiemannResearch.RH.ParetoGramHeight
import RiemannResearch.RH.ParetoGramDoubling
import RiemannResearch.RH.ParetoGramTransport
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuing the Pareto simplicity certificate by rational kernels

The base case uses the 56 readings in `ParetoGramHeight`. The new shell
tests use the paired kernels of `XiRationalGrid`. No existence of passing
shells above the base case is assumed in the first theorem.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.RH.Pareto.GramTransport

open RiemannResearch.Analysis ActualZeroOrdinate ActualZeroHorizontalEnergy XiRationalFocus

/-- The established interval admits passing finite grids of every sufficiently
large size in the square schedule. This does not specify the first such grid. -/
theorem grid_base (rh : RiemannHypothesis) :
    ∀ᶠ k : ℕ in atTop, Pass (224961 / 10000) k (k ^ 2 - 1) :=
  eventually_pass rh (by norm_num) (simple_through_224961 rh)

/-- The extension tests can be performed on successive shells only. -/
theorem unique_of_extension (rh : RiemannHypothesis) {Q : ℝ} (hQ : 1 ≤ Q)
    {k n : ℕ} (hp : Extend (224961 / 10000) Q k n) : Unique Q :=
  (unique_iff rh Q).mpr
    (extend_simple rh hQ (by norm_num) (simple_through_224961 rh) hp)

/-- On any extended interval the factor-three exception set eventually vanishes. -/
theorem no_bad_of_extension (rh : RiemannHypothesis) {Q : ℝ} (hQ : 1 ≤ Q)
    {k n : ℕ} (hp : Extend (224961 / 10000) Q k n) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ U : ℝ, U ≤ Q → bad U h = ∅ := by
  filter_upwards [unique_doubling rh (by norm_num : (2 : ℝ) < 3)
    (unique_of_extension rh hQ hp)] with h he
  intro U hU
  apply Set.eq_empty_of_forall_notMem
  intro t ht
  exact (he t ⟨ht.1.1, ht.1.2.trans hU⟩).not_gt ht.2

/-- Doubling the height at each step. -/
def stage (j : ℕ) : ℝ := (224961 / 10000) * 2 ^ j

lemma stage_ge (j : ℕ) : (j : ℝ) + 1 ≤ stage j := by
  induction j with
  | zero => norm_num [stage]
  | succ j ih =>
    rw [show stage (j + 1) = stage j * 2 by unfold stage; rw [pow_succ]; ring, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) j]

/-- A separate finite test on every new dyadic shell is necessary and
sufficient. The right hand side involves only the prime - reading budgets. -/
theorem simple_iff_dyadic_extensions (rh : RiemannHypothesis) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
      ∀ j : ℕ, ∃ k n, Extend (stage j) (stage (j + 1)) k n := by
  have h (j : ℕ) : 1 ≤ stage j := by linarith [stage_ge j, Nat.cast_nonneg (α := ℝ) j]
  constructor
  · intro hs j
    obtain ⟨k, n, hp⟩ := (simple_iff_pass rh (h (j + 1))).mp
      (fun ρ hρ => hs ρ (mem_cutoff.mp hρ).1)
    exact ⟨k, n, hp.1, hp.2.1, fun i hi _ => hp.2.2 i hi⟩
  · intro he
    have hall (j : ℕ) : SimpleThrough (stage j) := by
      induction j with
      | zero => simpa [stage] using (show SimpleThrough (224961 / 10000)
          from simple_through_224961 rh)
      | succ j ih =>
        obtain ⟨k, n, hp⟩ := he j
        exact extend_simple rh (h _) (by linarith [h j]) ih hp
    intro ρ hρ
    obtain ⟨j, hj⟩ := exists_nat_gt |ρ.im|
    exact simple_abs (hall j) (⟨ρ, hρ⟩ : ActualZero)
      (show |ρ.im| ≤ stage j by linarith [stage_ge j])

/-- info: 'RiemannResearch.RH.Pareto.GramTransport.simple_iff_dyadic_extensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_dyadic_extensions

end RiemannResearch.RH.Pareto.GramTransport
