import RiemannResearch.Analysis.PrimePhaseWalkComposition
import RiemannResearch.Analysis.PrimePhaseWalkKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Switch mass and the variational limit of finite prime polymers

The parity spacing in the arithmetic kernel must be retained in passing
from a sum of paths to a maximum. The exact defect is a log switch mass.
Lower bounds can use a whole near-maximizing tube. Upper bounds can use a
different localizing set. The limiting statement is a deterministic
criterion and does not assert localization or stochastic convergence.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.Polymer
open PrimeTorusHaar ActualPrimeTorusFMZ PrimeOrbitCosine TensorFejer

variable {m : ℕ} {P : Finset ℕ} {h : Fin (m + 1)} (e : Bridge m)

/-- Conditional mass of a switch, at the actual temperature of the walk. -/
def switchMass (hi : e.i < h) (hj : h < e.j) (p : Cells m ↪ P) (b c : ℝ)
    (x : Torus P) (a : ↥(switches e h)) :=
  2 / Real.sqrt m * (kernel p b c (leftBridge e hi hj a) x *
    kernel p b c (rightBridge e hi hj a) x) / kernel p b c e x

theorem switchMass_sum (hi : e.i < h) (hj : h < e.j) (p : Cells m ↪ P) (b c : ℝ)
    (x : Torus P) : ∑ a, switchMass e hi hj p b c x a = 1 := by
  have hm : 0 < m := by omega
  simp only [switchMass, ← Finset.sum_div, ← Finset.mul_sum]
  rw [← kernel_composition e hi hj, div_self (kernel_pos hm p b c e x).ne']

theorem log_switch_identity (hi : e.i < h) (hj : h < e.j) (p : Cells m ↪ P)
    (b c : ℝ) (x : Torus P) (a : ↥(switches e h)) :
    Real.log (kernel p b c e x) =
      Real.log (kernel p b c (leftBridge e hi hj a) x) +
      Real.log (kernel p b c (rightBridge e hi hj a) x) +
      Real.log (2 / Real.sqrt m) - Real.log (switchMass e hi hj p b c x a) := by
  have hm : 0 < m := by omega
  have hl := kernel_pos hm p b c (leftBridge e hi hj a) x
  have hr := kernel_pos hm p b c (rightBridge e hi hj a) x
  have ht := kernel_pos hm p b c e x
  rw [switchMass, Real.log_div (by positivity) ht.ne',
    Real.log_mul (by positivity) (mul_pos hl hr).ne', Real.log_mul hl.ne' hr.ne']
  ring

/-- No finite switch density can be dropped, even at very fine mesh.
This bound uses the log of the total mesh length of the selected tube. -/
theorem kernel_tube (hi : e.i < h) (hj : h < e.j) (p : Cells m ↪ P)
    (b c : ℝ) (x : Torus P) (S : Finset ↥(switches e h)) (hs : S.Nonempty)
    {L : ℝ} (hL : ∀ a ∈ S,
      L ≤ Real.log (kernel p b c (leftBridge e hi hj a) x) +
        Real.log (kernel p b c (rightBridge e hi hj a) x)) :
    L + Real.log (2 / Real.sqrt m * S.card) ≤ Real.log (kernel p b c e x) := by
  have hm : 0 < m := by omega
  have hw : 0 < 2 / Real.sqrt (m : ℝ) := by positivity
  have hpos : 0 < 2 / Real.sqrt m * (S.card : ℝ) :=
    mul_pos hw (Nat.cast_pos.mpr (Finset.card_pos.mpr hs))
  let f := fun a => kernel p b c (leftBridge e hi hj a) x *
    kernel p b c (rightBridge e hi hj a) x
  have hf (a) : 0 < f a := mul_pos (kernel_pos hm _ _ _ _ _) (kernel_pos hm _ _ _ _ _)
  have he : (2 / Real.sqrt m * S.card) * Real.exp L ≤ kernel p b c e x := by
    rw [kernel_composition e hi hj, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (f := f)
        (fun a _ _ => (hf a).le))) hw.le
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have hl := Real.exp_le_exp.mpr (hL a ha)
    rw [Real.exp_add, Real.exp_log (kernel_pos hm _ _ _ _ _),
      Real.exp_log (kernel_pos hm _ _ _ _ _)] at hl
    exact hl
  have hh := Real.log_le_log (mul_pos hpos (Real.exp_pos L)) he
  rw [Real.log_mul hpos.ne' (Real.exp_pos L).ne', Real.log_exp, add_comm] at hh
  exact hh

/-- Localize the upper bound on any set carrying at least fraction θ of the
bridge mass. In particular, the total number of switches need not be small. -/
theorem kernel_local_upper (hi : e.i < h) (hj : h < e.j) (p : Cells m ↪ P)
    (b c : ℝ) (x : Torus P) (S : Finset ↥(switches e h)) {M θ : ℝ} (hθ : 0 < θ)
    (ht : θ ≤ ∑ a ∈ S, switchMass e hi hj p b c x a)
    (hM : ∀ a ∈ S, Real.log (kernel p b c (leftBridge e hi hj a) x) +
        Real.log (kernel p b c (rightBridge e hi hj a) x) ≤ M) :
    Real.log (kernel p b c e x) ≤ M + Real.log (2 / Real.sqrt m * S.card / θ) := by
  have hm : 0 < m := by omega
  have hk := kernel_pos hm p b c e x
  simp only [switchMass, ← Finset.sum_div] at ht
  have hu : kernel p b c e x ≤ Real.exp M * (2 / Real.sqrt m * S.card / θ) := by
    rw [← mul_div_assoc, le_div_iff₀ hθ, mul_comm]
    refine ((le_div_iff₀ hk).mp ht).trans ?_
    calc
      _ ≤ ∑ _a ∈ S, 2 / Real.sqrt m * Real.exp M := by
        apply Finset.sum_le_sum
        intro a ha
        have hl := Real.exp_le_exp.mpr (hM a ha)
        rw [Real.exp_add, Real.exp_log (kernel_pos hm _ _ _ _ _),
          Real.exp_log (kernel_pos hm _ _ _ _ _)] at hl
        exact mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hp := pos_of_mul_pos_right (hk.trans_le hu) (Real.exp_pos M).le
  have he := Real.log_le_log hk hu
  rwa [Real.log_mul (Real.exp_pos M).ne' hp.ne',Real.log_exp] at he

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.switchMass_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms switchMass_sum
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.log_switch_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_switch_identity
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.kernel_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_tube

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.switchMass_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms switchMass_sum
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.log_switch_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_switch_identity
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.kernel_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_tube
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.kernel_local_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_local_upper

end RiemannResearch.Analysis.PrimePhasePassage.Polymer
