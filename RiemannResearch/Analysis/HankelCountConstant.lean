import RiemannResearch.Analysis.HankelPacking
import RiemannResearch.Analysis.HankelWindow
import RiemannResearch.Analysis.HankelDistinctCount
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The strict constant for the Hankel count

Source: user-provided question. The conventional normalization is the one
in Carneiro, Chandee and Milinovich, arXiv:1309.1526, equation (1), taking
right limits to match the upper-inclusive count. The absolute argument
normalization is an explicit input. The exact centered variant needs none.
-/

noncomputable section
open Zeta23 LiCriterion Filter
open scoped Topology
namespace RiemannResearch.Analysis.HankelWindow
open ActualZeroDiscrepancy ActualZeroOrdinate

def mainCount (T : ℝ) := T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1)

/-- Use the extended reals, since the centered distinct count may
diverge to minus infinity when the excess is unbounded. -/
def upperConstant (S : ℝ → ℝ) : EReal :=
  limsup (fun T : ℝ => (((Ndist 0 T : ℝ) - mainCount T - S T : ℝ) : EReal)) atTop

def classicalNormalization (S : ℝ → ℝ) : Prop :=
  Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) - mainCount T - S T) atTop (𝓝 (7/8))

/-- A rank loss at just one height obstructs the strict limit forever. -/
theorem upper_le_at (rh : RiemannHypothesis) {S : ℝ → ℝ}
    (hS : classicalNormalization S) {A : ℝ} (hA : 0 ≤ A) :
    upperConstant S ≤ ((7/8 - excess moment A : ℝ) : EReal) := by
  unfold classicalNormalization at hS
  have ht := (EReal.tendsto_coe.mpr (hS.sub_const (excess moment A))).limsup_eq
  rw [← ht]
  unfold upperConstant
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop A] with T hT
  apply EReal.coe_le_coe_iff.mpr
  have h := excess_mono rh hA hT
  have ht0 := hA.trans hT
  change excess moment A ≤ localMoment moment T 0 - (distinct moment T : ℝ) at h
  rw [mass_eq rh ht0, distinct_eq rh ht0] at h
  linarith

theorem upper_simple (rh : RiemannHypothesis) {S : ℝ → ℝ}
    (hS : classicalNormalization S) (hs : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) :
    upperConstant S = ((7/8 : ℝ) : EReal) := by
  unfold classicalNormalization at hS
  rw [← (EReal.tendsto_coe.mpr hS).limsup_eq]
  apply limsup_congr
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have h := excess_eq rh hT
  rw [Finset.sum_eq_zero (fun z hz => by simp [hs z (mem_cutoff.mp hz).1]),
    excess, mass_eq rh hT, distinct_eq rh hT] at h
  rw [sub_eq_zero.mp h]

theorem strict_iff_simple (rh : RiemannHypothesis) {S : ℝ → ℝ}
    (hS : classicalNormalization S) :
    ((-1/8 : ℝ) : EReal) < upperConstant S ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro h
    apply (simple_iff rh).mpr
    intro A
    have h0 : 0 ≤ max A 0 := le_max_right _ _
    refine ⟨max A 0,le_max_left _ _,h0,?_⟩
    have hh := EReal.coe_lt_coe_iff.mp (h.trans_le (upper_le_at rh hS h0))
    linarith
  · intro h
    rw [upper_simple rh hS h, EReal.coe_lt_coe_iff]
    norm_num

/-- The arithmetic hypothesis uses only the original finite moments.
The classical normalization is required only for translating to S. -/
theorem strict_iff_packing (rh : RiemannHypothesis) {S : ℝ → ℝ}
    (hS : classicalNormalization S) :
    ((-1/8 : ℝ) : EReal) < upperConstant S ↔ coversFirstMoment moment :=
  (strict_iff_simple rh hS).trans (covers_iff_simple rh).symm

/-- Exact smooth centering, with the constant 7/8 restored. -/
def exactRemainder (T : ℝ) :=
  discrepancy T + (smoothCount T - mainCount T - 7/8)

theorem exact_strict_iff_packing (rh : RiemannHypothesis) :
    ((-1/8 : ℝ) : EReal) < upperConstant exactRemainder ↔ coversFirstMoment moment := by
  apply strict_iff_packing rh
  unfold classicalNormalization
  have he : (fun T : ℝ => (Ncount 0 T : ℝ) - mainCount T - exactRemainder T) =
      fun _ => (7/8 : ℝ) := by
    funext T
    unfold exactRemainder discrepancy
    ring
  rw [he]
  exact tendsto_const_nhds


/-- info: 'RiemannResearch.Analysis.HankelWindow.upper_le_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_le_at

/-- info: 'RiemannResearch.Analysis.HankelWindow.strict_iff_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_iff_packing

/-- info: 'RiemannResearch.Analysis.HankelWindow.exact_strict_iff_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_strict_iff_packing

end RiemannResearch.Analysis.HankelWindow
