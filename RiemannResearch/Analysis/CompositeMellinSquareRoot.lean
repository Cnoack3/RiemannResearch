import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.CompositeMellinSquareSample
import RiemannResearch.Analysis.CompositeMellinSquarePacket
import RiemannResearch.Analysis.CompositeMellinSquare
import RiemannResearch.Analysis.CompositeMellinZero
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Recovering the count by a square root at low height

At low heights the one-sign packet is nearly coherent. The square root of the
mean power, computed from the original width-zero trace, estimates the number
of exceptional starts from below. The cutoff counts every occurrence.
-/

noncomputable section
open Finset Filter Zeta23

namespace RiemannResearch.Analysis.CompositeMellinTransfer
open TwinJointGram SilentPrimeTrace ActualZeroOrdinate

private theorem root_mean_bounds {T a b : ℝ} (hn : 0 < Ncount 0 T) (hb : 0 ≤ b)
    (f : Copies T → ℂ) (h : ∀ i, a ≤ ‖f i‖ ∧ ‖f i‖ ≤ b) :
    a ≤ Real.sqrt ((∑ i, Complex.normSq (f i)) / (Ncount 0 T : ℝ)) ∧
    Real.sqrt ((∑ i, Complex.normSq (f i)) / (Ncount 0 T : ℝ)) ≤ b := by
  have hN : (0 : ℝ) < Ncount 0 T := by exact_mod_cast hn
  have hc (c : ℝ) : ∑ _i : Copies T, c = c * (Ncount 0 T : ℝ) := by
    rw [sum_const, card_univ, card_copies, nsmul_eq_mul, mul_comm]
  constructor
  · rcases le_total a 0 with ha | ha
    · exact ha.trans (Real.sqrt_nonneg _)
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hN, ← hc]
    refine sum_le_sum fun i _ => ?_
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ ha (h i).1 2
  · rw [Real.sqrt_le_left hb, div_le_iff₀ hN, ← hc]
    refine sum_le_sum fun i _ => ?_
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i).2 2

/-- A nonlinear readout of the original screened trace. -/
def squareRootMass (X : ℕ) (T : ℝ) : ℝ :=
  Real.sqrt (((screened X 0).card : ℝ) - screenedTrace X 0 T)

/-- The square root underestimates the number of exceptional starts.
The argument uses all copies and needs no assumption on real parts. -/
theorem square_root_loss {X : ℕ} (hx : 6 ≤ X) {T : ℝ} (hn : 0 < Ncount 0 T) :
    0 ≤ ((squareStarts X).card : ℝ) - squareRootMass X T ∧
    ((squareStarts X).card : ℝ) - squareRootMass X T ≤
      2 * T ^ 2 * (squareStarts X).card / (X : ℝ) ^ 2 := by
  let K : ℝ := (squareStarts X).card
  let D : ℝ := 2 * T ^ 2 * K / (X : ℝ) ^ 2
  let f := fun i : Copies T => packet (screened X 0) imbalance (copyOrdinate T i)
  have h (i : Copies T) : K - D ≤ ‖f i‖ ∧ ‖f i‖ ≤ K := by
    have hi : 0 < copyOrdinate T i ∧ copyOrdinate T i ≤ T := (mem_cutoff.mp i.1.2).2
    have hl : K - (f i).re ≤ D := by
      refine (square_sample_bound hx (copyOrdinate T i)).2.trans ?_
      obtain ⟨hp, hu⟩ := hi
      unfold D K
      gcongr
    refine ⟨le_trans (by linarith only [hl]) (Complex.re_le_norm (f i)), ?_⟩
    unfold f
    rw [square_packet hx]
    refine (_root_.norm_sum_le _ _).trans ?_
    simp only [ZeroOrdinate.phase_norm, sum_const, nsmul_eq_mul, mul_one, K, le_refl]
  have hroot : squareRootMass X T =
      Real.sqrt ((∑ i, Complex.normSq (f i)) / (Ncount 0 T : ℝ)) := by
    simp only [squareRootMass, screenedTrace, sub_sub_cancel, powerSum, f]
  have hb : 0 ≤ K := Nat.cast_nonneg _
  have hh : K - D ≤ squareRootMass X T ∧ squareRootMass X T ≤ K := by
    rw [hroot]
    exact root_mean_bounds hn hb f h
  exact ⟨sub_nonneg.mpr hh.2, sub_le_comm.mp hh.1⟩

/-- Recover the integer count from the same mean power by taking a ceiling.
The condition uses only X and the cutoff. -/
theorem square_root_readout {X : ℕ} (hx : 6 ≤ X) {T : ℝ}
    (hn : 0 < Ncount 0 T) (ht : 2 * T ^ 2 < X) :
    (screened X 0).card - ⌈squareRootMass X T⌉₊ = (twinSites X).card := by
  obtain ⟨hl, hu⟩ := square_root_loss hx hn
  rw [square_ceil_of_loss hl (hu.trans_lt (square_sample_small hx ht)),
    screened_zero_union hx, card_union_of_disjoint (squareStarts_disjoint X),
    Nat.add_sub_cancel]

/-- A fixed cutoff containing at least one actual occurrence suffices. -/
theorem square_root_fixed {T : ℝ} (hn : 0 < Ncount 0 T) :
    ∀ᶠ X : ℕ in atTop,
      (screened X 0).card - ⌈squareRootMass X T⌉₊ = (twinSites X).card := by
  filter_upwards [eventually_ge_atTop 6, eventually_gt_atTop ⌈2 * T ^ 2⌉₊] with X hx ht
  exact square_root_readout hx hn ((Nat.le_ceil _).trans_lt (by exact_mod_cast ht))

/-- Exact recovery translates the crossing question to a fixed cutoff.
This equivalence supplies no positive lower bound on the recovered count. -/
theorem square_root_cofinal_iff {T : ℝ} (hn : 0 < Ncount 0 T) :
    (∃ᶠ X : ℕ in atTop, ⌈squareRootMass X T⌉₊ < (screened X 0).card) ↔
      CalibratedTwins.Twins := by
  rw [← cofinal_iff_twins (fun _ => 0)]
  apply frequently_congr
  filter_upwards [square_root_fixed hn, eventually_ge_atTop 6] with X he hx
  rw [half_iff (by omega : 1 < X), ← he]
  omega

end RiemannResearch.Analysis.CompositeMellinTransfer

run_cmd do
  for decl in [``RiemannResearch.Analysis.CompositeMellinTransfer.square_root_loss,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_root_readout,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_root_fixed,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_root_cofinal_iff] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
