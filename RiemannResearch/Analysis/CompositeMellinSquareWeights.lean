import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.CompositeMellinSquarePacket
import RiemannResearch.Analysis.CompositeMellinSquare
import RiemannResearch.Analysis.CompositeMellinZero
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.TwinJointNeighbours
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weighted sampling of the width-zero packet

The identity is unconditional for normalized weights. The one-sided bound
requires control of the response on distinct square starts. See
CompositeMellinSquareHeight.md for a paper construction of such weights.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.CompositeMellinTransfer
open TwinJointGram SilentPrimeTrace ActualZeroOrdinate ZeroOrdinate

def squareWeightedTrace (X : ℕ) {T : ℝ} (w : Copies T → ℝ) : ℝ :=
  ((screened X 0).card : ℝ) - ∑ i, w i *
    Complex.normSq (packet (screened X 0) imbalance (copyOrdinate T i))

def squareResponse {T : ℝ} (w : Copies T → ℝ) (n m : ℕ) : ℝ :=
  ∑ i, w i * (ZeroOrdinate.phase (freq n - freq m) (copyOrdinate T i)).re

private theorem square_power_point {X : ℕ} (hx : 6 ≤ X) (t : ℝ) :
    Complex.normSq (packet (screened X 0) imbalance t) =
      ∑ n ∈ squareStarts X, ∑ m ∈ squareStarts X, (ZeroOrdinate.phase (freq n - freq m) t).re := by
  have h (z : ℂ) : Complex.normSq z = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [square_packet hx, h, star_sum, Finset.sum_mul_sum, Complex.re_sum]
  exact sum_congr rfl fun n _ => by simp only [Complex.re_sum, phase_sub]

theorem square_weighted_identity {X : ℕ} (hx : 6 ≤ X) {T : ℝ}
    (w : Copies T → ℝ) (hw : ∑ i, w i = 1) :
    ((twinSites X).card : ℝ) - squareWeightedTrace X w =
      ∑ n ∈ squareStarts X, ∑ m ∈ (squareStarts X).erase n, squareResponse w n m := by
  let S := squareStarts X
  have he : (∑ i, w i * Complex.normSq (packet (screened X 0) imbalance (copyOrdinate T i))) =
      ∑ n ∈ S, ∑ m ∈ S, squareResponse w n m := by
    simp only [square_power_point hx, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hd : (∑ n ∈ S, ∑ m ∈ S, squareResponse w n m) =
      (∑ n ∈ S, ∑ m ∈ S.erase n, squareResponse w n m) + (S.card : ℝ) := by
    calc
      _ = ∑ n ∈ S, ((∑ m ∈ S.erase n, squareResponse w n m) + 1) := by
        refine sum_congr rfl fun n hn => ?_
        have hh : squareResponse w n n = 1 := by simp [squareResponse, hw]
        rw [← hh, sum_erase_add _ _ hn]
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [squareWeightedTrace, he, hd, screened_zero_union hx,
    card_union_of_disjoint (squareStarts_disjoint X), Nat.cast_add]
  unfold S
  ring

/-- A one-sided transfer for any normalized weights satisfying the pair bounds. -/
theorem square_weighted_bound {X : ℕ} (hx : 6 ≤ X) {T : ℝ}
    (w : Copies T → ℝ) (hw : ∑ i, w i = 1) {ε : ℝ}
    (h : ∀ n ∈ squareStarts X, ∀ m ∈ squareStarts X, m ≠ n →
      0 ≤ squareResponse w n m ∧ squareResponse w n m ≤ ε) :
    0 ≤ ((twinSites X).card : ℝ) - squareWeightedTrace X w ∧
      ((twinSites X).card : ℝ) - squareWeightedTrace X w ≤
        ((squareStarts X).card : ℝ) * (((squareStarts X).card - 1 : ℕ) : ℝ) * ε := by
  rw [square_weighted_identity hx w hw]
  constructor
  · exact sum_nonneg fun n hn => sum_nonneg fun m hm =>
      (h n hn m (mem_erase.mp hm).2 (mem_erase.mp hm).1).1
  calc
    _ ≤ ∑ _n ∈ squareStarts X, (((squareStarts X).card - 1 : ℕ) : ℝ) * ε := by
      refine sum_le_sum fun n hn => ?_
      calc
        _ ≤ ∑ _m ∈ (squareStarts X).erase n, ε := sum_le_sum fun m hm =>
          (h n hn m (mem_erase.mp hm).2 (mem_erase.mp hm).1).2
        _ = _ := by rw [sum_const, card_erase_of_mem hn, nsmul_eq_mul]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end RiemannResearch.Analysis.CompositeMellinTransfer

run_cmd do
  for decl in [``RiemannResearch.Analysis.CompositeMellinTransfer.square_weighted_identity,
      ``RiemannResearch.Analysis.CompositeMellinTransfer.square_weighted_bound] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
