import RiemannResearch.Analysis.PrimeShiftSlopeTransfer
import RiemannResearch.Analysis.PrimeShiftBoundarySlope
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftTupleOccupancy
import RiemannResearch.Analysis.PrimeShiftTupleAbel
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftGrid
import RiemannResearch.Analysis.PrimorialParseval
import RiemannResearch.Analysis.PrimeShiftEnergyReadout
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Lean.Elab.Tactic.Omega

/-!
# Signed corrections for two arithmetic samples of the boundary slope

Source: user-provided inverse Mellin and Fourier question. Finite corrections
are retained even when the two samples eventually give identical bits.
-/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible
open TwinPowerTransfer PrimorialProjection
open RiemannResearch.NumberTheory.GRHProgressions

open Classical in
def flag (P : ℕ → Prop) (j : ℕ) : ℝ := if P j then 1 else 0

def flagSlope (P : ℕ → Prop) (s : ℝ) :=
  (abel (flag P) s - abel (flag P) (2*s)) / s

def bias (P : ℕ → Prop) := ∑' j, (square j - flag P j) * speed j

theorem flag_transfer (rh : RiemannHypothesis) {P : ℕ → Prop}
    (hp : ∀ᶠ j : ℕ in atTop, 0 < delta j ↔ P j) :
    Tendsto (fun s => slope s - flagSlope P s) (𝓝[>] (0 : ℝ)) (𝓝 (bias P)) := by
  apply signed_transfer
  · intro j
    unfold flag
    split <;> norm_num
  · apply Summable.of_norm_bounded_eventually (error_moment rh).norm
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hp] with j hj
    have he : flag P j = bit j := by
      by_cases h : 0 < delta j
      · simp [flag,bit,h,hj.mp h]
      · simp [flag,bit,h,mt hj.mpr h]
    simp only [slopeMoment,he,le_refl]

def correctedHit (Q : ℕ → ℕ) [∀ j, NeZero (Q j)] (j : ℕ) : Prop :=
  onePair (2 ^ j) / 2 < PrimorialProjection.corrected (2 ^ j) (Q j) (PrimorialProjection.band (2 ^ j))

theorem corrected_transfer (rh : RiemannHypothesis) (Q : ℕ → ℕ) [∀ j, NeZero (Q j)] :
    Tendsto (fun s => slope s - flagSlope (correctedHit Q) s)
      (𝓝[>] (0 : ℝ)) (𝓝 (bias (correctedHit Q))) := by
  apply flag_transfer rh
  obtain ⟨B,hB⟩ := eventually_atTop.mp band_hit_eventually
  filter_upwards [eventually_ge_atTop B] with j hj
  rw [delta,increment_count]
  exact (hB (2^j) (hj.trans Nat.lt_two_pow_self.le) (Q j)).symm

theorem grid_transfer (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      Tendsto (fun s => slope s - flagSlope (fun j => hit A c (2^j)) s)
        (𝓝[>] (0 : ℝ)) (𝓝 (bias (fun j => hit A c (2^j)))) := by
  obtain ⟨A,c,hA,hc,he⟩ := eventual_grid rh grh
  refine ⟨A,c,hA,hc,flag_transfer rh ?_⟩
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop B] with j hj
  exact hB _ (hj.trans Nat.lt_two_pow_self.le)

theorem slope_grid (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ (Tendsto slope (𝓝[>] (0 : ℝ)) atTop ↔
      ∀ M : ℕ, ∃ j ≥ M, hit A c (2 ^ j)) := by
  obtain ⟨A,c,hA,hc,he⟩ := energy_grid rh grh
  exact ⟨A,c,hA,hc,(slope_energy rh).trans he⟩

end RiemannResearch.Analysis.PrimeShift.Reversible
