import RiemannResearch.Analysis.PrimeShiftInfiniteWave
import RiemannResearch.Analysis.PrimeShiftEnergyDrop
import RiemannResearch.Analysis.PrimeShiftQuadraticMoment
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftTupleDyadic
import RiemannResearch.Analysis.PrimeShiftTupleInversion
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftGrid
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Lean.Elab.Tactic.Omega

/-!
# From a quadratic Mellin moment to a drop in Fourier energy

Source: user-provided reversible mask argument. The arithmetic step
requiring hits on unbounded blocks is kept separate.
-/
noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open RiemannResearch.NumberTheory.GRHProgressions

def passes (A : ℝ) (j : ℕ) : Prop :=
  let Y := edge (j + 1)
  3 / 4 * site Y (2 ^ j + 1) < readout A Y (Y ^ 2)

theorem block_iff {A : ℝ} {j : ℕ} (hj : 1 ≤ j) (h : Exact A (edge (j + 1))) :
    passes A j ↔ 0 < delta j := by
  have hn : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hu : 2 ^ j + 3 ≤ edge (j + 1) := by rw [edge,pow_succ']; omega
  unfold passes
  dsimp only
  rw [readout_eq h,quadratic_iff hn hu,delta,increment_count,card_pos]
  change _ ↔ ((Ioc (2 ^ j) (2 * 2 ^ j)).filter Twin).Nonempty
  rw [edge,pow_succ']
  constructor
  · rintro ⟨p,hp,ht,hu'⟩
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,by omega⟩,ht⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨hi,ht⟩ := mem_filter.mp hp
    obtain ⟨hl,hu'⟩ := mem_Ioc.mp hi
    exact ⟨p,hl,ht,by omega⟩

theorem moment_drop (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧
      (∀ᶠ j : ℕ in atTop, passes A j ↔ 1 / (4 * (2 : ℝ) ^ j) < mass j) ∧
      (∀ b : ℝ, b < 1 / 4 → ∀ᶠ j : ℕ in atTop,
        passes A j → b < dropEnergy (1 / (j : ℝ))) ∧
      ((∀ M : ℕ, ∃ j ≥ M, passes A j) ↔ Tendsto energy (𝓝[>] 0) atTop) := by
  obtain ⟨A,hA,he⟩ := actual_fourier rh
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  have hf : ∀ᶠ j : ℕ in atTop, passes A j ↔ 0 < delta j := by
    filter_upwards [eventually_ge_atTop B,eventually_ge_atTop 1] with j hb hj
    have hs : B ≤ edge (j + 1) :=
      (hb.trans (Nat.le_succ j)).trans (Nat.lt_two_pow_self.le.trans (Nat.le_add_right _ _))
    exact block_iff hj (hB _ hs)
  have hm : ∀ᶠ j : ℕ in atTop, passes A j ↔ 1 / (4 * (2 : ℝ) ^ j) < mass j := by
    filter_upwards [hf,dyadic_mass rh] with j hj hd
    exact hj.trans hd.2.symm
  refine ⟨A,hA,hm,?_,?_⟩
  · intro b hb
    filter_upwards [hf,occupied_lower rh hb] with j hj hd
    exact fun hp => hd (hj.mp hp)
  · rw [infinite_energy_iff rh,← fixed_pair_iff rh]
    obtain ⟨L,hL⟩ := eventually_atTop.mp hm
    constructor
    · intro h M
      obtain ⟨j,hj,hj'⟩ := h (max M L)
      exact ⟨j,(le_max_left M L).trans hj,(hL j ((le_max_right M L).trans hj)).mp hj'⟩
    · intro h M
      obtain ⟨j,hj,hj'⟩ := h (max M L)
      exact ⟨j,(le_max_left M L).trans hj,(hL j ((le_max_right M L).trans hj)).mpr hj'⟩

theorem energy_grid (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ (Tendsto energy (𝓝[>] 0) atTop ↔
      ∀ M : ℕ, ∃ j ≥ M, hit A c (2 ^ j)) := by
  obtain ⟨A,c,hA,hc,hg⟩ := grid_divergence rh grh
  exact ⟨A,c,hA,hc,(infinite_energy_iff rh).trans ((divergence_iff rh).symm.trans hg)⟩

end RiemannResearch.Analysis.PrimeShift.Reversible
