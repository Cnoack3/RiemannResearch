import RiemannResearch.Analysis.PrimeShiftTupleDyadic
import RiemannResearch.Analysis.PrimeShiftMomentOrder
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftMomentWitness
import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.PrimeShiftRigidity
import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.PrimeShiftGrid
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Lean.Elab.Tactic.Omega

/-!
# Inverse Mellin and Fourier tests for the cumulative pair mask

Source: user-provided reversible pair program. The exact lag-two wave
and its Mellin moments come from PrimeShiftFourier. The lower bound for
every cutoff in the last test remains an arithmetic obligation.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open Zeta23 RiemannResearch.NumberTheory.GRHProgressions

def readout (A : ℝ) (X k : ℕ) : ℝ :=
  (zeroLag A X (fun p => weight p * ratio p ^ k)).re

theorem readout_eq {A : ℝ} {X : ℕ} (h : Exact A X) (k : ℕ) :
    readout A X k = moment X k := by
  rw [readout, h.moment_read, mellin, Complex.ofReal_re]

theorem inverse_series {A : ℝ} {X : ℕ} (h : Exact A X) :
    HasSum (fun k : ℕ => 4 * ((k : ℝ) + 1) * readout A X (k + 1)) ((C X).rank : ℝ) := by
  simp_rw [readout,h.moment_read,Nat.cast_add,Nat.cast_one]
  simpa only [Nat.cast_add,Nat.cast_one] using rank_series X

theorem cumulative_inversion (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ J : ℕ in atTop,
      |cumulative J - (∑' k : ℕ, 4 * ((k : ℝ) + 1) * readout A (edge J) (k + 1)) -
        offset| ≤ (1 / 2 : ℝ) ^ (J + 1) := by
  obtain ⟨A,hA,he⟩ := actual_fourier rh
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  refine ⟨A,hA,?_⟩
  filter_upwards [offset_tail rh,eventually_ge_atTop B] with J hJ hb
  have hs : B ≤ edge J := hb.trans (Nat.lt_two_pow_self.le.trans (Nat.le_add_right _ _))
  rw [(inverse_series (hB _ hs)).tsum_eq]
  exact hJ

theorem readout_witness {N X k : ℕ} {A : ℝ} (he : Exact A X)
    (hc : ratio N ^ k / 2 < readout A X k) : ∃ p > N, Twin p ∧ p + 2 ≤ X := by
  rw [readout_eq he] at hc
  obtain ⟨p,hp,hn⟩ := moment_witness hc
  exact ⟨p,hn,(mem_starts _ _).mp hp⟩

theorem inverse_test (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧
      (∀ N : ℕ, ∀ᶠ X : ℕ in atTop,
        (ratio N ^ X / 2 < readout A X X ↔ ∃ p > N, Twin p)) ∧
      (Tendsto cumulative atTop atTop ↔
        ∀ N : ℕ, ∀ᶠ X : ℕ in atTop, ratio N ^ X / 2 < readout A X X) := by
  obtain ⟨A,hA,he⟩ := actual_fourier rh
  have hu (N : ℕ) : ∀ᶠ X : ℕ in atTop,
      (ratio N ^ X / 2 < readout A X X ↔ ∃ p > N, Twin p) := by
    by_cases ht : ∃ p > N, Twin p
    · obtain ⟨p,hn,hp⟩ := ht
      filter_upwards [he,witness_eventual hp hn] with X hX hx
      rw [readout_eq hX]
      exact iff_of_true hx ⟨p,hn,hp⟩
    · filter_upwards [he] with X hX
      exact iff_of_false (fun h => by
        obtain ⟨p,hp,ht',_⟩ := readout_witness hX h
        exact ht ⟨p,hp,ht'⟩) ht
  refine ⟨A,hA,hu,?_⟩
  rw [divergence_iff rh]
  constructor
  · exact fun h N => (hu N).mono fun _ hx => hx.mpr (h N)
  · intro h N
    obtain ⟨X,hX,hX'⟩ := ((hu N).and (h N)).exists
    exact hX.mp hX'

theorem probe_divergence (rh : RiemannHypothesis) :
    Tendsto cumulative atTop atTop ↔
      ∀ M : ℕ, ∃ j ≥ M, Real.exp (-8) ≤ probe (2 ^ j) := by
  rw [divergence_iff rh, ← unbounded_iff, dyadic_iff]

theorem grid_divergence (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ (Tendsto cumulative atTop atTop ↔
      ∀ M : ℕ, ∃ j ≥ M, hit A c (2 ^ j)) := by
  obtain ⟨A,c,hA,hc,hg⟩ := grid_iff rh grh
  exact ⟨A,c,hA,hc,(divergence_iff rh).trans (unbounded_iff.symm.trans hg)⟩

theorem uniform_certificate (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ N : ℕ,
      (ratio N ^ testOrder X / 2 < readout A X (testOrder X) ↔ ∃ p > N, Twin p ∧ p + 2 ≤ X) := by
  obtain ⟨A,hA,he⟩ := actual_fourier rh
  refine ⟨A,hA,?_⟩
  filter_upwards [he] with X hX N
  rw [readout_eq hX,single_order_iff]

theorem mask_certificate (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j : ℕ in atTop,
      (1 / (4 * (2 : ℝ) ^ j) < mass j ↔
        ratio (2 ^ j) ^ testOrder (edge (j + 1)) / 2 <
          readout A (edge (j + 1)) (testOrder (edge (j + 1)))) := by
  obtain ⟨A,hA,he⟩ := uniform_certificate rh
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  refine ⟨A,hA,?_⟩
  filter_upwards [dyadic_mass rh, eventually_ge_atTop B] with j hj hb
  have hs : B ≤ edge (j + 1) :=
    (hb.trans (Nat.le_succ j)).trans (Nat.lt_two_pow_self.le.trans (Nat.le_add_right _ _))
  rw [hj.2, hB _ hs, increment_count, card_pos]
  change ((Ioc (2 ^ j) (2 * 2 ^ j)).filter Twin).Nonempty ↔ _
  rw [edge,pow_succ']
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hi,ht⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact ⟨p,hl,ht,by omega⟩
  · rintro ⟨p,hp,ht,hu⟩
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,by omega⟩,ht⟩⟩

end RiemannResearch.Analysis.PrimeShift.Reversible
