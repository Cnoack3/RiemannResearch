import RiemannResearch.Analysis.PrimeShiftTupleRecovery
import RiemannResearch.Analysis.PrimeShiftTupleBand
import RiemannResearch.Analysis.PrimeShiftGrid
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftOrdinateSpacing
import RiemannResearch.Analysis.PrimeShiftRigidity
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Strict reversible crossings, the rank increment and the GRH grid

Source: user-provided reversible tuple argument. The final equivalences
leave the existence of crossings on an unbounded set of windows open.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open Zeta23 PrimeWordSampling ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate
  FMZQuantitativeEndpoint OrdinateSpacing

open RiemannResearch.NumberTheory.GRHProgressions

def anchors (X : ℕ) := (Ioc X (2 * X)).filter fun p => p.Prime ∧ p % 6 = 5

def good (X k : ℕ) : Prop := 0 < k ∧ (k : ℝ) ≤ Real.sqrt X

def crossings (X k : ℕ) := (anchors X).filter fun p => 3 / 4 < mask (height X) k p

theorem residue {p : ℕ} (hp : 3 < p) (ht : Twin p) : p % 6 = 5 := by
  have hd (q : ℕ) (hq : q.Prime) (h : 3 < q) : q % 3 ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_iff_mod_eq_zero.mpr he) with hj|hj <;> omega
  have ho := ht.1.eq_two_or_odd
  have h1 := hd p ht.1 hp
  have h2 := hd (p + 2) ht.2 (by omega)
  have he : p % 6 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]
    exact ho.resolve_left (by omega)
  have hf : p % 6 % 3 ≠ 0 := by
    rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
  have hg : (p % 6 + 2) % 3 ≠ 0 := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6), ← Nat.add_mod]
    exact h2
  have hh : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by
    omega
  rcases hh with h|h|h|h|h|h
  · norm_num [h] at he
  · norm_num [h] at hg
  · norm_num [h] at he
  · norm_num [h] at hf
  · norm_num [h] at he
  · exact h

theorem anchors_eq {X : ℕ} (hx : 3 ≤ X) :
    (anchors X).filter Twin = (Ioc X (2 * X)).filter Twin := by
  ext p
  simp only [anchors, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2.1,residue (hx.trans_lt h.1.1) h.2⟩,h.2⟩⟩

theorem crossing_iff (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, good X k →
      ∀ p ∈ anchors X, (3 / 4 < mask (height X) k p ↔ Twin p) := by
  filter_upwards [uniform_mask rh (by norm_num : (0 : ℝ) < 1 / 64)]
    with X hX k hk p hp
  obtain ⟨hi,hp',hr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := abs_le.mp (hX p hi hr k hk.1 hk.2)
  obtain ⟨_,_,yes,no⟩ := score_range (by omega : 1 < p + 2)
  constructor
  · intro hc
    refine ⟨hp',?_⟩
    by_contra hn
    linarith [no hn]
  · intro ht
    linarith [yes ht.2]

theorem crossing_count (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, good X k → (crossings X k).card = increment X := by
  filter_upwards [crossing_iff rh, eventually_ge_atTop 3] with X hx hX k hk
  rw [crossings, filter_congr (hx k hk), anchors_eq hX, increment_count]
  rfl

theorem grid_crossing (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ k : ℕ, good X k → ((crossings X k).Nonempty ↔ hit A c X) := by
  obtain ⟨A,c,hA,hc,he⟩ := eventual_grid rh grh
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [he,crossing_count rh] with X hx hX k hk
  rw [← card_pos, hX k hk, hx]

def Cofinal : Prop := ∀ B : ℕ, ∃ X ≥ B, ∃ k : ℕ, good X k ∧ (crossings X k).Nonempty

theorem cofinal_iff (rh : RiemannHypothesis) :
    Cofinal ↔ ∀ N : ℕ, ∃ p > N, Twin p := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (crossing_count rh)
  constructor
  · intro he N
    obtain ⟨X,hX,k,hk,hc⟩ := he (max N L)
    have hu := card_pos.mpr hc
    rw [hL X ((le_max_right N L).trans hX) k hk, increment_count] at hu
    obtain ⟨p,hp⟩ := card_pos.mp hu
    obtain ⟨hi,ht⟩ := mem_filter.mp hp
    exact ⟨p,((le_max_left N L).trans hX).trans_lt (mem_Ioc.mp hi).1,ht⟩
  · intro he B
    obtain ⟨p,hp,ht⟩ := he (max B L)
    have h2 := ht.1.two_le
    have hk : good (p - 1) 1 := by
      refine ⟨by decide,?_⟩
      rw [Nat.cast_one, Real.le_sqrt (by norm_num) (by positivity), one_pow]
      exact_mod_cast (show 1 ≤ p - 1 by omega)
    refine ⟨p - 1,by omega,1,hk,card_pos.mp ?_⟩
    rw [hL (p - 1) (by omega) 1 hk, increment_count]
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ht⟩⟩

theorem cofinal_probe (rh : RiemannHypothesis) :
    Cofinal ↔ ∀ M : ℕ, ∃ j ≥ M, Real.exp (-8) ≤ probe (2 ^ j) := by
  rw [cofinal_iff rh, ← unbounded_iff, dyadic_iff]

end RiemannResearch.Analysis.PrimeShift.Reversible
