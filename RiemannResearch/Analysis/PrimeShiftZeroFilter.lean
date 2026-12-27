import RiemannResearch.Analysis.PrimeShiftCompression
import RiemannResearch.Analysis.PrimeShiftBlaschke
import RiemannResearch.Analysis.PrimeShiftRigidity
import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.PrimeShiftGrid
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftProgressions
import Lean.Elab.Tactic.Omega

/-!
# Actual zero waves and the zero-frequency filter

Source: user-provided inverse Mellin–Fourier rigidity question.
The results distinguish recovery under RH and the GRH grid bound from
the open nonvanishing of the filtered coefficient for arbitrarily large levels.
-/

noncomputable section
open Finset Filter Zeta23
namespace RiemannResearch.Analysis.PrimeShift
open RiemannResearch.NumberTheory.GRHProgressions

def filtered (A : ℝ) (X N k : ℕ) := zeroLag A X
    (fun p => weight p * ratio p ^ k * blade N (ratio p))

theorem Exact.filtered_eq {A : ℝ} {X : ℕ} (he : Exact A X) (N k : ℕ) :
    filtered A X N k = (mode X N k : ℂ) := he _

theorem shell_iff (X k : ℕ) : mode (2*X+2) X k ≠ 0 ↔ 0 < increment X := by
  rw [mode_iff, increment_count, card_pos]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨ht,hu⟩ := (mem_starts _ _).mp hp
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,by omega⟩,ht⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨hm,ht⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    exact ⟨p,(mem_starts _ _).mpr ⟨ht,by omega⟩,hl⟩

def observed (A : ℝ) (X : ℕ) : ℝ :=
  (X:ℝ)^2 * (filtered A X (level X) (X - order (level X))).re

theorem Exact.observed_eq {A : ℝ} {X : ℕ} (he : Exact A X) :
    observed A X = compressed X (level X) := by
  rw [observed, he.filtered_eq, Complex.ofReal_re]
  rfl

open scoped Topology in
theorem actual_zero_filter (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      (∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (filtered A (2*X+2) X k ≠ 0 ↔ hit A c X)) ∧
      Tendsto (fun X : ℕ => probe X - observed A X) atTop (𝓝 0) ∧
      ((∀ M : ℕ, ∃ j ≥ M, observed A (2^j) ≠ 0) ↔
        ∀ M : ℕ, ∃ j ≥ M, Real.exp (-8) ≤ probe (2^j)) := by
  obtain ⟨A,hA,he⟩ := actual_fourier rh
  obtain ⟨c,hc,hg⟩ := grh_squares grh
  obtain ⟨B,hB⟩ := eventually_atTop.1 he
  refine ⟨A,c,hA,hc,?_,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (max B 2)] with X hX
    have hx := hB (2*X+2) (by omega)
    intro k
    rw [hx.filtered_eq, Complex.ofReal_ne_zero, shell_iff]
    exact grid_one (by omega) hx
      (hg X 1 (by omega) (by omega) 1 (by norm_num)).2
  · apply (compressed_limit level (fun X => (level_spec X).1)).congr'
    filter_upwards [he] with X hX
    rw [hX.observed_eq]
  · rw [compressed_dyadic]
    constructor
    · intro h M
      obtain ⟨j,hj,hv⟩ := h (max B M)
      have hx := hB (2^j) (((le_max_left B M).trans hj).trans Nat.lt_two_pow_self.le)
      exact ⟨j,(le_max_right B M).trans hj, by rwa [← hx.observed_eq]⟩
    · intro h M
      obtain ⟨j,hj,hv⟩ := h (max B M)
      have hx := hB (2^j) (((le_max_left B M).trans hj).trans Nat.lt_two_pow_self.le)
      exact ⟨j,(le_max_right B M).trans hj, by rwa [hx.observed_eq]⟩

end RiemannResearch.Analysis.PrimeShift
