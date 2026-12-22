import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A signed test using two ordinary-prime Fejér sums on one mesh

See ORDINARY_PRIME_GRID.md for the paper derivations of the two
sampling limits. The limits remain explicit hypotheses of the transfer.
The two windows share centers, including the offset from the nearest zero.
-/

noncomputable section
open Filter Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.PrimeMultiplicity.TwoScale
open ActualZeroOrdinate CompanionEndpoint

def taper (H y : ℝ) := max 0 (min 1 (H + 1 - y))

def freq (n k : ℕ) : ℝ := 3 * (k : ℝ) / ((n : ℝ) + 1)

def sites (n : ℕ) (H : ℝ) :=
  Finset.range (⌈(H + 1) * ((n : ℝ) + 1) / 3⌉₊ + 1)

/-- The real part of 2 (exp(L z) - 1 - L z) / (L z)^2 with z = 1/2 + i y. -/
def pole (L y : ℝ) : ℝ :=
  let z : ℂ := ⟨1 / 2, y⟩
  (2 * (Complex.exp (L * z) - 1 - L * z) / (L * z) ^ 2).re

def test (L y : ℝ) : ℝ :=
  pole L y - (2 / L) *
    (∑ p ∈ (Finset.range (⌊Real.exp L⌋₊ + 1)).filter Nat.Prime,
      (1 - Real.log p / L) * (Real.log p / Real.sqrt p) * Real.cos (y * Real.log p)) -
    Real.sinc (L * y / 2) ^ 2 / 2

def square (H : ℝ) (n : ℕ) :=
  ∑ k ∈ sites n H, taper H (freq n k) * test ((n : ℝ) + 1) (freq n k) ^ 2

def mixed (H : ℝ) (n : ℕ) :=
  ∑ k ∈ sites n H, taper H (freq n k) * test ((n : ℝ) + 1) (freq n k) *
    test (((n : ℝ) + 1) / 2) (freq n k) ^ 2

def statistic (H : ℝ) (n : ℕ) := mixed H n - 23 / 20 * square H n

theorem signed_identity (H : ℝ) (n : ℕ) :
    statistic H n = ∑ k ∈ sites n H,
      taper H (freq n k) * test ((n : ℝ) + 1) (freq n k) *
        (test (((n : ℝ) + 1) / 2) (freq n k) ^ 2 -
          23 / 20 * test ((n : ℝ) + 1) (freq n k)) := by
  rw [statistic, mixed, square, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

def moment (j : ℕ) (H : ℝ) :=
  ∑ z ∈ cutoff (H + 1), taper H z.im * (zeroMult z : ℝ) ^ j

def loss (H : ℝ) := moment 3 H - moment 2 H

theorem loss_identity (H : ℝ) :
    loss H = ∑ z ∈ cutoff (H + 1), taper H z.im * (zeroMult z : ℝ) ^ 2 *
      ((zeroMult z : ℝ) - 1) := by
  rw [loss, moment, moment, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem loss_floor {H : ℝ} (ρ : NontrivialZero) (hp : 0 < ρ.val.im)
    (hh : ρ.val.im ≤ H) (hm : 2 ≤ zeroMult ρ.val) : 4 ≤ loss H := by
  have hρ : ρ.val ∈ cutoff (H + 1) := mem_cutoff.mpr ⟨ρ.property, hp, by linarith⟩
  rw [loss_identity]
  refine le_trans ?_ (Finset.single_le_sum (f := fun z : ℂ => taper H z.im *
    (zeroMult z : ℝ) ^ 2 * ((zeroMult z : ℝ) - 1)) (fun z hz => ?_) hρ)
  · have ht : taper H ρ.val.im = 1 := by
      rw [taper, min_eq_left (by linarith : 1 ≤ H + 1 - ρ.val.im), max_eq_right zero_le_one]
    rw [ht, one_mul]
    have hm' : (2 : ℝ) ≤ zeroMult ρ.val := by exact_mod_cast hm
    exact le_trans (by nlinarith : (4 : ℝ) ≤ (zeroMult ρ.val : ℝ) ^ 2)
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  · have hm' : (1 : ℝ) ≤ zeroMult z := by
      exact_mod_cast zetaSeam.one_le_mult z (mem_cutoff.mp hz).1
    exact mul_nonneg (mul_nonneg (le_max_left _ _) (sq_nonneg _)) (sub_nonneg.mpr hm')

structure Sampling : Prop where
  second : ∀ H : ℝ, 2 ≤ H → Tendsto (square H) atTop (𝓝 (4 * Real.pi / 9 * moment 2 H))
  third : ∀ H : ℝ, 2 ≤ H → Tendsto (mixed H) atTop (𝓝 (23 * Real.pi / 45 * moment 3 H))

theorem statistic_limit (hs : Sampling) {H : ℝ} (hh : 2 ≤ H) :
    Tendsto (statistic H) atTop (𝓝 (23 * Real.pi / 45 * loss H)) := by
  have h := (hs.third H hh).sub ((hs.second H hh).const_mul (23 / 20))
  rw [show 23 * Real.pi / 45 * loss H =
    23 * Real.pi / 45 * moment 3 H - (23 / 20) * (4 * Real.pi / 9 * moment 2 H) by
      unfold loss; ring]
  exact h

/-- One fixed margin suffices for every compact interval. -/
theorem signed_iff (hs : Sampling) {c : ℝ} (hc : 0 < c) (hu : c < 92 * Real.pi / 45) :
    (∀ H : ℝ, 2 ≤ H → ∃ᶠ n in atTop, statistic H n ≤ c) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro ha
    have one (ρ : NontrivialZero) (hp : 0 < ρ.val.im) : zeroMult ρ.val = 1 := by
      let H := max 2 ρ.val.im
      have hh : 2 ≤ H := le_max_left _ _
      have hneg : ¬ 2 ≤ zeroMult ρ.val := by
        intro hm
        have hlow := loss_floor ρ hp (le_max_right 2 ρ.val.im) hm
        have hlt : c < 23 * Real.pi / 45 * loss H := by
          have hp' := mul_le_mul_of_nonneg_left hlow Real.pi_pos.le
          change Real.pi * 4 ≤ Real.pi * loss H at hp'
          linarith
        obtain ⟨n, hn, hn'⟩ := ((ha H hh).and_eventually
          ((statistic_limit hs hh).eventually (lt_mem_nhds hlt))).exists
        exact hn.not_gt hn'
      have hpos := zetaSeam.one_le_mult ρ.val ρ.property
      omega
    intro z hz
    let ρ : NontrivialZero := ⟨z, hz⟩
    rcases (im_ne ρ).lt_or_gt with hn|hp
    · have hb := one (bar ρ) (by rw [bar_im]; linarith)
      rw [bar_mult] at hb
      exact hb
    exact one ρ hp
  intro h H hh
  have hz : loss H = 0 := by
    rw [loss_identity]
    exact Finset.sum_eq_zero fun z hmem => by simp [h z (mem_cutoff.mp hmem).1]
  have hl := statistic_limit hs hh
  rw [hz, mul_zero] at hl
  exact (hl.eventually (gt_mem_nhds hc)).frequently.mono fun _ hn => le_of_lt hn

end RiemannResearch.Analysis.PrimeMultiplicity.TwoScale
