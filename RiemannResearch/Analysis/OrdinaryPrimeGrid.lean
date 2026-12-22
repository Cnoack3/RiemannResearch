import RiemannResearch.Analysis.PrimeGridMass
import RiemannResearch.Analysis.PrimeGaussianExcess
import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ordinary-prime grid with explicit transfer error

Source: PRIME_MULTIPLICITY.md, Sections 3 and 4. The compensating integral
is written in closed form on each exponential before divided differences.
The estimate from partial summation and the gamma integral is an explicit
hypothesis here. It is separate from the open upper bound.
-/
noncomputable section
open Filter Zeta23
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.PrimeMultiplicity
open CompanionEndpoint

def difference (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, a => F a
  | n + 1, a =>
    ((width (n + 1)) ^ 2 * difference F n a - a ^ 2 * difference F n (width (n + 1))) /
      ((width (n + 1)) ^ 2 - a ^ 2)

def primesTo (n : ℕ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (4 * (n : ℝ))⌋₊ + 1)).filter Nat.Prime

/-- Twice the positive-pole integral minus the ordinary-prime sum at width a. -/
def baseTest (n : ℕ) (y a : ℝ) : ℝ :=
  a * (a - 1 / 2) / ((a - 1 / 2) ^ 2 + y ^ 2) -
    ∑ p ∈ primesTo n, (Real.log p / Real.sqrt p) *
      (a * Real.exp (-a * Real.log p)) * Real.cos (y * Real.log p)

/-- The corrected statistic D_n(y) - J_n(y)/2. No powers p^j with j ≥ 2 are sampled. -/
def ordinary (n : ℕ) (y : ℝ) : ℝ :=
  difference (baseTest n y) n 1 - window n y * kernel 1 y / 2

def OrdinaryTransfer : Prop :=
  ∀ H : ℝ, 2 ≤ H → ∀ᶠ n : ℕ in atTop, GridError ordinary n H (1 / 64)

theorem ordinary_count (rh : RiemannHypothesis) (ht : OrdinaryTransfer)
    {H : ℝ} (hh : 2 ≤ H) :
    ∀ᶠ n : ℕ in atTop, ((exceptions ordinary n H).card : ℝ) * 95 ≤
      4224 * prime (H + 1) 0 := by
  filter_upwards [ht H hh, eventually_ge_atTop 1] with n he hn
  linarith [exceptions_bound rh (by linarith : 0 ≤ H) hn he]

def OftenUpper (G : ℕ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ H : ℝ, 2 ≤ H → ∃ᶠ n : ℕ in atTop, ∀ k ∈ nodes n H, G n (node n k) ≤ c

theorem simple_of_grid (rh : RiemannHypothesis) {G : ℕ → ℝ → ℝ}
    (ht : ∀ H : ℝ, 2 ≤ H → ∀ᶠ n : ℕ in atTop, GridError G n H (1 / 64))
    {c : ℝ} (hc : c < 97 / 64) (hu : OftenUpper G c) :
    ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  have h (ρ : NontrivialZero) (hp : 0 ≤ ρ.val.im) : zeroMult ρ.val = 1 := by
    let H := max 2 ρ.val.im
    have hh : 2 ≤ H := le_max_left _ _
    obtain ⟨n, hn, he⟩ := ((hu H hh).and_eventually (ht H hh)).exists
    have hm : ¬ 2 ≤ zeroMult ρ.val := by
      intro hm
      obtain ⟨k, hk, hv⟩ := repeated_hit rh he ρ hp (le_max_right _ _) hm
      exact hc.not_ge (hv.trans (hn k hk))
    have hm' := zetaSeam.one_le_mult ρ.val ρ.property
    omega
  intro z hz
  let ρ : NontrivialZero := ⟨z, hz⟩
  rcases le_total 0 ρ.val.im with hp|hn
  · exact h ρ hp
  have hb := h (bar ρ) (by rw [bar_im]; linarith)
  rw [bar_mult] at hb
  exact hb

theorem ordinary_energy (rh : RiemannHypothesis) (ht : OrdinaryTransfer)
    (hu : OftenUpper ordinary (3 / 2)) : energy = 0 :=
  le_antisymm ((energy_iff rh).mpr (simple_of_grid rh ht (by norm_num) hu)) energy_nonneg

/-- Total excess over the unit level. A single repeated zero has a fixed
minimum cost, independent of the number of sampled nodes. -/
def overOne (G : ℕ → ℝ → ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  ∑ k ∈ nodes n H, max 0 (G n (node n k) - 1)

theorem overOne_bound (rh : RiemannHypothesis) {G : ℕ → ℝ → ℝ} {n : ℕ} {H : ℝ}
    (hh : 0 ≤ H) (hn : 1 ≤ n) (he : GridError G n H (1 / 64)) :
    overOne G n H ≤ 66 * prime (H + 1) 0 := by
  refine le_trans ?_ (grid_mass rh hh hn)
  refine Finset.sum_le_sum fun k hk => max_le (row_nonneg rh n _) ?_
  linarith [(abs_le.mp (he k hk)).2]

theorem simple_of_overOne (rh : RiemannHypothesis) (ht : OrdinaryTransfer)
    (hu : ∀ H : ℝ, 2 ≤ H → ∃ᶠ n : ℕ in atTop, overOne ordinary n H ≤ 1 / 2) :
    ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  refine simple_of_grid rh (G := ordinary) ht (c := 3 / 2) (by norm_num) ?_
  intro H hh
  refine (hu H hh).mono fun n hn k hk => ?_
  have h : max 0 (ordinary n (node n k) - 1) ≤ overOne ordinary n H :=
    Finset.single_le_sum (f := fun j => max 0 (ordinary n (node n j) - 1))
      (fun _ _ => le_max_left _ _) hk
  linarith [le_max_right 0 (ordinary n (node n k) - 1)]

/-- info: 'RiemannResearch.Analysis.PrimeMultiplicity.ordinary_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinary_energy

/-- info: 'RiemannResearch.Analysis.PrimeMultiplicity.ordinary_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordinary_count

end RiemannResearch.Analysis.PrimeMultiplicity
