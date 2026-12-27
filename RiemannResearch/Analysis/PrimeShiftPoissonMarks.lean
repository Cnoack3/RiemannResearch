import RiemannResearch.Analysis.ActualPrimeTorusFMZPoisson
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.FinitePrimeModeArithmetic
import RiemannResearch.Analysis.FinitePrimeModeCoefficients
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Dirichlet GRH in the prime-axis Poisson coefficients

Source: user-provided modular prime process question. The signed centered
Poisson density is the one already realized in ActualPrimeTorusFMZPoisson.
Fourier extraction and removal of the square root recover the Mangoldt
sequence. The GRH bound applies to sums on residue classes of these actual
coefficients. No independent sampling of nearby prime sites is used.
-/
noncomputable section
open Finset Zeta23
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeShift.PoissonMarks
open ActualPrimeTorusFMZ PrimeTorusHaar PrimePhaseTorus ActualZeroOrdinate
open PrimorialProjection PrimeWordSampling RiemannResearch.NumberTheory.GRHProgressions

def coordinate (n : ℕ) : ℂ :=
  haarIntegral (character (fun p : n.primeFactors => (n.factorization p : ℤ)) *
    primeDensity n.primeFactors)

theorem coordinate_eq {n : ℕ} (hn : 0 < n) :
    coordinate n = rationalFMZMain n 1 := by
  let k : ℕ → ℤ := fun p => n.factorization p
  have hp : ∀ p ∈ n.primeFactors, p.Prime :=
    fun p h => (Nat.mem_primeFactors.mp h).1
  have hu : primeNumerator n.primeFactors k = n := by
    simpa [primeNumerator,primeProduct,k] using
      (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd : primeDenominator n.primeFactors k = 1 := by
    simp [primeDenominator, primeProduct, k]
  exact (haarIntegral_character_primeDensity n.primeFactors k hp).trans (by rw [hu,hd])

def mass (n : ℕ) : ℝ :=
  if 1 < n then -(2 * Real.pi * Real.sqrt n) * (coordinate n).re else 0

theorem mass_eq (n : ℕ) : mass n = Λ n := by
  unfold mass
  split_ifs with hn
  · have hp : 0 < n := by omega
    rw [coordinate_eq hp, rationalFMZMain, if_pos hn,
      rationalLandauMain_eq_vonMangoldt_div_sqrt (by norm_num) hn]
    simp only [one_dvd, if_true, Nat.div_one, Nat.cast_one, div_one,
      Complex.neg_re, Complex.ofReal_re]
    have hs : 0 < Real.sqrt n := by positivity
    have hpi := Real.pi_pos
    field_simp
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> simp

theorem modular_grh (grh : Goldbach.GRH) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X q : ℕ) [NeZero q], 2 ≤ X → ∀ h : ℕ, h ≤ X →
      AP X q (fun n => mass (n+h)) (h : ZMod q) (progressionBudget c X q) := by
  simp_rw [mass_eq]
  exact shifted_AP_of_GRH grh

def mark (n : ℕ) := plateau (mass n / Real.log n)

theorem mark_prime {n : ℕ} (hn : 1 < n) :
    mark n = if n.Prime then 1 else 0 := by
  rw [mark, mass_eq]
  exact plateau_exact hn (by simp [score])

theorem mark_pair {n : ℕ} (hn : 1 < n) :
    mark n * mark (n+2) = if Twin n then 1 else 0 := by
  rw [mark_prime hn, mark_prime (by omega : 1 < n+2)]
  by_cases hp : n.Prime <;> simp [Twin,hp]

end RiemannResearch.Analysis.PrimeShift.PoissonMarks
