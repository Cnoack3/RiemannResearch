import RiemannResearch.Analysis.DistinctProbeProducts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import RiemannResearch.Analysis.MellinSampleRigidity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Arithmetic reading on the last page of UnitLimit_Two_Prime_Rigidity

Width one. Both orders of each pair occur. The definitions use the actual sine
law and the finite arithmetic sums of the paper. The finite sieve identity
below is independent of any limiting estimate.
-/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace RiemannResearch.Analysis.UnitProbe.TwoPrime

/-- Fourier sum of the given rational centers. -/
def centerSum (s : Finset Center) (u : ℝ) : ℂ :=
  ∑ q ∈ s, Complex.exp (((-2 * Real.pi * loc q * u : ℝ) : ℂ) * Complex.I)

def logIndex (T : ℝ) (n : ℕ) : ℝ := Real.log (n : ℝ) / Real.log T

/-- Coefficient of z^j in the exponential in (5), with probe strength τ.
A function f lists the ordered positive exponents f(i)+1 in the kth power.
The unique empty list contributes one when j=0. -/
def localD (s : Finset Center) (τ u : ℝ) (j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (j + 1),
    (∑ f : (Fin k → Fin (j + 1)),
      if (∑ i : Fin k, ((f i).val + 1)) = j then
        ∏ i : Fin k, (((τ * u : ℝ) : ℂ) *
          centerSum s ((((f i).val : ℝ) + 1) * u))
      else (0 : ℂ)) / (Nat.factorial k : ℂ)

/-- The multiplicative coefficient with the Euler factors at 2 and 3 removed. -/
def dirichletD (s : Finset Center) (T τ : ℝ) (n : ℕ) : ℂ :=
  if Nat.Coprime n 6 then
    ∏ p ∈ n.primeFactors, localD s τ (logIndex T p) (n.factorization p)
  else 0

def cutoffA (T : ℝ) : ℝ := Real.log (Real.log T) / Real.pi

def cutoffV (T : ℝ) : ℝ :=
  cutoffA T + 1 + 2 * Real.sqrt (cutoffA T + 1)

/-- W on page 7, using the density of N(0,1/(2 log T)) for T > 1. -/
def gaussianWindow (T u : ℝ) : ℝ :=
  ∫ v in Set.Icc (0 : ℝ) 1,
    ∫ z in Set.Ici (u - cutoffA T - v),
      Real.sqrt (Real.log T / Real.pi) * Real.exp (-(Real.log T) * z ^ 2)

def productIndices (T : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊T ^ (cutoffV T)⌋₊

def dirichletWeight (s : Finset Center) (T τ : ℝ) (n : ℕ) : ℂ :=
  let u := logIndex T n
  let scale := Real.exp (-(s.card : ℝ) * τ / 2) / Real.sqrt (n : ℝ) *
    Real.exp (-2 * Real.pi * u) * gaussianWindow T u
  (scale : ℂ) * dirichletD s T τ n

def heightKernel (v : ℝ) : ℂ :=
  ∫ x in Set.Icc (1 : ℝ) 2, Complex.exp (((-x * v : ℝ) : ℂ) * Complex.I)

/-- Real part of a single ordered pair in the smoothed sum on page 7. -/
def pairTerm (s : Finset Center) (T τ : ℝ) (a b : ℕ) : ℝ :=
  let v := T * Real.log ((a : ℝ) / (b : ℝ))
  if a ≠ b ∧ |v| ≤ (Real.log T) ^ 2 then
    (dirichletWeight s T τ a * conj (dirichletWeight s T τ b) *
      heightKernel v).re * Real.exp (-(v ^ 2) / (2 * (Real.log T) ^ 2))
  else 0

open Classical in
def pairSum (s : Finset Center) (T τ : ℝ) (P : ℕ → ℕ → Prop) : ℝ :=
  ∑ a ∈ productIndices T, ∑ b ∈ productIndices T,
    if P a b then pairTerm s T τ a b else 0

/-- The unrestricted ordered pair sum minus both congruence sums, with
their intersection added back. No truncating subtraction of naturals occurs. -/
theorem pairSum_sieve (s : Finset Center) (T τ : ℝ) (q r : ℕ) :
    pairSum s T τ (fun a b => a % q ≠ b % q ∧ a % r ≠ b % r) =
    pairSum s T τ (fun _ _ => True) -
    pairSum s T τ (fun a b => a % q = b % q) -
    pairSum s T τ (fun a b => a % r = b % r) +
    pairSum s T τ (fun a b => a % q = b % q ∧ a % r = b % r) := by
  classical
  unfold pairSum
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hq : a % q = b % q <;> by_cases hr : a % r = b % r <;>
    simp [hq, hr]

/-- Mellin moment of the ordinary sine reading. -/
def sineMoment (s : Finset Center) (τ : ℝ) : ℝ :=
  ∫ x : unitInterval, (x : ℝ) ^ τ ∂(MellinSampling.target s : Measure unitInterval)

/-- The signed correction on page 10. -/
def diagonalGap (s : Finset Center) (τ : ℝ) : ℝ :=
  Real.exp (-(s.card : ℝ) * τ + τ ^ 2 *
    (∫ u in Set.Ioi (0 : ℝ),
      u * ‖centerSum s u‖ ^ 2 * Real.exp (-4 * Real.pi * u))) - sineMoment s τ

def binomialOrder (R : ℝ) : ℕ := ⌈8 * R⌉₊

def blockDegree (s : Finset Center) (R : ℝ) : ℕ :=
  ⌈8 * (s.card : ℝ) * R * (binomialOrder R : ℝ)⌉₊

def smallPower (s : Finset Center) (R : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / ((s.card : ℝ) * (blockDegree s R : ℝ))

/-- Real part of exp(i γ log(3/2)) binom(i γ,j) 16^(-j). -/
def binomialReal (γ : ℝ) (j : ℕ) : ℝ :=
  let z := Complex.I * (γ : ℂ)
  (Complex.exp (z * (Real.log (3 / 2) : ℂ)) *
    (∏ i ∈ Finset.range j, (z - (i : ℂ))) /
    ((Nat.factorial j : ℂ) * (16 : ℂ) ^ j)).re

/-- Two successive coefficient sequences for T_j(2y-1), starting with
1 and 2y-1, using T_{j+2}=(4y-2)T_{j+1}-T_j in the shifted variable. -/
def shiftedPair : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun k => if k = 0 then 1 else 0,
          fun k => if k = 0 then -1 else if k = 1 then 2 else 0)
  | j + 1 =>
    let p := shiftedPair j
    (p.2, fun k => (if k = 0 then 0 else 4 * p.2 (k - 1)) - 2 * p.2 k - p.1 k)

/-- kth coefficient of the truncated binomial Chebyshev polynomial P_d. -/
def chebyshevCoeff (n d k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 * d + 1),
    let h := (i - d) + (d - i)
    if h ≤ n then
      (Nat.choose (2 * d) i : ℝ) / (2 : ℝ) ^ (2 * d) * (shiftedPair h).1 k
    else 0

def blockCoeff (s : Finset Center) (R γ : ℝ) (k : ℕ) : ℝ :=
  let n := blockDegree s R
  ∑ j ∈ Finset.range (binomialOrder R + 1),
    binomialReal γ j * chebyshevCoeff n (s.card * n * j) k

def primeModulus (p n : ℕ) (T : ℝ) : ℕ :=
  p ^ ⌊(n : ℝ) * Real.log T / Real.log (p : ℝ)⌋₊

def remainingPairs (s : Finset Center) (R T τ : ℝ) : ℝ :=
  let n := blockDegree s R
  let q := primeModulus 2 n T
  let r := primeModulus 3 n T
  pairSum s T τ (fun a b => a % q ≠ b % q ∧ a % r ≠ b % r)

/-- A_{γ,R}(T) in (17) and (D), with the actual sine reference. -/
def arithmetic (s : Finset Center) (R T γ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (blockDegree s R),
    blockCoeff s R γ k *
      (remainingPairs s R T (smallPower s R k) + diagonalGap s (smallPower s R k))

end RiemannResearch.Analysis.UnitProbe.TwoPrime
