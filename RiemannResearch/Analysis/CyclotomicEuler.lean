import RiemannResearch.Analysis.CyclotomicCharacters
import RiemannResearch.Analysis.CyclotomicDecomposition
import RiemannResearch.Analysis.DedekindEulerProduct
import RiemannResearch.Analysis.PrimeIdealFibers
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Cyclotomic factorization on the half-plane of absolute convergence

Source: user-provided argument for the local factors, including ramification.
For the unramified part of the argument see F. Gispert, Proposition 4 of
The class number formula and Dirichlet's prime number theorem (2017),
https://fgispert.cat/assets/pdfs/conferencies/dirichlet.pdf.

Combine the prime ideal product and the finite product of primitive
L-functions by uniqueness of the product over rational primes. No
continuation or zero-location property is assumed for the identity.
-/

noncomputable section
namespace RiemannResearch.Analysis.AllConductorPrimorial

/-- Include each primitive factor with its multiplicity at level q. -/
def primitiveProduct (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ q,
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction s

theorem product_regular (q : ℕ) [NeZero q] :
    DifferentiableOn ℂ (primitiveProduct q) {1}ᶜ := by
  classical
  intro s hs
  have hne : s ≠ 1 := hs
  let f (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction
  have aux (S : Finset (DirichletCharacter ℂ q)) :
      DifferentiableAt ℂ (fun z => ∏ χ ∈ S, f χ z) s := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (differentiableAt_const (𝕜 := ℂ) (x := s) (c := (1 : ℂ)))
    | @insert χ S hχ ih =>
      let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      simp only [Finset.prod_insert hχ]
      exact (DirichletCharacter.differentiableAt_LFunction χ.primitiveCharacter s
        (Or.inl hne)).mul ih
  exact (aux Finset.univ).differentiableWithinAt

/-- Absolute convergence for each primitive character lets us collect the
finitely many factors at a given rational prime, including conductor one. -/
theorem primitiveProduct_hasProd (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes =>
      (∏ χ : DirichletCharacter ℂ q,
        (1 - χ.primitiveCharacter (p : ℕ) * (p : ℂ) ^ (-s)))⁻¹)
      (primitiveProduct q s) := by
  classical
  let F (χ : DirichletCharacter ℂ q) : ℂ :=
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction s
  have hχ (χ : DirichletCharacter ℂ q) :
      HasProd (fun p : Nat.Primes =>
        (1 - χ.primitiveCharacter (p : ℕ) * (p : ℂ) ^ (-s))⁻¹) (F χ) := by
    let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    unfold F
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
    exact χ.primitiveCharacter.LSeries_eulerProduct_hasProd hs
  simpa only [Finset.prod_inv_distrib, primitiveProduct, F] using
    (hasProd_prod (s := Finset.univ) fun χ _ => hχ χ)

/-- Equality of Euler products at every positive level, including level one.
At p dividing q the nontrivial factors come from characters of conductor prime to p. -/
theorem primitiveProduct_eq_dedekindZeta (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    primitiveProduct q s = NumberField.dedekindZeta (CyclotomicField q ℚ) s := by
  let K := CyclotomicField q ℚ
  have : IsCyclotomicExtension {q} ℚ K := CyclotomicField.isCyclotomicExtension q ℚ
  have hK := hasProd_primesOver K (F := fun P => (1 - (Ideal.absNorm P : ℂ) ^ (-s))⁻¹)
    (dedekindZeta_hasProd_ideal K hs)
  refine (primitiveProduct_hasProd q hs).unique (hK.congr_fun ?_)
  intro p
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨a, m, hm, hq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne q) (p : ℕ) p.2.ne_one
  rw [primitive_local q hq hm, cyclotomic_ideal_factor q K hq hm]

/-- This independent Dedekind route requires the arithmetic identity
only in the half-plane of absolute convergence, at powered primorials. -/
def CyclotomicEuler : Prop :=
  ∀ N : ℕ,
    let q := primorial N ^ N
    letI : NeZero q := ⟨(pow_pos (primorial_pos N) N).ne'⟩
    ∀ s : ℂ, 1 < s.re →
      primitiveProduct q s = NumberField.dedekindZeta (CyclotomicField q ℚ) s

/-- The powered primorials used by the conductor transfer. This includes N = 0. -/
theorem cyclotomicEuler : CyclotomicEuler := by
  intro N
  let : NeZero (primorial N ^ N) := ⟨(pow_pos (primorial_pos N) N).ne'⟩
  exact fun _ hs => primitiveProduct_eq_dedekindZeta (primorial N ^ N) hs

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.product_regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_regular

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.primitiveProduct_eq_dedekindZeta'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitiveProduct_eq_dedekindZeta

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.cyclotomicEuler' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cyclotomicEuler

end RiemannResearch.Analysis.AllConductorPrimorial
