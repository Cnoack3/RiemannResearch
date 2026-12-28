import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Complex.Basic

/-!
# Grouping prime ideals by the rational prime below them

The fibers are the full finite sets of primes above (p). No unramified
hypothesis is used and no ramification index occurs as a multiplicity.
-/
noncomputable section
open NumberField IsDedekindDomain
namespace RiemannResearch.Analysis.AllConductorPrimorial

variable (K : Type*) [Field K] [NumberField K]

private abbrev above (p : Nat.Primes) :=
  IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)

private theorem base_ne_bot (p : Nat.Primes) : Ideal.span {((p : ℕ) : ℤ)} ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (Int.ofNat_ne_zero.mpr p.2.ne_zero)

private theorem above_iff (p : Nat.Primes) (P : Ideal (𝓞 K)) :
    P ∈ above K p ↔ P ∈ (Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K) := by
  have h : (Ideal.span {((p : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr p.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp p.2)
  let : (Ideal.span {((p : ℕ) : ℤ)}).IsMaximal := h.isMaximal (base_ne_bot p)
  exact IsDedekindDomain.mem_primesOverFinset_iff (base_ne_bot p) (𝓞 K)

private def forgetBase (x : Σ p : Nat.Primes, ↥(above K p)) :
    HeightOneSpectrum (𝓞 K) :=
  let h := (above_iff K x.1 x.2.val).mp x.2.property
  ⟨x.2.val, h.1, Ideal.ne_bot_of_mem_primesOver (base_ne_bot x.1) h⟩

private theorem forgetBase_bijective : Function.Bijective (forgetBase K) := by
  constructor
  · rintro ⟨p, P, hP⟩ ⟨q, Q, hQ⟩ h
    have heq : P = Q := congrArg HeightOneSpectrum.asIdeal h
    subst Q
    have hp : Ideal.span {((p : ℕ) : ℤ)} = P.under ℤ := by
      have := ((above_iff K p P).mp hP).2
      exact Ideal.LiesOver.over
    have hq : Ideal.span {((q : ℕ) : ℤ)} = P.under ℤ := by
      have := ((above_iff K q P).mp hQ).2
      exact Ideal.LiesOver.over
    have epq : p = q := by
      apply Subtype.ext
      simpa [Ideal.absNorm_span_natCast] using congrArg Ideal.absNorm (hp.trans hq.symm)
    subst q
    rfl
  · intro v
    let p : Nat.Primes :=
      ⟨(v.asIdeal.under ℤ).absNorm, (Int.prime_absNorm _).mpr (v.under ℤ).prime⟩
    have hv : v.asIdeal ∈ above K p := by
      apply (above_iff K p _).mpr
      exact ⟨v.isPrime, ⟨Int.ideal_span_absNorm_eq_self (v.asIdeal.under ℤ)⟩⟩
    exact ⟨⟨p, v.asIdeal, hv⟩, HeightOneSpectrum.ext rfl⟩

/-- Regroup an unconditionally convergent product over nonzero prime ideals. -/
theorem hasProd_primesOver {F : Ideal (𝓞 K) → ℂ} {z : ℂ}
    (h : HasProd (fun v : HeightOneSpectrum (𝓞 K) => F v.asIdeal) z) :
    HasProd (fun p : Nat.Primes =>
      ∏ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K), F P) z := by
  let e := Equiv.ofBijective (forgetBase K) (forgetBase_bijective K)
  exact (e.hasProd_iff.mpr h).sigma fun p => (above K p).hasProd F

end RiemannResearch.Analysis.AllConductorPrimorial
