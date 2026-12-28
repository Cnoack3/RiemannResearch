import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Cyclotomic primes in the Dedekind Euler product

The user-provided local argument removes the full p-part from the level.
Mathlib's cyclotomic decomposition theorems identify the inertia degree and
ramification index. Cancelling the latter gives the multiplicity in the
Euler factor, also for p-power levels and the level one field.
-/

noncomputable section
namespace RiemannResearch.Analysis.AllConductorPrimorial

open Ideal NumberField IsCyclotomicExtension.Rat

variable (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K] {p a m : ℕ} [hp : Fact p.Prime]

local notation "𝒑" => (Ideal.span {(p : ℤ)})

/-- The number of primes over p times their common residue degree is φ(m). -/
theorem cyclotomic_decomposition (hn : n = p ^ a * m) (hm : ¬ p ∣ m) :
    𝒑.inertiaDegIn (𝓞 K) = orderOf (p : ZMod m) ∧
      (𝒑.primesOver (𝓞 K)).ncard * orderOf (p : ZMod m) = m.totient := by
  have hfe : 𝒑.inertiaDegIn (𝓞 K) = orderOf (p : ZMod m) ∧
      𝒑.ramificationIdxIn (𝓞 K) = (p ^ a).totient := by
    cases a with
    | zero =>
      rw [pow_zero, one_mul] at hn
      subst m
      rw [pow_zero, Nat.totient_one]
      exact ⟨inertiaDegIn_eq_of_not_dvd p K hm, ramificationIdxIn_eq_of_not_dvd p K hm⟩
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp.out]
      exact ⟨inertiaDegIn_eq n K hn hm, ramificationIdxIn_eq n K hn hm⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝒑 (𝓞 K) Gal(K/ℚ)
  have hc : (p ^ a).Coprime m := (hp.out.coprime_iff_not_dvd.mpr hm).pow_left a
  rw [hfe.1, hfe.2, IsGalois.card_aut_eq_finrank, finrank n K,
    hn, Nat.totient_mul hc, mul_left_comm] at h
  exact ⟨hfe.1, Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (pow_pos hp.out.pos a)) h⟩

/-- Local Euler factor for a cyclotomic field at every rational prime.
The exponent counts distinct prime ideals, omitting the ramification index. -/
theorem cyclotomic_ideal_factor (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (s : ℂ) :
    (∏ P ∈ IsDedekindDomain.primesOverFinset 𝒑 (𝓞 K), (1 - (absNorm P : ℂ) ^ (-s))⁻¹) =
      ((1 - ((p : ℂ) ^ (-s)) ^ orderOf (p : ZMod m)) ^
        (m.totient / orderOf (p : ZMod m)))⁻¹ := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hspan : 𝒑 ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact NeZero.natCast_ne p ℤ
  obtain ⟨hf, hc⟩ := cyclotomic_decomposition n K hn hm
  have hpos : 0 < orderOf (p : ZMod m) := by
    rw [← hf]
    exact Nat.pos_of_ne_zero (inertiaDegIn_ne_zero Gal(K/ℚ))
  rw [← IsDedekindDomain.coe_primesOverFinset hspan, Set.ncard_coe_finset] at hc
  rw [← hc, Nat.mul_div_cancel _ hpos, ← inv_pow, ← Finset.prod_const]
  refine Finset.prod_congr rfl ?_
  intro P hP
  obtain ⟨hprime, hover⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hspan (𝓞 K)).mp hP
  rw [← pow_inertiaDeg p P, ← inertiaDegIn_eq_inertiaDeg 𝒑 P Gal(K/ℚ), hf,
    Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, mul_comm _ (-s), Complex.cpow_mul_nat]

end RiemannResearch.Analysis.AllConductorPrimorial
