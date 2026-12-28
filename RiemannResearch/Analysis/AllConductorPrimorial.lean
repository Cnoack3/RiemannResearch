import RiemannResearch.Analysis.PrimorialProjectionGRH
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

/-!
# Conductor coverage by powers of primorials

Source: user-provided all-conductor question and p. 27 of *Prime powers, zeta
ordinates and the twin-prime surplus*. The open-strip predicate is the one used
by the repository progression theorem. See W. D. Banks, arXiv:2612.09198,
Theorem 1.1, and OpenAI, *The extended Riemann hypothesis for Dedekind zeta
functions* (2026), for the background on zero location.
-/

noncomputable section
namespace RiemannResearch.Analysis.AllConductorPrimorial
open RiemannResearch.NumberTheory.GRHProgressions PrimorialProjection

theorem covers {q N : ℕ} (hq : 0 < q) (hn : q ≤ N) : q ∣ primorial N ^ N := by
  suffices aux : ∀ d : ℕ, 0 < d → d ≤ N → d ∣ primorial N ^ d from
    (aux q hq hn).trans (pow_dvd_pow _ hn)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hle
    by_cases he : d = 1
    · rw [he]
      exact one_dvd _
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd he
    have hp' := Nat.le_of_dvd hd hpd
    have h1 := hp.dvd_primorial_iff.mpr (hp'.trans hle)
    have lt := Nat.div_lt_self hd hp.one_lt
    have h2 := ih (d / p) lt (Nat.div_pos hp' hp.pos) (lt.le.trans hle)
    have h3 := mul_dvd_mul h1 h2
    rw [Nat.mul_div_cancel' hpd, ← pow_succ'] at h3
    exact h3.trans (pow_dvd_pow _ lt)

theorem universal_iff (P : ℕ → Prop) :
    (∀ N q : ℕ, 0 < q → q ∣ primorial N ^ N → P q) ↔ ∀ q : ℕ, 0 < q → P q := by
  exact ⟨fun h q hq => h q q hq (covers hq le_rfl), fun h _ q hq _ => h q hq⟩

/-- All characters at all moduli dividing a power of a primorial.
This includes every primitive character at its own conductor. -/
def allConductorGRH : Prop :=
  ∀ (N q : ℕ) [NeZero q], q ∣ primorial N ^ N →
    ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem grh_iff : allConductorGRH ↔ Goldbach.GRH := by
  constructor
  · intro h q inst
    exact h q q (covers (NeZero.pos q) le_rfl)
  · intro h _ q inst _
    exact h q

/-- Both shifts have a common absolute constant, uniformly in the modulus. -/
theorem both_shifts (h : allConductorGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q], 2 ≤ X →
      AP X q left 0 (progressionBudget C X q) ∧
      AP X q right 2 (progressionBudget C X q) :=
  both_AP_of_GRH (grh_iff.mp h)


/-- The cyclotomic Dedekind zeta with Euler factors at primes dividing the
level removed, expressed on its Dirichlet side. See Ramakrishnan and Valenza,
Fourier Analysis on Number Fields, §7, for the cyclotomic factorization. -/
def incomplete (N : ℕ) (s : ℂ) : ℂ :=
  letI : NeZero (primorial N ^ N) := ⟨(pow_pos (primorial_pos N) N).ne'⟩
  ∏ χ : DirichletCharacter ℂ (primorial N ^ N), DirichletCharacter.LFunction χ s

def tower : Prop :=
  ∀ (N : ℕ) (s : ℂ), 0 < s.re → s.re < 1 → incomplete N s = 0 → s.re = 1 / 2

/-- Only the single cyclotomic product at each level is tested.
The lift of an arbitrary character uses the actual Mathlib change-of-level formula. -/
theorem tower_iff : tower ↔ Goldbach.GRH := by
  classical
  constructor
  · intro h q inst χ s hs ht hz
    letI : NeZero (primorial q ^ q) := ⟨(pow_pos (primorial_pos q) q).ne'⟩
    have hd : q ∣ primorial q ^ q := covers (NeZero.pos q) le_rfl
    have hne : s ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at ht
      exact (lt_irrefl _ ht)
    apply h q s hs ht
    unfold incomplete
    apply Finset.prod_eq_zero (Finset.mem_univ (DirichletCharacter.changeLevel hd χ))
    rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hne), hz, zero_mul]
  · intro h N s hs ht hz
    letI : NeZero (primorial N ^ N) := ⟨(pow_pos (primorial_pos N) N).ne'⟩
    by_contra hn
    refine (show incomplete N s ≠ 0 from ?_) hz
    exact Finset.prod_ne_zero_iff.mpr fun χ _ he => hn (h _ χ s hs ht he)

/-- The bridge from an analytic continuation D of each complete Dedekind zeta.
The identity with nonvanishing Euler correction is supplied explicitly. -/
theorem dedekind_iff (D E : ℕ → ℂ → ℂ)
    (factor : ∀ (N : ℕ) (s : ℂ), 0 < s.re → s.re < 1 →
      incomplete N s = D N s * E N s ∧ E N s ≠ 0) :
    (∀ (N : ℕ) (s : ℂ), 0 < s.re → s.re < 1 → D N s = 0 → s.re = 1 / 2) ↔
      Goldbach.GRH := by
  rw [← tower_iff]
  constructor
  · intro h N s hs ht hz
    obtain ⟨hf, he⟩ := factor N s hs ht
    rw [hf] at hz
    exact h N s hs ht ((mul_eq_zero.mp hz).resolve_right he)
  · intro h N s hs ht hz
    apply h N s hs ht
    rw [(factor N s hs ht).1, hz, zero_mul]

end RiemannResearch.Analysis.AllConductorPrimorial
