import RiemannResearch.Analysis.EulerWindowCompression
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Character-twisted inversion for actual normalized residue rows

For a Dirichlet character χ, the arithmetic function μχ is the Dirichlet
inverse of χ with its zero index removed. This retains zero character values at excluded primes, preserves the exact
local Euler factors, and never divides by a character value.

The integer rows are the actual normalized centered physical pairs
Aχ(n)/d - Aχ(n/d). Their exact jumps give finite coefficient uniqueness.
The Mellin identity uses the repository frequency convention ξ = -t/(2π).
-/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace RiemannResearch.ImprimitiveEuler.CharacterMobius

def characterArithmetic {M : ℕ} (χ : DirichletCharacter ℂ M) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else coeff χ n, by simp⟩

def twistedMoebius {M : ℕ} (χ : DirichletCharacter ℂ M) : ArithmeticFunction ℂ :=
  ⟨fun n => (ArithmeticFunction.moebius n : ℂ) * coeff χ n, by simp⟩

@[simp] theorem twistedMoebius_apply {M : ℕ} (χ : DirichletCharacter ℂ M) (n : ℕ) :
    twistedMoebius χ n = (ArithmeticFunction.moebius n : ℂ) * coeff χ n := rfl

/-- The completely multiplicative character has Dirichlet inverse μχ,
including at primes dividing an induced modulus. -/
theorem twistedMoebius_mul_character {M : ℕ} (χ : DirichletCharacter ℂ M) :
    twistedMoebius χ * characterArithmetic χ = 1 := by
  ext n
  calc
    (twistedMoebius χ * characterArithmetic χ) n =
        coeff χ n *
          (((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n) := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨rfl, h0⟩
      have hfst : x.1 ≠ 0 := left_ne_zero_of_mul h0
      have hsnd : x.2 ≠ 0 := right_ne_zero_of_mul h0
      simp [twistedMoebius, characterArithmetic, hfst, hsnd,
        ArithmeticFunction.zeta_apply_ne hsnd, coeff, Nat.cast_mul, map_mul,
        mul_assoc, mul_comm, mul_left_comm]
    _ = (1 : ArithmeticFunction ℂ) n := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
      by_cases hn : n = 1
      · subst n
        simp [coeff]
      · simp [ArithmeticFunction.one_apply, hn]

theorem twistedMoebius_recover {M : ℕ} (χ : DirichletCharacter ℂ M)
    (a : ArithmeticFunction ℂ) :
    twistedMoebius χ * (characterArithmetic χ * a) = a := by
  rw [← mul_assoc, twistedMoebius_mul_character, one_mul]

/-- Exact signed coefficient recovery, without dividing by character values. -/
theorem twistedMoebius_recover_apply {M : ℕ} (χ : DirichletCharacter ℂ M)
    (a : ArithmeticFunction ℂ) (n : ℕ) :
    (∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : ℂ) * coeff χ (n / d) *
        (characterArithmetic χ * a) d) = a n := by
  have h := congrArg (fun b : ArithmeticFunction ℂ => b n) (twistedMoebius_recover χ a)
  rw [ArithmeticFunction.mul_apply] at h
  rw [Nat.sum_divisorsAntidiagonal'
    (fun i j : ℕ => twistedMoebius χ i * (characterArithmetic χ * a) j)] at h
  simpa only [twistedMoebius_apply] using h

/-- The actual normalized integer-dilation difference Aχ(n)/d − Aχ(n/d). -/
def integerRow {M : ℕ} (χ : DirichletCharacter ℂ M) (d n : ℕ) : ℂ :=
  sumThrough (coeff χ) n / (d : ℂ) - sumThrough (coeff χ) (n / d)

@[simp] theorem integerRow_zero {M : ℕ} (χ : DirichletCharacter ℂ M) (d : ℕ) :
    integerRow χ d 0 = 0 := by
  simp [integerRow, sumThrough]

theorem integerRow_one {M : ℕ} (χ : DirichletCharacter ℂ M) {d : ℕ} (hd : 1 < d) :
    integerRow χ d 1 = 1 / (d : ℂ) := by
  simp [integerRow, sumThrough, coeff, Nat.div_eq_of_lt hd]

/-- Exact jump formula for the actual row, including every divisibility term. -/
theorem integerRow_succ {M : ℕ} (χ : DirichletCharacter ℂ M) (d n : ℕ) :
    integerRow χ d (n + 1) - integerRow χ d n =
      coeff χ (n + 1) / (d : ℂ) -
        if d ∣ n + 1 then coeff χ ((n + 1) / d) else 0 := by
  unfold integerRow
  rw [sumThrough]
  by_cases h : d ∣ n + 1
  · rw [if_pos h, Nat.succ_div_of_dvd h, sumThrough]
    ring
  · rw [if_neg h, Nat.succ_div_of_not_dvd h]
    ring

/-- The row is exactly the normalized centered physical pair at integer sites. -/
theorem integerRow_eq_physicalPair {M : ℕ} (χ : DirichletCharacter ℂ M)
    {d : ℕ} (hd : 0 < d) (n : ℕ) :
    integerRow χ d n =
      physicalPair χ 1 (d : ℝ) ((d : ℂ)⁻¹) 1 (n : ℝ) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [integerRow, physicalPair, div_one, one_mul, centered, characterSum,
    Nat.floor_div_natCast, Nat.floor_natCast]
  push_cast
  field_simp [hd']
  <;> ring

/-- The corresponding actual critical-line Mellin symbol, including principal
characters on their centered strip. Here the repository Fourier coordinate is
ξ = -t/(2π). -/
theorem normalizedRow_hasMellin {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {d : ℕ} (hd : 0 < d) (ξ : ℝ) :
    HasMellin (physicalPair χ 1 (d : ℝ) ((d : ℂ)⁻¹) 1) (-critical ξ)
      (((d : ℂ)⁻¹ - (d : ℂ) ^ (-critical ξ)) *
        (χ.LFunction (critical ξ) / critical ξ)) := by
  have hp := pairedAngular_hasMellin χ (r := 1) (t := (d : ℝ))
    zero_lt_one (Nat.cast_pos.mpr hd) ((d : ℂ)⁻¹) 1 ξ
  have he := (centered_hasMellin_LFunction χ (s := critical ξ)
    (by rw [critical_re]; norm_num) (Or.inr (by rw [critical_re]; norm_num))).2
  refine ⟨hp.1, hp.2.trans ?_⟩
  unfold pairedAngular angularBase
  rw [he]
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, one_mul,
    Complex.ofReal_natCast]

def finiteValue {M : ℕ} (χ : DirichletCharacter ℂ M) (D : Finset ℕ)
    (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ D, a d * integerRow χ d n

/-- The actual finite-row jump is a truncated character convolution. -/
theorem finiteValue_jump {M : ℕ} (χ : DirichletCharacter ℂ M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 < d) (a : ℕ → ℂ) (n : ℕ) :
    coeff χ (n + 1) * finiteValue χ D a 1 -
        (finiteValue χ D a (n + 1) - finiteValue χ D a n) =
      ∑ d ∈ D, if d ∣ n + 1 then a d * coeff χ ((n + 1) / d) else 0 := by
  simp only [finiteValue, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [integerRow_one χ (hD d hd)]
  calc
    _ = a d * (coeff χ (n + 1) / (d : ℂ) -
        (integerRow χ d (n + 1) - integerRow χ d n)) := by ring
    _ = _ := by rw [integerRow_succ]; split_ifs <;> ring

/-- Actual integer-dilation rows have unique finite coefficients. No
nonvanishing assumption at any prime and no RH-type input is required. -/
theorem finiteValue_coefficients_zero {M : ℕ} (χ : DirichletCharacter ℂ M)
    (D : Finset ℕ) (hD : ∀ d ∈ D, 1 < d) (a : ℕ → ℂ)
    (hz : ∀ n, finiteValue χ D a n = 0) :
    ∀ d ∈ D, a d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have hdpos : 0 < d := lt_trans Nat.zero_lt_one (hD d hd)
    have hj := finiteValue_jump χ D hD a (d - 1)
    rw [Nat.sub_add_cancel hdpos] at hj
    simp only [hz, mul_zero, sub_self] at hj
    have hs : (∑ b ∈ D, if b ∣ d then a b * coeff χ (d / b) else 0) = a d := by
      rw [Finset.sum_eq_single d]
      · simp [Nat.div_self hdpos, coeff]
      · intro b hb hbd
        by_cases hdiv : b ∣ d
        · have hlt : b < d := by
            have hle := Nat.le_of_dvd hdpos hdiv
            omega
          simp [hdiv, ih b hlt hb]
        · simp [hdiv]
      · exact fun hnot => False.elim (hnot hd)
    exact (hj.trans hs).symm

end RiemannResearch.ImprimitiveEuler.CharacterMobius
