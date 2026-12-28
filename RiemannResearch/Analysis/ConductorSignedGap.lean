import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.Analysis.AllConductorPrimorial
import RiemannResearch.Analysis.CriticalLineFamilies
import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.PrimorialParseval
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialTensorGap
import RiemannResearch.Analysis.StationaryTensor
import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.TwinDivisorContourJumps
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Signed gaps for all Dirichlet characters

The input signatures in OpenAIConductors come from openai/math, family 384.
The gap itself is the local PrimorialParity theorem. The conductor, the
projection modulus and the parity wheel play different roles. Only the wheel
is size restricted. For a nonunit, the character reading tends to zero.
Use the conductor-one reading at exactly those sites, with the same index.
No von Mangoldt values or primality tests enter the row definition.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction

namespace RiemannResearch.Analysis.PrimorialProjection
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open AllConductorPrimorial TwinPowerTransfer TwinCRT CalibratedTwins
open SignedJumpRigidity TwinDivisorProgressions StationaryTensor

/-- Both signed errors cancel at every projection modulus, with no
restriction on the input row. This expression retains arithmetic data. -/
theorem signed_corrected_eq (X m : ℕ) [NeZero m] (b : ℕ → ℝ) :
    corrected X m b - signedRow X m b = W X := by
  rw [corrected, signedRow]
  have h := exact_error X m b (fun n => b (n + 2)) left right 0
  simp only [sub_div] at h ⊢
  linarith only [h]

theorem signed_gap_all_moduli {X : ℕ} (hx : 1 < X) (m : ℕ) [NeZero m] (b : ℕ → ℝ) :
    corrected X m b - signedRow X m b = 0 ∨
    onePair X ≤ corrected X m b - signedRow X m b := by
  rw [signed_corrected_eq]
  by_cases hc : 0 < count (block X)
  · exact Or.inr ((threshold_iff hx).mpr hc)
  left
  obtain ⟨hl, hu⟩ := primeOnly_count_squeeze hx
  change onePair X * _ ≤ W X at hl
  change W X ≤ _ at hu
  have hz := Nat.eq_zero_of_le_zero (not_lt.mp hc)
  rw [hz, Nat.cast_zero, mul_zero] at hl
  rw [hz, Nat.cast_zero, mul_zero, mul_zero] at hu
  exact le_antisymm hu hl

variable {q : ℕ} [NeZero q]

open scoped Classical in
/-- Complete the missing Euler sites spectrally. This also covers q = 1. -/
def conductorRow (g : GRH) (χ : DirichletCharacter ℂ q) (j n : ℕ) : ℝ :=
  1 - if IsUnit (n : ZMod q) then jump g χ n j
      else jump g (1 : DirichletCharacter ℂ 1) n j

theorem conductorRow_limit (g : GRH) (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun j => conductorRow g χ j n) atTop (𝓝 (1 - Λ n)) := by
  classical
  by_cases hu : IsUnit (n : ZMod q)
  · have h := siteReading_limit g χ hn
    rw [siteTarget, if_pos hu] at h
    simpa only [conductorRow, if_pos hu] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub h
  · have h := siteReading_limit g (1 : DirichletCharacter ℂ 1) hn
    have h1 : IsUnit (n : ZMod 1) := by
      rw [Subsingleton.elim (n : ZMod 1) 1]
      exact isUnit_one
    rw [siteTarget, if_pos h1] at h
    simpa only [conductorRow, if_neg hu] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub h

/-- The same index works on the entire block and both shifted endpoints. -/
theorem conductorRow_error (g : GRH) (χ : DirichletCharacter ℂ q)
    {X : ℕ} (hx : 1 < X) :
    ∀ᶠ j in atTop, RowError X (conductorRow g χ j) (Real.log X / 8) := by
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have ha (n : ℕ) (hn : n ∈ Ioc X (2 * X + 2)) :
      ∀ᶠ j in atTop, |conductorRow g χ j n - (1 - Λ n)| ≤ Real.log X / 8 := by
    have h3 : 3 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have ht := Metric.tendsto_nhds.mp (conductorRow_limit g χ h3)
      (Real.log X / 8) (by positivity)
    filter_upwards [ht] with j hj
    rw [Real.dist_eq] at hj
    exact hj.le
  filter_upwards [(Filter.eventually_all_finset (Ioc X (2 * X + 2))).mpr ha] with j hj
  exact fun n h₁ h₂ => hj n (mem_Ioc.mpr ⟨h₁, h₂⟩)

/-- All observation results at a fixed index. The quantifier on m is
unrestricted. The fourth power bound applies only to the parity wheel. -/
def SignedCalibration (X : ℕ) (b : ℕ → ℝ) : Prop :=
  RowError X b (Real.log X / 8) ∧
  ∀ s : Finset OddPrime, wheel s ^ 4 ≤ X →
    (signedWheel X s b = 0 ∨ onePair X ≤ signedWheel X s b) ∧
    (∀ (m : ℕ) [NeZero m], corrected X m b - signedRow X m b = signedWheel X s b) ∧
    ∀ a c : ℕ, a ≠ c →
      signedWheel X s b = sharedLabelSum X a c pairLog / X ∧
      signedWheel X s b = sharedBitSum X a c pairLog / X

private theorem calibrate {X : ℕ} {b : ℕ → ℝ} (hx : 1 < X)
    (hb : RowError X b (Real.log X / 8)) : SignedCalibration X b := by
  have he : 8 * (Real.log X / 8) ≤ Real.log X := by linarith
  refine ⟨hb, fun s hs => ⟨signed_gap hx hs hb he, ?_, ?_⟩⟩
  · intro m inst
    rw [signed_corrected_eq, signedWheel_eq hx hs hb he]
  · intro a c hac
    exact signed_tensor_eq hx hs hb he hac

/-- A common truncation index for every character up to any finite
bound N, independently of X. No level is required to lie below the block.
Each contour has its own upper and lower heights at this index. -/
def ConductorGaps (g : GRH) : Prop :=
  ∀ X : ℕ, 1 < X → ∀ N : ℕ, ∀ᶠ j : ℕ in atTop,
    ∀ (m : ℕ) [NeZero m], m ≤ N → ∀ χ : DirichletCharacter ℂ m,
      SignedCalibration X (conductorRow g χ j)

theorem signed_gap_all_conductors (g : GRH) : ConductorGaps g := by
  classical
  intro X hx N
  have hall (r : ℕ) :
      ∀ᶠ j : ℕ in atTop, ∀ χ : DirichletCharacter ℂ (r + 1),
        SignedCalibration X (conductorRow g χ j) := by
    have ht (χ : DirichletCharacter ℂ (r + 1)) :
        ∀ᶠ j : ℕ in atTop, SignedCalibration X (conductorRow g χ j) :=
      (conductorRow_error g χ hx).mono fun _ h => calibrate hx h
    filter_upwards [(Filter.eventually_all_finset
      (univ : Finset (DirichletCharacter ℂ (r + 1)))).mpr (fun χ _ => ht χ)] with j hj
    exact fun χ => hj χ (mem_univ _)
  filter_upwards [(Filter.eventually_all_finset (range N)).mpr
    (fun r _ => hall r)] with j hj
  intro m inst hm χ
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r => exact hj r (mem_range.mpr (by omega)) χ

/-- Direct input from OAI.NumberTheory.GRH, with T specialized to its
integer trivial zeros. No Dedekind factorization is needed on this path. -/
theorem signed_gap_of_openAI_grh
    (T : ∀ {q : ℕ}, DirichletCharacter ℂ q → Set ℤ)
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ s : ℂ, χ.LFunction s = 0 → s ∉ Int.cast '' T χ → s.re = 1 / 2) :
    ∃ g : GRH, allConductorGRH ∧ tower ∧ ConductorGaps g := by
  have g := of_openAI_grh T h
  exact ⟨g, grh_iff.mpr g, tower_iff.mpr g, signed_gap_all_conductors g⟩

/-- Alternative route from the ERH statement for all continued field zetas.
The cyclotomic Euler identity on Re(s) > 1 is an explicit arithmetic input. -/
theorem signed_gap_of_openAI_erh (erh : ArithmeticKPZ.FieldLines) (he : CyclotomicEuler) :
    ∃ g : GRH, allConductorGRH ∧ tower ∧ ConductorGaps g := by
  have g := of_openAI_erh erh he
  exact ⟨g, grh_iff.mpr g, tower_iff.mpr g, signed_gap_all_conductors g⟩

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_corrected_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_corrected_eq

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_gap_all_moduli' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_gap_all_moduli

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.conductorRow_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conductorRow_limit

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.conductorRow_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conductorRow_error

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_gap_all_conductors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_gap_all_conductors

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_gap_of_openAI_grh' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_gap_of_openAI_grh

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_gap_of_openAI_erh' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_gap_of_openAI_erh

end RiemannResearch.Analysis.PrimorialProjection
