/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.QuadraticSelbergParseval
import RiemannResearch.Analysis.QuadraticSelbergRadial
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Mellin and Fourier detection of a repeated zeta zero

The same charge appears in the radial limit of the quotient, in the
coefficient at the dyadic phase, and in the mean square. Coincident and
reflected phases are included in full throughout.
-/

noncomputable section
open Filter Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

def angle (ρ : NontrivialZero) : ℝ := ρ.val.im * Real.log 2

def coefficient (φ : ℝ) : ℝ := ∑' ρ, charge ρ * aliasWeight (angle ρ) φ

def energy : ℝ := ∑' ρ, charge ρ * coefficient (angle ρ)

/-- No assumption about the rational relations among distinct ordinates. -/
theorem coefficient_limit (rh : RiemannHypothesis) (φ : ℝ) :
    Tendsto (harmonic residual φ) atTop (𝓝 (coefficient φ)) :=
  harmonic_limit charge angle summable_charge residual (mellin_expansion rh) φ

theorem coefficient_lower (ρ : NontrivialZero) :
    charge ρ / 2 ≤ coefficient (angle ρ) := by
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (half_le_self (angle ρ)) (charge_nonneg ρ)).trans
    ((alias_inner_summable charge angle summable_charge (angle ρ)).le_tsum ρ
      (fun i _ => mul_nonneg (charge_nonneg i) (alias_nonneg _ _)))

theorem energy_limit (rh : RiemannHypothesis) :
    Tendsto (squareMean residual) atTop (𝓝 energy) :=
  square_limit charge angle summable_charge residual (mellin_expansion rh)

theorem energy_lower (ρ : NontrivialZero) : charge ρ ^ 2 / 2 ≤ energy :=
  square_mass_lower charge angle summable_charge charge_nonneg ρ

theorem repeated_charge (ρ : NontrivialZero) (hm : zeroMult ρ.val ≠ 1) :
    2 * multiplier ρ.val.im ≤ charge ρ := by
  have h := zetaSeam.one_le_mult ρ.val ρ.property
  have h₂ : (2 : ℝ) ≤ zeroMult ρ.val := by
    exact_mod_cast (show 2 ≤ zeroMult ρ.val by omega)
  exact mul_le_mul_of_nonneg_right (by nlinarith) (multiplier_pos _).le

/-- Every pole with positive charge, including a pole with a frequency
shared by other ordinates, forces a strictly positive coefficient. -/
theorem repeated_coefficient (ρ : NontrivialZero) (hm : zeroMult ρ.val ≠ 1) :
    multiplier ρ.val.im ≤ coefficient (angle ρ) := by
  linarith only [repeated_charge ρ hm, coefficient_lower ρ]

theorem energy_zero_iff :
    energy = 0 ↔ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  constructor
  · intro he ρ hz
    by_contra hm
    let z : NontrivialZero := ⟨ρ, hz⟩
    have hq := (show 0 < 2 * multiplier z.val.im from
      mul_pos (by norm_num) (multiplier_pos _)).trans_le (repeated_charge z hm)
    exact (not_lt_of_ge he.le) ((by positivity : 0 < charge z ^ 2 / 2).trans_le
      (energy_lower z))
  · intro hs
    have hz (ρ : NontrivialZero) : charge ρ = 0 := by simp [charge, hs _ ρ.property]
    simp [energy, hz]

theorem residual_zero (rh : RiemannHypothesis)
    (hs : ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) :
    Tendsto residual atTop (𝓝 0) := by
  have hz (ρ : NontrivialZero) : charge ρ = 0 := by simp [charge, hs _ ρ.property]
  simpa only [cosTerm, hz, zero_mul, tsum_zero, sub_zero] using mellin_expansion rh

theorem residual_bounded (rh : RiemannHypothesis) : ∃ B : ℝ, ∀ j, |residual j| ≤ B := by
  obtain ⟨C, hc⟩ := (mellin_expansion rh).abs.bddAbove_range
  refine ⟨C + ∑' i, charge i, fun j => ?_⟩
  have hh : |residual j - ∑' i, cosTerm j i| ≤ C := hc (Set.mem_range_self j)
  have hg : |∑' i, cosTerm j i| ≤ ∑' i, charge i := by
    rw [← Real.norm_eq_abs]
    have hn := (summable_cosTerm j).norm
    refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum ?_ summable_charge)
    intro i
    simp only [cosTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (charge_nonneg i)]
    exact mul_le_of_le_one_right (charge_nonneg _) (Real.abs_cos_le_one _)
  simpa only [sub_add_cancel] using
    (abs_add_le (residual j - ∑' i, cosTerm j i) (∑' i, cosTerm j i)).trans (add_le_add hh hg)

/-- A separate subsequence for each frequency suffices. -/
def FourierCap : Prop :=
  ∀ φ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ᶠ M in atTop, harmonic residual φ M ≤ ε

theorem fourier_iff_localized (rh : RiemannHypothesis) :
    FourierCap ↔ DilationCap residual 0 := by
  rw [localized_iff_simple rh]
  constructor
  · intro hc ρ hz
    by_contra hm
    let z : NontrivialZero := ⟨ρ, hz⟩
    obtain ⟨M, hM, hfat⟩ := ((hc (angle z) _ (half_pos (multiplier_pos z.val.im))).and_eventually
      ((coefficient_limit rh (angle z)).eventually
        (lt_mem_nhds ((half_lt_self (multiplier_pos z.val.im)).trans_le
          (repeated_coefficient z hm))))).exists
    exact (not_le_of_gt hfat) hM
  · intro hs φ ε hε
    have hz (ρ : NontrivialZero) : charge ρ = 0 := by simp [charge, hs _ ρ.property]
    have h : coefficient φ = 0 := by simp [coefficient, hz]
    exact ((coefficient_limit rh φ).eventually (ge_mem_nhds (h.trans_lt hε))).frequently

/-- The limit of the Mellin measurement is bounded by twice its
nonnegative Fourier coefficient. -/
theorem radial_le_coefficient (ρ : NontrivialZero) :
    ∃ q : ℝ, Tendsto (fun a : ℝ => (multiplier ρ.val.im : ℂ) * radial ρ.val a)
      (𝓝[>] 0) (𝓝 (q : ℂ)) ∧ q ≤ 2 * coefficient (angle ρ) :=
  ⟨charge ρ, weighted_radial_limit ρ, by linarith only [coefficient_lower ρ]⟩

theorem localized_iff_radial (rh : RiemannHypothesis) :
    DilationCap residual 0 ↔ ∀ ρ : ℂ, IsNontrivialZero ρ →
      ∃ᶠ a in 𝓝[>] (0 : ℝ), (radial ρ a).re ≤ 1 := by
  rw [localized_iff_simple rh]
  exact forall_congr' fun ρ => forall_congr' fun h => (radial_small_iff h).symm

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.coefficient_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficient_limit

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.coefficient_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficient_lower

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.energy_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_limit

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.energy_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_lower

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.energy_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_zero_iff

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.fourier_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourier_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.radial_le_coefficient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radial_le_coefficient

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.localized_iff_radial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localized_iff_radial

end RiemannResearch.Analysis.QuadraticSelbergWindow
