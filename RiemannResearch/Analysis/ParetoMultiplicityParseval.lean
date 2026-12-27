/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ParetoMultiplicityDensity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.QuadraticSelbergEnergyGap
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.QuadraticSelbergParseval
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.ParetoGramTransport
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Positive ordinates and the prime-two lower bound for Gram nullity

Each positive ordinate and its conjugate contribute equal charges. At
either frequency their two terms give at least one full charge, even
if other sampled frequencies coincide. Summing the resulting squares
gives a lower bound for the prime-two response at every finite cutoff.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 ActualZeroOrdinate QuadraticSelbergWindow
open RiemannResearch.RH.Pareto.GramTransport
open LiCriterion (NontrivialZero)
open CompanionEndpoint (bar bar_im bar_mult im_ne posPart_sum)

private theorem charge_bar (ρ : NontrivialZero) : charge (bar ρ) = charge ρ := by
  unfold charge multiplier
  rw [bar_im, bar_mult, neg_mul, Real.cos_neg, neg_sq]

private theorem reflected_alias (θ : ℝ) : 1 / 2 ≤ aliasWeight (-θ) θ := by
  unfold aliasWeight
  rw [neg_add_cancel, Circle.exp_zero, if_pos rfl]
  split_ifs <;> norm_num

/-- Each of the two conjugate terms supplies at least half of the charge. -/
theorem full_coefficient (ρ : NontrivialZero) :
    charge ρ ≤ coefficient (angle ρ) := by
  classical
  have hne : ρ ≠ bar ρ := by
    intro h
    have hi := congrArg (fun z : NontrivialZero => z.val.im) h
    change ρ.val.im = (bar ρ).val.im at hi
    rw [bar_im] at hi
    exact im_ne ρ (by linarith only [hi])
  have ha : angle (bar ρ) = -angle ρ := by rw [angle, bar_im, neg_mul, angle]
  have h := (alias_inner_summable charge angle summable_charge (angle ρ)).sum_le_tsum
    ({ρ, bar ρ} : Finset NontrivialZero)
    (fun i _ => mul_nonneg (charge_nonneg i) (alias_nonneg _ _))
  rw [Finset.sum_pair hne, charge_bar, ha] at h
  apply le_trans _ h
  linarith only [mul_le_mul_of_nonneg_left (half_le_self (angle ρ)) (charge_nonneg ρ),
    mul_le_mul_of_nonneg_left (reflected_alias (angle ρ)) (charge_nonneg ρ)]

/-- Sum over distinct positive roots. The factor two counts the negative
ordinates, after both signs have already entered the Fourier coefficient. -/
theorem cutoff_energy (T : ℝ) :
    2 * (∑ r : Roots T, charge ⟨r.val, (mem_cutoff.mp r.property).1⟩ ^ 2) ≤ energy := by
  classical
  let f (ρ : NontrivialZero) := charge ρ ^ 2
  have hb (ρ : NontrivialZero) : f ρ ≤ charge ρ * coefficient (angle ρ) := by
    unfold f
    rw [sq]
    exact mul_le_mul_of_nonneg_left (full_coefficient ρ) (charge_nonneg ρ)
  have he : Summable (fun ρ => charge ρ * coefficient (angle ρ)) :=
    square_mass_summable charge angle summable_charge
  have hf : Summable f := Summable.of_nonneg_of_le (fun ρ => sq_nonneg _) hb he
  have hsum : (∑' ρ, f ρ) ≤ energy := hf.tsum_le_tsum hb he
  have hp := posPart_sum hf.hasSum (fun ρ => by simp only [f, charge_bar])
  let p (r : Roots T) : NontrivialZero := ⟨r.val, (mem_cutoff.mp r.property).1⟩
  have hi : Function.Injective p := fun _ _ h =>
    Subtype.ext (congrArg (fun z : NontrivialZero => z.val) h)
  have h := hp.summable.sum_le_tsum (Finset.univ.image p) (fun ρ _ => by
    unfold CompanionEndpoint.posPart f
    split_ifs <;> first | exact sq_nonneg _ | exact le_rfl)
  rw [hp.tsum_eq, Finset.sum_image hi.injOn] at h
  have hh (r : Roots T) : CompanionEndpoint.posPart f (p r) = charge (p r) ^ 2 :=
    if_pos (mem_cutoff.mp r.property).2.1
  simp only [hh] at h
  change 2 * (∑ r : Roots T, charge (p r) ^ 2) ≤ energy
  linarith only [h, hsum]

/-- A phase-independent lower bound for the dyadic multiplier through T. -/
def lowerWeight (T : ℝ) : ℝ := (3 - 2 * Real.sqrt 2) / (1 / 4 + T ^ 2)

private theorem numerator_pos : 0 < 3 - 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [hs]

theorem lowerWeight_pos (T : ℝ) : 0 < lowerWeight T :=
  div_pos numerator_pos (by positivity)

private theorem lowerWeight_le {T : ℝ} (r : Roots T) :
    lowerWeight T ≤ multiplier r.val.im := by
  obtain ⟨_, hp, hb⟩ := mem_cutoff.mp r.property
  apply (div_le_div_of_nonneg_left numerator_pos.le (by positivity : 0 < 1 / 4 + r.val.im ^ 2)
    (add_le_add le_rfl (pow_le_pow_left₀ hp.le hb 2))).trans
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * Real.sqrt 2)
      (Real.cos_le_one (r.val.im * Real.log 2))) _) (by positivity)

private theorem root_loss {T : ℝ} (r : Roots T) :
    4 * lowerWeight T ^ 2 * ((zeroMult r.val : ℝ) - 1) ≤
      charge ⟨r.val, (mem_cutoff.mp r.property).1⟩ ^ 2 := by
  rcases (show 1 ≤ zeroMult r.val from multiplicity_pos r.property).eq_or_lt with h | h
  · rw [← h, Nat.cast_one, sub_self, mul_zero]
    exact sq_nonneg _
  have hm : (2 : ℝ) ≤ zeroMult r.val := by
    exact_mod_cast (show 2 ≤ zeroMult r.val from h)
  let b := (zeroMult r.val : ℝ) - 1
  have hb : 1 ≤ b := by unfold b; linarith only [hm]
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hw := lowerWeight_pos T
  have hq : 2 * b * lowerWeight T ≤ charge ⟨r.val, (mem_cutoff.mp r.property).1⟩ :=
    mul_le_mul (mul_le_mul_of_nonneg_right hm hb0) (lowerWeight_le r) hw.le
      (mul_nonneg (Nat.cast_nonneg _) hb0)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hq 2)
  change 4 * lowerWeight T ^ 2 * b ≤ _
  have hbb : b ≤ b ^ 2 := by nlinarith only [hb]
  nlinarith only [mul_le_mul_of_nonneg_right hbb (sq_nonneg (lowerWeight T))]

/-- Every lost Gram direction contributes to the same Parseval bound. -/
theorem energy_lost (rh : RiemannHypothesis) (T : ℝ) :
    8 * lowerWeight T ^ 2 * (lost T : ℝ) ≤ energy := by
  have ht : (lost T : ℝ) = ∑ r : Roots T, ((zeroMult r.val : ℝ) - 1) := by
    rw [lost_identity rh T, count_eq_sum]
    simp [Roots, Finset.sum_sub_distrib]
    exact (Finset.sum_attach (cutoff T) (fun z => (zeroMult z : ℝ))).symm
  apply le_trans _ (cutoff_energy T)
  rw [ht, show 8 * lowerWeight T ^ 2 = 2 * (4 * lowerWeight T ^ 2) by ring,
    mul_assoc 2 (4 * lowerWeight T ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => root_loss r

/-- Response required by a single lost direction below the given height. -/
def responseFloor (T : ℝ) : ℝ := 47 / 6 * Real.log 2 * lowerWeight T ^ 2

theorem responseFloor_pos (T : ℝ) : 0 < responseFloor T := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw := lowerWeight_pos T
  unfold responseFloor
  positivity

theorem response_lost (rh : RiemannHypothesis) (T : ℝ) :
    responseFloor T * (lost T : ℝ) ≤ sineLimit 2 := by
  obtain ⟨_, _, _, _, hl, _⟩ := two_gap rh
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold responseFloor
  apply le_trans _ hl
  convert mul_le_mul_of_nonneg_left (energy_lost rh T)
    (show 0 ≤ 47 / 48 * Real.log 2 by positivity) using 1
  ring

/-- On the critical boundary the density estimate controls the total count,
while the response bounds only the excess over distinct ordinates. -/
theorem joint_budget (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (lost T : ℝ) ≤ min (sineLimit 2 / responseFloor T)
        (C * min (T * Real.log T) (T * (Real.log T)^3) - Fintype.card (Roots T)) := by
  obtain ⟨C, hc, he⟩ := ingham_selberg_budget rh
  refine ⟨C, hc, fun T hT => le_min ?_ ?_⟩
  · rw [le_div_iff₀ (responseFloor_pos T), mul_comm]
    exact response_lost rh T
  · rw [le_sub_iff_add_le, add_comm]
    exact he T hT

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.full_coefficient'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_coefficient

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.cutoff_energy'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_energy

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lowerWeight_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerWeight_pos

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.energy_lost'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_lost

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.responseFloor_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms responseFloor_pos

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.response_lost'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_lost

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.joint_budget'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_budget

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lowerWeight'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerWeight

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.responseFloor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms responseFloor

end RiemannResearch.Analysis.ParetoMultiplicity
