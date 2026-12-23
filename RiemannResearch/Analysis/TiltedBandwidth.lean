/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.OrdinateCollisionRemainder
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The infimum over common bandwidths

Source: THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md, §§4 and 6.
All sums retain the occurrence labels. The two signs use a single bandwidth.
-/

noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate
open OrdinateCollisionCertificate ActualZeroOrdinate UnifiedPrimeOrdinate
section Finite
variable {ι : Type*} [Fintype ι]

def tieMass (y u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => y j = y i), Real.exp ((u i + u j)/2)

theorem tieMass_grouped (y u : ι → ℝ) :
    tieMass y u = ∑ t ∈ univ.image y,
      (∑ i ∈ univ.filter (fun i => y i = t), Real.exp (u i / 2)) ^ 2 := by
  have h : ∀ i ∈ (univ : Finset ι), y i ∈ univ.image y :=
    fun i hi => mem_image_of_mem y hi
  rw [tieMass, ← Finset.sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun t _ => ?_
  rw [pow_two, Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [add_div, Real.exp_add]

theorem tieMass_le (y u : ι → ℝ) (R : ℝ) : tieMass y u ≤ energy y u R := by
  unfold tieMass energy
  refine sum_le_sum fun i _ => ?_
  rw [sum_filter]
  refine sum_le_sum fun j _ => ?_
  by_cases h : y j = y i
  · rw [if_pos h, pair, h, sub_self, sincSquared_zero, one_mul]
  · rw [if_neg h]
    exact mul_nonneg (sincSquared_nonneg _ _) (Real.exp_pos _).le

private theorem sinc_away {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun R : ℝ => sincSquared R v) atTop (𝓝 0) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hb : Tendsto (fun R : ℝ => (4 / v ^ 2) * (R⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (hi.pow 2).const_mul (4 / v ^ 2)
  apply squeeze_zero' (Eventually.of_forall fun R => sincSquared_nonneg R v) ?_ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  calc
    _ ≤ 4 / (R ^ 2 * v ^ 2) := sincSquared_le_inverse_square hR.ne' hv
    _ = _ := by field_simp [hR.ne', hv]

theorem energy_limit_ties (y u : ι → ℝ) :
    Tendsto (energy y u) atTop (𝓝 (tieMass y u)) := by
  unfold energy tieMass
  simp only [sum_filter]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  by_cases h : y j = y i
  · simp only [pair, h, sub_self, sincSquared_zero, one_mul, if_true]
    exact tendsto_const_nhds
  · rw [if_neg h]
    simpa only [pair, zero_mul] using (sinc_away (sub_ne_zero.mpr (Ne.symm h))).mul_const
      (Real.exp ((u i + u j) / 2))

theorem common_band_iff (y u : ι → ℝ) (B : ℝ) :
    (∃ R : ℝ, 0 < R ∧ max (energy y u R) (energy y (-u) R) < B) ↔
      max (tieMass y u) (tieMass y (-u)) < B := by
  constructor
  · rintro ⟨R,_,h⟩
    exact lt_of_le_of_lt (max_le_max (tieMass_le y u R) (tieMass_le y (-u) R)) h
  · intro h
    have ht := (energy_limit_ties y u).max (energy_limit_ties y (-u))
    exact ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds h))).exists

/-- Two strict sign-separated witnesses can always be synchronized to one
bandwidth. No injectivity assumption is made, so repeated ordinates and their
full weighted tie mass are retained. -/
theorem common_band_iff_separate (y u : ι → ℝ) (B : ℝ) :
    (∃ R : ℝ, 0 < R ∧ max (energy y u R) (energy y (-u) R) < B) ↔
      (∃ Rplus : ℝ, 0 < Rplus ∧ energy y u Rplus < B) ∧
      (∃ Rminus : ℝ, 0 < Rminus ∧ energy y (-u) Rminus < B) := by
  constructor
  · rintro ⟨R, hR, h⟩
    exact ⟨⟨R, hR, (lt_of_le_of_lt (le_max_left _ _) h)⟩,
      ⟨R, hR, (lt_of_le_of_lt (le_max_right _ _) h)⟩⟩
  · rintro ⟨⟨Rplus, hRplus, hplus⟩, ⟨Rminus, hRminus, hminus⟩⟩
    apply (common_band_iff y u B).2
    exact max_lt (lt_of_le_of_lt (tieMass_le y u Rplus) hplus)
      (lt_of_le_of_lt (tieMass_le y (-u) Rminus) hminus)

theorem common_band_inf (y u : ι → ℝ) :
    sInf {z : ℝ | ∃ R : ℝ, 0 < R ∧ max (energy y u R) (energy y (-u) R) = z} =
      max (tieMass y u) (tieMass y (-u)) := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨_,1,zero_lt_one,rfl⟩
  · rintro _ ⟨R,_,rfl⟩
    exact max_le_max (tieMass_le y u R) (tieMass_le y (-u) R)
  · intro B hB
    obtain ⟨R,hr,h⟩ := (common_band_iff y u B).mpr hB
    exact ⟨_,⟨R,hr,rfl⟩,h⟩

theorem tieMass_inj {y : ι → ℝ} (hy : Function.Injective y) (u : ι → ℝ) :
    tieMass y u = ∑ i, Real.exp (u i) := by
  classical
  refine sum_congr rfl fun i _ => ?_
  have he : univ.filter (fun j => y j = y i) = {i} := by
    ext j
    simp [hy.eq_iff]
  rw [he, sum_singleton, add_self_div_two]

theorem common_band_exact (y u : ι → ℝ) :
    (∃ R : ℝ, 0 < R ∧ max (energy y u R) (energy y (-u) R) < (Fintype.card ι : ℝ) + 2) ↔
      Function.Injective y ∧ max (∑ i, Real.exp (u i)) (∑ i, Real.exp (-u i)) <
        (Fintype.card ι : ℝ) + 2 := by
  constructor
  · intro h
    have hi : Function.Injective y := by
      obtain ⟨R,_,hr⟩ := h
      exact (extract hr).1
    refine ⟨hi,?_⟩
    simpa only [tieMass_inj hi, Pi.neg_apply] using (common_band_iff y u _).mp h
  · rintro ⟨hi,he⟩
    apply (common_band_iff y u _).mpr
    simpa only [tieMass_inj hi, Pi.neg_apply] using he

end Finite

theorem bound_iff_ties (D : Finset ℕ) : Bound D ↔
    ∀ p : Probe, ∀ b : ℝ, 0 < b → ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      max (tieMass (copyOrdinate T) (tilt D X p b T))
          (tieMass (copyOrdinate T) (-(tilt D X p b T))) < (Ncount 0 T : ℝ) + 2 := by
  simp only [Bound, common_band_iff]

/-- The common-bandwidth condition is equivalent to sign-separated strict
witnesses inside the same ordered full-tail quantifiers. Thus synchronization
is pointwise in `X,T` and does not weaken uniformity in `T` after `X` is
fixed. -/
theorem bound_iff_separate_bands (D : Finset ℕ) : Bound D ↔
    ∀ p : Probe, ∀ b : ℝ, 0 < b → ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ((∃ Rplus : ℝ, 0 < Rplus ∧
          energy (copyOrdinate T) (tilt D X p b T) Rplus < (Ncount 0 T : ℝ) + 2) ∧
       (∃ Rminus : ℝ, 0 < Rminus ∧
          energy (copyOrdinate T) (-(tilt D X p b T)) Rminus <
            (Ncount 0 T : ℝ) + 2)) := by
  simp only [Bound, common_band_iff_separate]

end RiemannResearch.Analysis.TiltedPrimeOrdinate
