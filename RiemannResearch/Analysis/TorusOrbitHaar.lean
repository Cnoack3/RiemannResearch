/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.Sets.Compacts
import RiemannResearch.Analysis.PrimeTorusFourierInversion
import RiemannResearch.Analysis.PrimeTorusFourierSeries
import RiemannResearch.Analysis.PrimeTorusHaarSpecialization
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Haar centering on a translated real torus orbit

For the one-point statistic of Ford, Meng and Zaharescu, Theorem 1
(https://arxiv.org/abs/1511.06814), allow rational relations between the
coordinates. The normalized Haar integral on the orbit closure projects onto
the characters with exactly zero angular frequency. The finite identity below
uses the continuous function itself, including its value at every zero copy.
-/

noncomputable section
open MeasureTheory Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open PrimeTorusHaar ZeroOrdinate ActualZeroOrdinate

variable {d : ℕ}

/-- The real line in the unit torus, reduced coordinate by coordinate. -/
def torusLine (α : Fin d → ℝ) : ℝ →+ Torus (Fin d) where
  toFun t i := ((α i * t : ℝ) : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [mul_add]

def orbitSubgroup (α : Fin d → ℝ) : AddSubgroup (Torus (Fin d)) :=
  (torusLine α).range.topologicalClosure

instance orbitSubgroup_compact (α : Fin d → ℝ) : CompactSpace (orbitSubgroup α) :=
  isCompact_iff_compactSpace.mp (torusLine α).range.isClosed_topologicalClosure.isCompact

/-- Haar measure normalized on the whole compact subgroup, including the trivial group. -/
abbrev orbitHaar (α : Fin d → ℝ) : Measure (orbitSubgroup α) :=
  Measure.addHaarMeasure ⊤

instance orbitHaar_probability (α : Fin d → ℝ) : IsProbabilityMeasure (orbitHaar α) :=
  ⟨Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (orbitSubgroup α)))⟩

/-- Average of a continuous function over the coset through x. -/
def orbitProjection (α : Fin d → ℝ) (x : Torus (Fin d)) : C(Torus (Fin d), ℂ) →L[ℂ] ℂ :=
  (LinearMap.mkContinuous (probabilityIntegral (orbitHaar α)) 1
    (fun f => by simpa only [one_mul] using probabilityIntegral_bound (orbitHaar α) f)).comp
      (ContinuousMap.compCLM ℂ ℂ
        (⟨fun y : orbitSubgroup α => y.val + x, continuous_subtype_val.add continuous_const⟩ :
          C(orbitSubgroup α, Torus (Fin d))))

theorem orbitProjection_apply (α : Fin d → ℝ) (x : Torus (Fin d)) (f : C(Torus (Fin d), ℂ)) :
    orbitProjection α x f = ∫ y : orbitSubgroup α, f (y.val + x) ∂orbitHaar α := rfl

theorem character_translate (k : Fin d → ℤ) (x y : Torus (Fin d)) :
    character k (x + y) = character k x * character k y := by
  simp only [character_apply, Pi.add_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add,
    Circle.coe_mul, Finset.prod_mul_distrib]

theorem character_torusLine (α : Fin d → ℝ) (k : Fin d → ℤ) (t : ℝ) :
    character k (torusLine α t) = phase (angularFrequency α k) t := by
  rw [character_apply]
  change (∏ i, fourier (k i) ((α i * t : ℝ) : UnitAddCircle)) = _
  simp_rw [fourier_sample, phase]
  rw [← Complex.exp_sum]
  congr 1
  simp only [angularFrequency, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- No injectivity or rational independence is needed for this orthogonality. -/
theorem orbitProjection_character (α : Fin d → ℝ) (x : Torus (Fin d)) (k : Fin d → ℤ) :
    orbitProjection α x (character k) =
      if angularFrequency α k = 0 then character k x else 0 := by
  rw [orbitProjection_apply]
  by_cases hk : angularFrequency α k = 0
  · have hone (y : orbitSubgroup α) : character k y.val = 1 := by
      have h : ((torusLine α).range : Set (Torus (Fin d))) ⊆ {z | character k z = 1} := by
        rintro _ ⟨t, rfl⟩
        change character k (torusLine α t) = 1
        rw [character_torusLine, hk]
        simp [phase]
      exact closure_minimal h (isClosed_eq (character k).continuous continuous_const) y.property
    simp only [if_pos hk, character_translate, hone, one_mul]
    simp
  · rw [if_neg hk]
    let t := Real.pi / angularFrequency α k
    let y₀ : orbitSubgroup α :=
      ⟨torusLine α t, (torusLine α).range.le_topologicalClosure ⟨t, rfl⟩⟩
    have hneg : character k y₀.val = -1 := by
      change character k (torusLine α t) = -1
      rw [character_torusLine, phase, show angularFrequency α k * t = Real.pi from
        mul_div_cancel₀ _ hk, Complex.exp_pi_mul_I]
    let g := fun y : orbitSubgroup α => character k (y.val + x)
    have hshift (y : orbitSubgroup α) : g (y₀ + y) = -g y := by
      change character k (y₀.val + y.val + x) = -character k (y.val + x)
      rw [add_assoc, character_translate, hneg, neg_one_mul]
    have hi := integral_add_left_eq_self (μ := orbitHaar α) g y₀
    simp only [hshift, integral_neg] at hi
    exact neg_eq_self.mp hi

/-- Fourier inversion and exact cancellation of every constant orbit character. -/
theorem centered_torusLine_eq (α : Fin d → ℝ) (f : C(Torus (Fin d), ℂ))
    (ha : Summable fun k => ‖UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k‖)
    (x : Torus (Fin d)) (t : ℝ) :
    f (torusLine α t + x) - orbitProjection α x f =
      centeredOrbitTest (fun k => UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k *
        character k x) (angularFrequency α) t := by
  let a := UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ)
  let L := ContinuousMap.evalCLM ℂ (M := ℂ) (torusLine α t + x) - orbitProjection α x
  change L f = _
  conv_lhs => rw [← fourierSeries_mFourierCoeff f ha]
  rw [fourierSeries, L.map_tsum (summable_fourierSeries a id ha)]
  apply tsum_congr
  intro k
  rw [map_smul, smul_eq_mul]
  change a k * (character k (torusLine α t + x) - orbitProjection α x (character k)) = _
  rw [character_translate, character_torusLine, orbitProjection_character]
  by_cases hk : angularFrequency α k = 0
  · simp [hk, phase]
  · rw [if_neg hk, if_neg hk, sub_zero, mul_comm (phase _ _), ← mul_assoc]

theorem centered_torusLine_sum (α : Fin d → ℝ) (f : C(Torus (Fin d), ℂ))
    (ha : Summable fun k => ‖UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k‖)
    (x : Torus (Fin d)) (T : ℝ) :
    ActualZeroOrdinate.sum T (fun ρ => f (torusLine α ρ.im + x)) -
        (Ncount 0 T : ℂ) * orbitProjection α x f =
      ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest
        (fun k => UnitAddTorus.mFourierCoeff (f : Torus (Fin d) → ℂ) k * character k x)
        (angularFrequency α) ρ.im) := by
  simp only [sum_eq_copies, ← centered_torusLine_eq α f ha x, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul]

end RiemannResearch.Analysis.GeneralFrequencyFMZ
