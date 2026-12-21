/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GapLaplaceOrder
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Recover a joint law from lower bounds on a geometric mixture

Source: the Compact Orbit neighboring-gap question. Compactify each gap
by its exponential, use Stone-Weierstrass on the closed square, then
invert on the open positive quadrant. No moment bounds are required.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "Box" => unitInterval × unitInterval

def pack (x : Plane) : Box :=
  (⟨decay (x 0), (decay_pos _).le, decay_le _⟩, ⟨decay (x 1), (decay_pos _).le, decay_le _⟩)

@[fun_prop] theorem continuous_pack : Continuous pack := by
  unfold pack
  fun_prop

private def X : C(Box, ℝ) := ⟨fun z => z.1.val, by fun_prop⟩
private def Y : C(Box, ℝ) := ⟨fun z => z.2.val, by fun_prop⟩

private def mon (i j : ℕ) : C(Box, ℝ) := X ^ i * Y ^ j

private def Good (μ ν : ProbabilityMeasure (Box)) (g : C(Box, ℝ)) : Prop :=
  ∀ i j, (∫ z, (g * mon i j) z ∂(ν : Measure (Box))) =
    ∫ z, (g * mon i j) z ∂(μ : Measure (Box))

private theorem box_int (f : C(Box, ℝ)) (μ : ProbabilityMeasure (Box)) :
    Integrable f (μ : Measure (Box)) :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => f.norm_coe_le_norm x)

private def stabilizer (μ ν : ProbabilityMeasure (Box)) : Subalgebra ℝ C(Box, ℝ) where
  carrier := {f | ∀ g, Good μ ν g → Good μ ν (f*g)}
  zero_mem' := by
    intro g _ i j
    simp
  one_mem' := by
    intro g hg
    simpa using hg
  add_mem' := by
    intro a b ha hb g hg i j
    rw [add_mul, add_mul]
    simp only [ContinuousMap.add_apply]
    rw [integral_add (box_int _ _) (box_int _ _),
      integral_add (box_int _ _) (box_int _ _),
      ha g hg i j, hb g hg i j]
  mul_mem' := by
    intro a b ha hb g hg
    rw [mul_assoc]
    exact ha _ (hb _ hg)
  algebraMap_mem' := by
    intro r g hg i j
    rw [mul_assoc]
    change (∫ z, r * (g * mon i j) z ∂(ν : Measure (Box))) =
      ∫ z, r * (g * mon i j) z ∂(μ : Measure (Box))
    rw [integral_const_mul, integral_const_mul, hg i j]

private theorem separates (μ ν : ProbabilityMeasure (Box)) :
    (stabilizer μ ν).SeparatesPoints := by
  have hx : X ∈ stabilizer μ ν := by
    intro g hg i j
    rw [show X * g * mon i j = g * mon (i + 1) j by unfold mon; rw [pow_succ]; ring]
    exact hg _ _
  have hy : Y ∈ stabilizer μ ν := by
    intro g hg i j
    rw [show Y * g * mon i j = g * mon i (j + 1) by unfold mon; rw [pow_succ]; ring]
    exact hg _ _
  intro x y hne
  by_cases h : x.1 = y.1
  · exact ⟨_, ⟨Y, hy, rfl⟩, fun he => hne (Prod.ext h (Subtype.ext he))⟩
  · exact ⟨_, ⟨X, hx, rfl⟩, fun he => h (Subtype.ext he)⟩

private theorem box_equal (μ ν : ProbabilityMeasure (Box)) (h : Good μ ν 1) : ν = μ := by
  have hle (f : C(Box, ℝ)) (ε : ℝ) (he : 0 < ε) :
      |(∫ z, f z ∂(ν : Measure (Box))) - ∫ z, f z ∂(μ : Measure (Box))| ≤ ε := by
    obtain ⟨g, hg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (stabilizer μ ν) (separates μ ν) f (ε/2) (by positivity)
    have heq := g.property 1 h 0 0
    simp only [mon, pow_zero, mul_one] at heq
    have hb (ρ : ProbabilityMeasure (Box)) :
        |(∫ z, (g : C(Box, ℝ)) z ∂(ρ : Measure (Box))) -
          ∫ z, f z ∂(ρ : Measure (Box))| ≤ ε/2 := by
      rw [← integral_sub (box_int _ _) (box_int _ _), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hh := integral_mono (box_int ((g : C(Box, ℝ)) - f) ρ).norm
        (integrable_const (ε/2)) (fun z =>
          (((g : C(Box, ℝ)) - f).norm_coe_le_norm z).trans hg.le)
      simpa only [ContinuousMap.sub_apply, integral_const, probReal_univ, one_smul] using hh
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hb μ)).1, (abs_le.mp (hb μ)).2,
      (abs_le.mp (hb ν)).1, (abs_le.mp (hb ν)).2]
  have ht : Tendsto (fun _ : ℕ => ν) atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
    have e : (∫ z, f z ∂(ν : Measure (Box))) = ∫ z, f z ∂(μ : Measure (Box)) := by
      apply sub_eq_zero.mp
      apply abs_eq_zero.mp
      apply le_antisymm _ (abs_nonneg _)
      exact le_of_forall_pos_le_add fun ε he => by
        rw [zero_add]
        exact hle f.toContinuousMap ε he
    rw [← e]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

private def unpack (z : Box) : Plane :=
  WithLp.toLp 2 ![-Real.log z.1.val, -Real.log z.2.val]

private theorem unpack_pack {μ : ProbabilityMeasure Plane} (hp : PositivePair μ) :
    Measure.map unpack (Measure.map pack (μ : Measure Plane)) = (μ : Measure Plane) := by
  have hm : Measurable unpack := by
    unfold unpack
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    refine measurable_pi_lambda _ fun i => ?_
    fin_cases i
    · change Measurable (fun z : Box => -Real.log z.1.val)
      fun_prop
    · change Measurable (fun z : Box => -Real.log z.2.val)
      fun_prop
  rw [Measure.map_map hm continuous_pack.measurable]
  conv_rhs => rw [← Measure.map_id (μ := (μ : Measure Plane))]
  apply Measure.map_congr
  filter_upwards [hp] with x hx
  ext i
  fin_cases i <;> simp [pack, unpack, decay, max_eq_left hx.1.le, max_eq_left hx.2.le]

/-- A competitor can put mass on the axes or even outside the quadrant.
Domination forces it to be the same strictly positive joint law. -/
theorem eq_of_mass_le {μ ν : ProbabilityMeasure Plane} (hp : PositivePair μ)
    (h : ∀ i j, mass μ i j ≤ mass ν i j) : ν = μ := by
  have heq : Measure.map pack (ν : Measure Plane) = Measure.map pack (μ : Measure Plane) := by
    let M := μ.map continuous_pack.measurable.aemeasurable
    let N := ν.map continuous_pack.measurable.aemeasurable
    suffices hh : N = M from congrArg ProbabilityMeasure.toMeasure hh
    apply box_equal
    intro i j
    rw [one_mul]
    unfold N M
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      integral_map continuous_pack.measurable.aemeasurable
        (mon i j).continuous.aestronglyMeasurable,
      integral_map continuous_pack.measurable.aemeasurable
        (mon i j).continuous.aestronglyMeasurable]
    simpa [mon, X, Y, pack, lap] using lap_eq_of_mass_le hp h i j
  have hq : ∀ᵐ z ∂Measure.map pack (ν : Measure Plane), z.1.val < 1 ∧ z.2.val < 1 := by
    rw [heq, ae_map_iff continuous_pack.measurable.aemeasurable (by measurability)]
    filter_upwards [hp] with x hx
    exact ⟨decay_lt hx.1, decay_lt hx.2⟩
  have hn : PositivePair ν := by
    have ht {x : ℝ} (hx : decay x < 1) : 0 < x := by
      by_contra! hn
      simp [decay, max_eq_right hn] at hx
    filter_upwards [ae_of_ae_map continuous_pack.measurable.aemeasurable hq] with x hx
    exact ⟨ht hx.1, ht hx.2⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [← unpack_pack hn, ← unpack_pack hp, heq]

end RiemannResearch.Analysis.GapLaplace
