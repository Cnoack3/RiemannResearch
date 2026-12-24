/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimePassageCubicCoupling
import Mathlib.Tactic.LinearCombination
import RiemannResearch.Analysis.PrimeMeshPassage
import RiemannResearch.Analysis.PrimePassageColumnSensitivity
import RiemannResearch.Analysis.PrimePassageHaarIncrements
import RiemannResearch.Analysis.PassageTransportCost

/-! # From the angular plan to cubic passage costs

Use the same measure on analytic copies and Haar phases throughout.
The step normalization is sqrt(2/m) and the angular cost is in radians.
This comparison stops at the Haar law.
-/

noncomputable section
open MeasureTheory Filter Zeta23
open scoped NNReal BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage
open PrimeOrbitCosine PrimeTorusHaar ActualZeroOrdinate DyadicZeroWasserstein
open DyadicAngularCoupling Cells ActualPrimeTorusFMZ TensorJackson
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem reward_dist_sq (x y : AddCircle (1 : ℝ)) :
    (haarReward x - haarReward y) ^ 2 ≤ 2 * (2 * Real.pi) ^ 2 * dist x y ^ 2 := by
  have h := firstCosineTest_lipschitz y x
  change |(1 - harmonicCosine 1 y) / (2 * Real.pi) -
      (1 - harmonicCosine 1 x) / (2 * Real.pi)| ≤ dist y x at h
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hpi, dist_comm,
    div_le_iff₀ hpi] at h
  change (Real.sqrt 2 * harmonicCosine 1 x - Real.sqrt 2 * harmonicCosine 1 y) ^ 2 ≤ _
  rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← sq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

variable {n m : ℕ}

private def steps (o : RowOrder) (x : PhaseTorus n m) (i : Fin n) (r : Fin (3 * m)) :=
  haarMeshReward n m o (i, r) x / Real.sqrt m

private theorem steps_row (o : RowOrder) (x : PhaseTorus n m) :
    meshRow (fun r : Fin (3 * m) => overlap m r.val) (steps o x) =
      Cells.row m (fun i r => if hr : r < 3 * m then
        haarMeshReward n m o (i, ⟨r, hr⟩) x else 0) := by
  funext i t
  unfold meshRow Cells.row
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [dif_pos r.isLt, steps]
  ring

private theorem steps_energy (o : RowOrder) (x y : PhaseTorus n m) :
    (∑ i, ∑ r, (steps o x i r - steps o y i r) ^ 2) ≤
      (2 / (m : ℝ)) * radiansSq x y := by
  let e := cellPrimeEquiv n m o
  let g := fun j => dist (x j) (y j) ^ 2
  have he : sqCost (x, y) = ∑ a, g (e a) := (Equiv.sum_comp e g).symm
  rw [radiansSq, he, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => ?_
  rw [steps, steps, ← sub_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  refine (div_le_div_of_nonneg_right (reward_dist_sq (x (e (i, r))) (y (e (i, r))))
    (Nat.cast_nonneg m)).trans_eq ?_
  unfold g
  ring

/-- The constant six comes from three units of physical time and variance
normalization two. The estimate holds in either traversal order. -/
theorem torus_mesh_dist (K : Set (ℝ × ℝ)) [CompactSpace K] (hn : 0 < n) (hm : 0 < m)
    (hc : ∀ z : K, SharedArray.left n z.val.1 ≤ SharedArray.right n z.val.2)
    (o : RowOrder) (x y : PhaseTorus n m) :
    dist (torusField K n m o x) (torusField K n m o y) ≤
      (n : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (6 * radiansSq x y) := by
  have hs : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
  rw [torusField_eq_haarMeshRewards, torusField_eq_haarMeshRewards]
  apply (ContinuousMap.dist_le (by positivity)).2
  intro z
  rw [Real.dist_eq]
  change |(n : ℝ) ^ (1 / 6 : ℝ) * (passage _ _ _ - _ - _) -
    (n : ℝ) ^ (1 / 6 : ℝ) * (passage _ _ _ - _ - _)| ≤ _
  rw [← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, abs_mul,
    abs_of_nonneg hs, ← steps_row o x, ← steps_row o y]
  apply mul_le_mul_of_nonneg_left _ hs
  let a := SharedArray.left n z.val.1
  let b := SharedArray.right n z.val.2
  let h := fun r : Fin (3 * m) => overlap m r.val
  let w := fun r => h r b - h r a
  have hw (r) : w r ≤ 1 := (sub_le_self _ (overlap_mem m r.val a).1).trans (overlap_mem m r.val b).2
  have ht : (∑ r, w r) ≤ 3 * (m : ℝ) := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hw r)).trans_eq ?_
    simp
  have hw0 (r) : 0 ≤ w r := sub_nonneg.mpr (overlap_monotone m _ (hc z))
  have hE : (∑ i, ∑ r, w r * (steps o x i r - steps o y i r) ^ 2) ≤
      (2 / (m : ℝ)) * radiansSq x y := by
    refine le_trans ?_ (steps_energy o x y)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (hw r)
  refine (mesh_passage_energy hn h (fun r => by unfold h overlap; fun_prop)
    (fun r => overlap_monotone _ _) (steps o x) (steps o y) (hc z)).trans ?_
  apply Real.sqrt_le_sqrt
  have hne : (m : ℝ) ≠ 0 := by positivity
  refine (mul_le_mul ht hE (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ =>
    mul_nonneg (hw0 r) (sq_nonneg _)) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- Under any probability plan the radians cost is a genuine finite integral. -/
theorem radians_integrable {ι I : Type*} [Fintype ι] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] (u : I → Torus ι)
    (μ : Measure (I × Torus ι)) [IsProbabilityMeasure μ] :
    Integrable (fun z => radiansSq (u z.1) z.2) μ := by
  have hu : Measurable u := Measurable.of_discrete
  unfold radiansSq
  apply Integrable.const_mul
  apply (integrable_const ((Fintype.card ι : ℝ) / 2)).mono'
  · have he : Measurable (fun z : I × Torus ι => sqCost (u z.1, z.2)) := by
      unfold sqCost
      dsimp only
      fun_prop
    exact he.aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs]
    exact sqCost_le _

/-- Finite mean-square comparison on the actual angular plan. -/
theorem mesh_cost (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] (hn : 0 < n) (hm : 0 < m)
    (hc : ∀ z : K, SharedArray.left n z.val.1 ≤ SharedArray.right n z.val.2)
    (o : RowOrder) {I : Type*} [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (u : I → PhaseTorus n m) (μ : Measure (I × PhaseTorus n m)) (hμ : IsProbabilityMeasure μ) :
    let F := torusField K n m o
    let d := fun z : I × PhaseTorus n m => dist (F (u z.1)) (F z.2)
    Integrable (fun z => d z ^ 2) μ ∧
      (∫ z, d z ^ 2 ∂μ) ≤ 6 * (n : ℝ) ^ (1 / 3 : ℝ) * ∫ z, radiansSq (u z.1) z.2 ∂μ := by
  intro F d
  have hu : Measurable u := Measurable.of_discrete
  have hd : Measurable d := (F.continuous.measurable.comp (hu.comp measurable_fst)).dist
    (F.continuous.measurable.comp measurable_snd)
  have hl (z : I × PhaseTorus n m) :
      d z ^ 2 ≤ 6 * (n : ℝ) ^ (1 / 3 : ℝ) * radiansSq (u z.1) z.2 := by
    have ha : 0 ≤ sqCost (u z.1, z.2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h0 : 0 ≤ 6 * radiansSq (u z.1) z.2 := by unfold radiansSq; positivity
    refine (pow_le_pow_left₀ dist_nonneg (torus_mesh_dist K hn hm hc o (u z.1) z.2) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt h0, ← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg n),
      show (1 / 6 : ℝ) * 2 = 1 / 3 by norm_num]
    ring
  have hi := (radians_integrable u μ).const_mul (6 * (n : ℝ) ^ (1 / 3 : ℝ))
  have hj : Integrable (fun z => d z ^ 2) μ := by
    apply hi.mono' (hd.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hl z
  rw [← integral_const_mul]
  exact ⟨hj, integral_mono hj hi hl⟩

/-- The arithmetic leg retains its two marginals and analytic multiplicities. -/
theorem cubic_mesh_plan (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] (o : RowOrder) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount (1 / 5) T
      let P := firstPrimes (cubicDim n)
      let F := torusField K n (n ^ 3) o
      let d := fun z : Copies T × Torus P => dist (F (actualAngles T P z.1)) (F z.2)
      letI : MeasurableSpace (Copies T) := ⊤
      ∃ μ : Measure (Copies T × Torus P), IsProbabilityMeasure μ ∧
        μ.map Prod.fst = atomLaw Finset.univ
          (fun _ : Copies T => (Ncount 0 T : ℝ≥0)⁻¹) id ∧
        μ.map Prod.snd = haar P ∧ Integrable (fun z => d z ^ 2) μ ∧
        (∫ z, d z ^ 2 ∂μ) ≤ A * (n : ℝ) ^ (13 / 3 : ℝ) * Real.exp (-4 * (n : ℝ) / 3) := by
  obtain ⟨A, hA, h⟩ := cubic_coupling
  refine ⟨18 * A, by positivity, ?_⟩
  filter_upwards [h, SharedArray.compact_duration K,
    (rowCount_tendsto (by norm_num : (0 : ℝ) < 1 / 5)).eventually_gt_atTop 0] with T hT hc hn
  let n := rowCount (1 / 5) T
  let P := firstPrimes (cubicDim n)
  let : MeasurableSpace (Copies T) := ⊤
  let : DiscreteMeasurableSpace (Copies T) := ⟨fun _ => trivial⟩
  obtain ⟨μ, hμ, hf, hs, he⟩ := hT
  have hm := mesh_cost K hn (pow_pos hn 3) (fun z => (hc z).1) o (actualAngles T P) μ hμ
  refine ⟨μ, hμ, hf, hs, hm.1, hm.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 6 * (n : ℝ) ^ (1 / 3 : ℝ))).trans_eq ?_
  rw [cubic_dim, show (13 / 3 : ℝ) = 1 / 3 + (4 : ℕ) by norm_num,
    Real.rpow_add (show 0 < (n : ℝ) by exact_mod_cast hn), Real.rpow_natCast]
  ring

/-- A separate uniform cap. The bound charges the duration once over
all rows, even for a path that changes row in the middle of a column. -/
theorem torus_mesh_cap (K : Set (ℝ × ℝ)) [CompactSpace K] (hn : 0 < n)
    (hm : 0 < m) {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ z : K, SharedArray.left n z.val.1 ≤ SharedArray.right n z.val.2 ∧
      SharedArray.right n z.val.2 - SharedArray.left n z.val.1 ≤ L)
    (o : RowOrder) (x y : PhaseTorus n m) :
    dist (torusField K n m o x) (torusField K n m o y) ≤
      (n : ℝ) ^ (1 / 6 : ℝ) * (2 * Real.sqrt 2 * Real.sqrt m * L) := by
  let X (w : PhaseTorus n m) (i : Fin n) (r : ℕ) :=
    if hr : r < 3 * m then haarMeshReward n m o (i, ⟨r, hr⟩) w else 0
  have hb (w : PhaseTorus n m) (i : Fin n) (r : ℕ) (hr : r ∈ Finset.range (3 * m)) :
      |X w i r| ≤ Real.sqrt 2 := by
    simp only [X, dif_pos (Finset.mem_range.mp hr), haarMeshReward]
    exact haarReward_abs_le _
  have hi (i : Fin n) (u v : ℝ) (huv : u ≤ v) :
      |(Cells.row m (X x) i v - Cells.row m (X x) i u) -
       (Cells.row m (X y) i v - Cells.row m (X y) i u)| ≤
      2 * Real.sqrt 2 * Real.sqrt m * (v - u) := by
    have hm' : (0 : ℝ) < m := by positivity
    have hs := SharedArray.sum_clipped_increment_le (3 * m)
      (mul_le_mul_of_nonneg_left (add_le_add_left huv 1) hm'.le)
    rw [Cells.row_increment_difference, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (Real.sqrt_pos.mpr hm')]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ Finset.range (3 * m), 2 * Real.sqrt 2 * (overlap m r v - overlap m r u) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hw := sub_nonneg.mpr (overlap_monotone m r huv)
        rw [abs_mul, abs_of_nonneg hw]
        apply mul_le_mul_of_nonneg_right _ hw
        exact (abs_sub _ _).trans ((add_le_add (hb x i r hr) (hb y i r hr)).trans_eq
          (two_mul _).symm)
      _ ≤ 2 * Real.sqrt 2 * ((m : ℝ) * (v + 1) - (m : ℝ) * (u + 1)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by
        linear_combination -2 * Real.sqrt 2 * (v - u) * Real.sq_sqrt hm'.le
  have hpos : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
  apply (ContinuousMap.dist_le (by positivity)).2
  intro z
  rw [Real.dist_eq]
  change |(n : ℝ) ^ (1 / 6 : ℝ) * (passage (Cells.row m (X x)) _ _ - _ - _) -
    (n : ℝ) ^ (1 / 6 : ℝ) * (passage (Cells.row m (X y)) _ _ - _ - _)| ≤ _
  rw [← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hpos]
  apply mul_le_mul_of_nonneg_left _ hpos
  refine (passage_stability_of_increment_bound hn _ _ (continuous_row m _) (continuous_row m _)
    (hc z).1 (fun i u v _ huv _ => hi i u v huv)).trans ?_
  exact mul_le_mul_of_nonneg_left (hc z).2 (by positivity)

/-- One plan works for every fixed positive real order, with the same
arithmetic constant. The bound uses the duration cap L=3. -/
theorem cubic_p_plan (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] (o : RowOrder) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount (1 / 5) T
      let P := firstPrimes (cubicDim n)
      let F := torusField K n (n ^ 3) o
      let d := fun z : Copies T × Torus P => dist (F (actualAngles T P z.1)) (F z.2)
      let V := A * (n : ℝ) ^ (13 / 3 : ℝ) * Real.exp (-4 * (n : ℝ) / 3)
      let B := (n : ℝ) ^ (1 / 6 : ℝ) * (2 * Real.sqrt 2 * Real.sqrt (n ^ 3 : ℕ) * 3)
      letI : MeasurableSpace (Copies T) := ⊤
      ∃ μ : Measure (Copies T × Torus P), IsProbabilityMeasure μ ∧
        μ.map Prod.fst = atomLaw Finset.univ
          (fun _ : Copies T => (Ncount 0 T : ℝ≥0)⁻¹) id ∧ μ.map Prod.snd = haar P ∧
        ∀ p : ℝ, 0 < p → Integrable (fun z => d z ^ p) μ ∧
          (∫ z, d z ^ p ∂μ) ≤ if p ≤ 2 then V ^ (p / 2) else B ^ (p - 2) * V := by
  obtain ⟨A, hA, h⟩ := cubic_mesh_plan K o
  refine ⟨A, hA, ?_⟩
  filter_upwards [h, SharedArray.compact_duration K,
    (rowCount_tendsto (by norm_num : (0 : ℝ) < 1 / 5)).eventually_gt_atTop 0] with T hT hc hn
  intro n P F d V B
  let : MeasurableSpace (Copies T) := ⊤
  let : DiscreteMeasurableSpace (Copies T) := ⟨fun _ => trivial⟩
  obtain ⟨μ, hμ, hf, hs, hi, hV⟩ := hT
  refine ⟨μ, hμ, hf, hs, ?_⟩
  intro p hp
  have hu : Measurable (actualAngles T P) := Measurable.of_discrete
  have hd : Measurable d := (F.continuous.measurable.comp (hu.comp measurable_fst)).dist
    (F.continuous.measurable.comp measurable_snd)
  have hd0 (z) : 0 ≤ d z := dist_nonneg
  change Integrable (fun z => d z ^ (2 : ℕ)) μ at hi
  change (∫ z, d z ^ (2 : ℕ) ∂μ) ≤ V at hV
  split_ifs with h2
  · have hr : 0 < p / 2 := by positivity
    have hl := PassageCouplingMoment.small_power (hd.pow_const (2 : ℕ))
      (fun z => sq_nonneg _) hi hr (by linarith)
    have he : (fun z => (d z ^ (2 : ℕ)) ^ (p / 2)) = fun z => d z ^ p := by
      funext z
      rw [← Real.rpow_two, ← Real.rpow_mul (hd0 z), show 2 * (p / 2) = p by ring]
    rw [he] at hl
    exact ⟨hl.1, hl.2.trans (Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) hV hr.le)⟩
  · have hcap (z) : d z ≤ B := torus_mesh_cap K hn (pow_pos hn 3) (by norm_num : (0 : ℝ) ≤ 3)
      hc o (actualAngles T P z.1) z.2
    have hl := PassageCouplingMoment.capped_cost hd hd0 hcap (le_of_not_ge h2) hi
    have hB : 0 ≤ B := by unfold B; positivity
    exact ⟨hl.1, hl.2.trans (mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg hB _))⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.torus_mesh_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torus_mesh_dist

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.mesh_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mesh_cost

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.cubic_mesh_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_mesh_plan

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.torus_mesh_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torus_mesh_cap

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.cubic_p_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_p_plan

end RiemannResearch.Analysis.PrimePhasePassage
