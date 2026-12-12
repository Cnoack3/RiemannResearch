import RiemannResearch.Analysis.ReflectedPassagePressure
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Participation of the exponentially tilted passage weights

For normalized weights p the ratio N ∑ p² is the population size divided by
the effective sample size. At any superlogarithmic tilt, failure of RH forces
this ratio to tend to infinity. The test compares only two partition sums
and allows arbitrarily large gaps between the successful heights.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

def edgeUniformSquare (order : RowOrder) (n : ℕ) (T : ℝ) : ℝ :=
  (∑ c : Copies T, passageDisplacement order n c.1.1 ^ 2) / (Ncount 0 T : ℝ)

def edgeParticipation (order : RowOrder) (n : ℕ) (T t : ℝ) : ℝ :=
  (Ncount 0 T : ℝ) * edgePartition order n T (2 * t) / edgePartition order n T t ^ 2

private theorem participation_partition_pos (order : RowOrder) (n : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) (t : ℝ) : 0 < edgePartition order n T t := by
  obtain ⟨c⟩ : Nonempty (Copies T) := Fintype.card_pos_iff.mp (by rw [card_copies]; exact hN)
  exact (Real.exp_pos _).trans_le (Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Copies T => Real.exp (t * passageDisplacement order n j.1.1))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ c))

/-- Finite Cauchy–Schwarz, with the same occurrence labels at both tilts. -/
theorem edgeTiltMean_sq_le_participation (order : RowOrder) (n : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) (t : ℝ) :
    edgeTiltMean order n T t ^ 2 ≤ edgeParticipation order n T t * edgeUniformSquare order n T := by
  let d (c : Copies T) := passageDisplacement order n c.1.1
  let w (c : Copies T) := Real.exp (t * d c)
  let Z := edgePartition order n T t
  let N : ℝ := Ncount 0 T
  have hZ : 0 < Z := participation_partition_pos order n hN t
  have hN' : 0 < N := Nat.cast_pos.mpr hN
  have hw : (∑ c, w c ^ 2) = edgePartition order n T (2 * t) := by
    unfold edgePartition
    apply Finset.sum_congr rfl
    intro c _
    change Real.exp (t * d c) ^ 2 = Real.exp (2 * t * d c)
    rw [sq, ← Real.exp_add, two_mul t, add_mul]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w d
  rw [hw] at hs
  change ((∑ c, w c * d c) / Z)^2 ≤
    N * edgePartition order n T (2 * t) / Z^2 * ((∑ c, d c^2) / N)
  rw [div_pow]
  apply (div_le_div_of_nonneg_right hs (sq_nonneg Z)).trans_eq
  field_simp

theorem edgeUniformSquare_tendsto (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun T => edgeUniformSquare order (n T) T) atTop (𝓝 0) := by
  have hv : ∀ᶠ T : ℝ in atTop, 0 ≤ (0:ℝ) ∧
      (0:ℝ) ≤ (4 / 3) * Real.log T + 0 * Real.sqrt (Real.log T) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    rw [zero_mul, add_zero]
    exact ⟨le_rfl,mul_nonneg (by norm_num) (Real.log_nonneg hT)⟩
  have h := edgeTiltMoment_ingham order (hn.eventually_gt_atTop 0) (fun _ => 0) 0 hv
    (p := ((2 : ℕ) : ℝ)) (by norm_num)
  simpa only [edgeUniformSquare, edgePartition, zero_mul, Real.exp_zero, one_mul,
    edge_copy_sum_one, Real.rpow_natCast] using h

/-- Every fixed bound is eventually violated if a single off-line zero exists. -/
theorem edgeParticipation_atTop (order : RowOrder) {n : ℝ → ℕ} (hn : Tendsto n atTop atTop)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (h : ¬ RiemannHypothesis) :
    Tendsto (fun T => edgeParticipation order (n T) T (u T * Real.log (Ncount 0 T)))
      atTop atTop := by
  have hd : 0 < maximalDisplacement :=
    lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp h))
  refine tendsto_atTop.2 fun B => ?_
  have hgap := ((edgeTiltMean_maximal order hn hu).pow 2).sub
    ((edgeUniformSquare_tendsto order hn).const_mul B)
  rw [mul_zero,sub_zero] at hgap
  filter_upwards [hgap.eventually (Ioi_mem_nhds (sq_pos_of_pos hd)), eventually_count_pos]
    with T hT hN
  let t := u T * Real.log (Ncount 0 T)
  change 0 < edgeTiltMean order (n T) T t ^ 2 - B * edgeUniformSquare order (n T) T at hT
  have ha : 0 ≤ edgeUniformSquare order (n T) T :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  apply le_of_not_gt
  intro hlt
  exact (sub_pos.mp hT).not_ge ((edgeTiltMean_sq_le_participation order (n T) hN t).trans
    (mul_le_mul_of_nonneg_right hlt.le ha))

theorem edgePartition_eq_count_of_RH (order : RowOrder) {n : ℕ}
    (hn : 0 < n) (T t : ℝ) (h : RiemannHypothesis) :
    edgePartition order n T t = (Ncount 0 T : ℝ) := by
  have hd (c : Copies T) : passageDisplacement order n c.1.1 = 0 :=
    le_antisymm (((passageDisplacement_le order hn _).trans
      (displacement_le_maximal c.1.2)).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h))
      (passageDisplacement_nonneg _ _ _)
  simp only [edgePartition,hd,mul_zero,Real.exp_zero,edge_copy_sum_one]

/-- At cofinally many heights at least half the population must remain
effective. Under RH all the weights coincide exactly. -/
theorem cofinal_edgeParticipation_iff_RH (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) :
    (∃ᶠ T : ℝ in atTop,
      (Ncount 0 T : ℝ) * edgePartition order (n T) T (2 * (u T * Real.log (Ncount 0 T))) ≤
        2 * edgePartition order (n T) T (u T * Real.log (Ncount 0 T)) ^ 2) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    by_contra hneg
    obtain ⟨T,hb,ht,hN⟩ := (h.and_eventually
      (((edgeParticipation_atTop order hn hu hneg).eventually_gt_atTop 2).and
        eventually_count_pos)).exists
    have hp := participation_partition_pos order (n T) hN (u T * Real.log (Ncount 0 T))
    exact ht.not_ge ((div_le_iff₀ (pow_pos hp 2)).mpr hb)
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [hn.eventually_gt_atTop 0] with T hi
    rw [edgePartition_eq_count_of_RH order hi T _ h,edgePartition_eq_count_of_RH order hi T _ h]
    linarith only [sq_nonneg (Ncount 0 T : ℝ)]

#print axioms edgeTiltMean_sq_le_participation
#print axioms edgeParticipation_atTop
#print axioms cofinal_edgeParticipation_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
