import RiemannResearch.Analysis.AnalyticCircleSquareBounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic

/-!
# Simultaneous disk estimates for sampled holomorphic functions

This is the analytic localization step for the discrepancy problem in Ford,
Soundararajan and Zaharescu, arXiv:0805.2745, Conjecture 1. Its motivation
is Li and Radziwiłł, arXiv:1208.2684, Theorem 3. Only a common-shift
mean square appears on the input side. The output controls a different
argument for every sample, even one chosen after seeing all the levels.
-/

noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

open AnalyticCircleSquareBounds

/-- The equality keeps the full sum of boundary energies before estimation. -/
theorem simultaneous_average {ι : Type*} (J : Finset ι) (f : ι → ℂ → ℂ)
    {c : ℂ} {r : ℝ} (hf : ∀ j ∈ J, ContinuousOn (f j) (sphere c |r|)) :
    ∑ j ∈ J, circleAverage (fun z => ‖f j z‖ ^ 2) c r =
      circleAverage (fun z => ∑ j ∈ J, ‖f j z‖ ^ 2) c r := by
  exact (circleAverage_fun_sum (f := fun j z => ‖f j z‖ ^ 2)
    (fun j hj => ((hf j hj).norm.pow 2).circleIntegrable')).symm

/-- Doubling the radius costs four in mean square. -/
theorem simultaneous_disk {ι : Type*} (J : Finset ι) (f : ι → ℂ → ℂ)
    {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : ∀ j ∈ J, AnalyticOnNhd ℂ (f j) (closedBall c (2 * r)))
    (hb : ∀ z ∈ sphere c (2 * r), (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ B) :
    ∃ U : ι → ℝ, (∀ j ∈ J, 0 ≤ U j ∧ ∀ w ∈ closedBall c r, ‖f j w‖ ^ 2 ≤ U j) ∧
      ∑ j ∈ J, U j ≤ 4 * B := by
  have he : |2 * r| = 2 * r := abs_of_pos (by positivity)
  have hc (j) (hj : j ∈ J) : ContinuousOn (f j) (sphere c |2 * r|) := by
    rw [he]
    exact (hf j hj).continuousOn.mono sphere_subset_closedBall
  refine ⟨fun j => 4 * circleAverage (fun z => ‖f j z‖ ^ 2) c (2 * r), ?_, ?_⟩
  · intro j hj
    refine ⟨mul_nonneg (by norm_num) (circleAverage_nonneg_of_nonneg
      (fun _ _ => sq_nonneg _)), fun w hw => ?_⟩
    have hd : DiffContOnCl ℂ (f j) (ball c |2 * r|) := by
      rw [he]
      exact ⟨(hf j hj).differentiableOn.mono ball_subset_closedBall,
        (hf j hj).continuousOn.mono closure_ball_subset_closedBall⟩
    have h := sq_norm_le_circleAverage_innerDisk (R := 2 * r) hr.le (by linarith) hd hw
    rwa [show (2 * r / (2 * r-r))^2 = 4 by field_simp; ring] at h
  · rw [← Finset.mul_sum, simultaneous_average J f hc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hcont : ContinuousOn (fun z => ∑ j ∈ J, ‖f j z‖ ^ 2) (sphere c |2 * r|) :=
      continuousOn_finsetSum J (fun j hj => (hc j hj).norm.pow 2)
    exact (circleAverage_mono hcont.circleIntegrable' continuousOn_const.circleIntegrable'
      (f₂ := fun _ => B) (by rw [he]; exact hb)).trans_eq (circleAverage_const B c (2 * r))

def diskFactor (g : ℝ) := 4 * (1 - Real.exp (-g))⁻¹

theorem diskFactor_pos {g : ℝ} (hg : 0 < g) : 0 < diskFactor g := by
  have hp : 0 < 1 - Real.exp (-g) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold diskFactor
  positivity

/-- A finite family with geometric costs controls every choice of one
disk and one interior point at each index. -/
theorem squared_disk_family {ι : Type*} (J : Finset ι) (f : ι → ℂ → ℂ)
    (c : ℕ → ℂ) (r a : ℕ → ℝ) (N : ℕ) {g B : ℝ} (hg : 0 < g) (hB : 0 ≤ B)
    (hr : ∀ n, 0 < r n)
    (hf : ∀ n < N, ∀ j ∈ J, AnalyticOnNhd ℂ (f j) (closedBall (c n) (2 * r n)))
    (hb : ∀ n < N, ∀ z ∈ sphere (c n) (2 * r n),
      (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ B * Real.exp (-g * n - 2 * a n)) :
    ∃ A : ι → ℝ, (∀ j ∈ J, 1 ≤ A j ∧ ∀ n < N, ∀ w ∈ closedBall (c n) (r n),
      (‖f j w‖ * Real.exp (a n)) ^ 2 ≤ A j) ∧
      ∑ j ∈ J, A j ≤ (J.card : ℝ) + diskFactor g * B := by
  classical
  have hu (n : ℕ) : ∃ U : ι → ℝ, n < N →
      (∀ j ∈ J, 0 ≤ U j ∧ ∀ w ∈ closedBall (c n) (r n), ‖f j w‖ ^ 2 ≤ U j) ∧
      ∑ j ∈ J, U j ≤ 4 * (B * Real.exp (-g * n - 2 * a n)) := by
    by_cases hn : n < N
    · obtain ⟨U,h⟩ := simultaneous_disk J f (hr n) (hf n hn) (hb n hn)
      exact ⟨U, fun _ => h⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose U hU using hu
  let V (n : ℕ) (j : ι) := Real.exp (2*a n) * U n j
  have hv (j) (hj : j ∈ J) (n) (hn : n ∈ Finset.range N) : 0 ≤ V n j :=
    mul_nonneg (Real.exp_pos _).le (((hU n (Finset.mem_range.mp hn)).1 j hj).1)
  refine ⟨fun j => 1 + ∑ n ∈ Finset.range N, V n j, ?_, ?_⟩
  · intro j hj
    refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg (hv j hj)), ?_⟩
    intro n hn w hw
    have hv' : V n j ≤ ∑ k ∈ Finset.range N, V k j :=
      Finset.single_le_sum (hv j hj) (Finset.mem_range.mpr hn)
    have hs : (‖f j w‖ * Real.exp (a n))^2 ≤ V n j := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, ← two_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (((hU n hn).1 j hj).2 w hw) (Real.exp_pos _).le
    exact (hs.trans hv').trans (le_add_of_nonneg_left zero_le_one)
  · rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    apply add_le_add_right
    calc
      _ ≤ ∑ n ∈ Finset.range N, 4 * B * Real.exp (-g * n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [V, ← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (hU n (Finset.mem_range.mp hn)).2
          (Real.exp_pos _).le).trans_eq ?_
        rw [show Real.exp (2*a n) * (4 * (B * Real.exp (-g * n - 2 * a n))) =
          4*B*(Real.exp (2*a n)*Real.exp (-g*n-2*a n)) by ring, ← Real.exp_add]
        ring_nf
      _ ≤ _ := by
        have hq : Real.exp (-g) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hx : ∑ n ∈ Finset.range N, Real.exp (-g*n) ≤ (1 - Real.exp (-g))⁻¹ := by
          simp_rw [mul_comm (-g), Real.exp_nat_mul]
          exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).sum_le_tsum _
            (fun _ _ => by positivity)).trans_eq (tsum_geometric_of_lt_one (Real.exp_pos _).le hq)
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4*B)).trans_eq
          (by unfold diskFactor; ring)

/-- The unsquared estimate used for small tilts. -/
theorem disk_family {ι : Type*} (J : Finset ι) (f : ι → ℂ → ℂ)
    (c : ℕ → ℂ) (r a : ℕ → ℝ) (N : ℕ) {g B : ℝ} (hg : 0 < g) (hB : 0 ≤ B)
    (hr : ∀ n, 0 < r n)
    (hf : ∀ n < N, ∀ j ∈ J, AnalyticOnNhd ℂ (f j) (closedBall (c n) (2 * r n)))
    (hb : ∀ n < N, ∀ z ∈ sphere (c n) (2 * r n),
      (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ B * Real.exp (-g * n - 2 * a n)) :
    ∃ A : ι → ℝ, (∀ j ∈ J, 1 ≤ A j ∧ ∀ n < N, ∀ w ∈ closedBall (c n) (r n),
      ‖f j w‖ * Real.exp (a n) ≤ A j) ∧
      ∑ j ∈ J, A j ≤ (J.card : ℝ) + diskFactor g * B := by
  obtain ⟨A, ha, hb'⟩ := squared_disk_family J f c r a N hg hB hr hf hb
  refine ⟨A, fun j hj => ⟨(ha j hj).1, ?_⟩, hb'⟩
  intro n hn w hw
  nlinarith only [(ha j hj).1, (ha j hj).2 n hn w hw,
    sq_nonneg (‖f j w‖ * Real.exp (a n) - 1)]

/-- Vector maximum principle with the sum of squares as the monitored quantity. -/
theorem square_maximum {ι : Type*} (J : Finset ι) (f : ι → ℂ → ℂ)
    {S : Set ℂ} (hs : Bornology.IsBounded S)
    (hf : ∀ j ∈ J, AnalyticOnNhd ℂ (f j) (closure S))
    {B : ℝ} (hb : ∀ z ∈ frontier S, (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ B)
    {w : ℂ} (hw : w ∈ closure S) : (∑ j ∈ J, ‖f j w‖ ^ 2) ≤ B := by
  let p (z : ℂ) := ∑ j ∈ J, conj (f j w) * f j z
  have hp : AnalyticOnNhd ℂ p (closure S) := by
    intro x hx
    exact Finset.analyticAt_fun_sum _ fun j hj =>
      analyticAt_const.mul (hf j hj x hx)
  have ht (z) (hz : z ∈ frontier S) :
      ‖p z‖ ≤ ((∑ j ∈ J, ‖f j w‖ ^ 2) + B) / 2 := by
    have he := norm_sum_le J (fun j => conj (f j w) * f j z)
    have hle : (∑ j ∈ J, ‖conj (f j w) * f j z‖) ≤
        ∑ j ∈ J, (‖f j w‖ ^ 2 + ‖f j z‖ ^ 2) / 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖f j w‖ - ‖f j z‖)]
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hle
    exact he.trans (hle.trans (by linarith [hb z hz]))
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hs
    hp.differentiableOn.diffContOnCl ht hw
  have heq : p w = ((∑ j ∈ J, ‖f j w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg
    (fun _ _ => sq_nonneg _))] at h
  linarith

end RiemannResearch.Analysis.FZInterval
