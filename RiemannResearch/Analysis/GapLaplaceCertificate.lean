/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GapLaplaceTruncation
import RiemannResearch.Analysis.SinePalmLaplaceMarginal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The full exterior and a finite certificate uniform over all orders

Source: user-provided strip argument, with the corner subtracted once.
The common mass in a finite table is monotone. Enlarging the table in
the finite truncation theorem thus removes the restriction on orders.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace
open SinePalmJointGap ActualInfinitePrimeTorus ActualZeroOrdinate

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem mass_nonneg (μ : ProbabilityMeasure Plane) (i j : ℕ) : 0 ≤ mass μ i j :=
  integral_nonneg (cell_nonneg _ _)

/-- Cost of the entire exterior, including both strips. -/
def outside (μ : ProbabilityMeasure Plane) (K : ℕ) : ℝ :=
  lap μ K 0 + lap μ 0 K - lap μ K K

theorem outside_eq (μ : ProbabilityMeasure Plane) (K : ℕ) :
    outside μ K = 1 - total μ (window 0 0 K) := by
  rw [total_eq μ (Nat.zero_le K) (Nat.zero_le K), show lap μ 0 0 = 1 by simp [lap]]
  unfold outside
  ring

/-- A symmetric finite comparison. Only the target needs a tail estimate. -/
def certificate (μ ν : ProbabilityMeasure Plane) (K : ℕ) : ℝ :=
  1 - ∑ p ∈ window 0 0 K, min (mass μ p.1 p.2) (mass ν p.1 p.2)

theorem certificate_eq (μ ν : ProbabilityMeasure Plane) (K : ℕ) :
    certificate μ ν K = deficit μ ν K + outside μ K := by
  rw [outside_eq]
  have h : total μ (window 0 0 K) - deficit μ ν K =
      ∑ p ∈ window 0 0 K, min (mass μ p.1 p.2) (mass ν p.1 p.2) := by
    unfold total deficit
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rcases le_total (mass μ p.1 p.2) (mass ν p.1 p.2) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
  unfold certificate
  linarith

theorem certificate_antitone (μ ν : ProbabilityMeasure Plane) :
    Antitone (certificate μ ν) := by
  intro a b hab
  unfold certificate
  apply sub_le_sub_left
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [window, Finset.mem_product, Finset.mem_Ico] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans_le hab⟩, ⟨hp.2.1, hp.2.2.trans_le hab⟩⟩
  · exact fun _ _ _ => le_min (mass_nonneg _ _ _) (mass_nonneg _ _ _)

/-- No condition on m,n relative to K and no positivity assumption on ν. -/
theorem lap_error_all (μ ν : ProbabilityMeasure Plane) (K m n : ℕ) :
    |lap ν m n - lap μ m n| ≤ certificate μ ν K := by
  let N := max K (max m n)
  apply le_trans _ (certificate_antitone μ ν (show K ≤ N from le_max_left _ _))
  rw [certificate_eq, outside]
  have h := lap_error_le μ ν (show m ≤ N from (le_max_left m n).trans (le_max_right _ _))
    (show n ≤ N from (le_max_right m n).trans (le_max_right _ _))
  linarith

theorem certificate_nonneg (μ ν : ProbabilityMeasure Plane) (K : ℕ) :
    0 ≤ certificate μ ν K :=
  (abs_nonneg _).trans (lap_error_all μ ν K 0 0)

theorem palm_outside_le {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    {K : ℕ} (hK : 0 < K) :
    outside (palm Q) K ≤ 4 * Real.pi ^ 2 / (3 * (K : ℝ) ^ 3) - lap (palm Q) K K := by
  obtain ⟨h, g⟩ := palm_lap_axes hQ hK
  unfold outside
  exact sub_le_sub ((add_le_add h g).trans_eq (by ring)) le_rfl

theorem palm_lap_error {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    (ν : ProbabilityMeasure Plane) {K : ℕ} (hK : 0 < K) (m n : ℕ) :
    |lap ν m n - lap (palm Q) m n| ≤ deficit (palm Q) ν K +
      4 * Real.pi ^ 2 / (3 * (K : ℝ) ^ 3) - lap (palm Q) K K := by
  apply (lap_error_all (palm Q) ν K m n).trans
  rw [certificate_eq, add_sub_assoc]
  exact add_le_add le_rfl (palm_outside_le hQ hK)

private theorem lap_vanish {μ : ProbabilityMeasure Plane} (hp : PositivePair μ) (m n : ℕ) :
    Tendsto (fun k => lap μ m k) atTop (𝓝 0) ∧
    Tendsto (fun k => lap μ k n) atTop (𝓝 0) := by
  have bound (i j : ℕ) (x : Plane) : ‖decay (x 0) ^ i * decay (x 1) ^ j‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (decay_pos _).le _)
      (pow_nonneg (decay_pos _).le _))]
    exact (mul_le_of_le_one_right (pow_nonneg (decay_pos _).le _)
      (decay_pow_le _ _)).trans (decay_pow_le _ _)
  constructor
  · unfold lap
    rw [← integral_zero Plane ℝ (μ := (μ : Measure Plane))]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (lap_integrable μ m k).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (bound m k)) ?_
    filter_upwards [hp] with x hx
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (decay_pos _).le
      (decay_lt hx.2)).const_mul (decay (x 0) ^ m)
  · unfold lap
    rw [← integral_zero Plane ℝ (μ := (μ : Measure Plane))]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (lap_integrable μ k n).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (bound k n)) ?_
    filter_upwards [hp] with x hx
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (decay_pos _).le
      (decay_lt hx.1)).mul_const (decay (x 1) ^ n)

/-- Exact infinite rectangular tails. The axis cases give the two strip
identities and (0,0) gives total mass one. -/
theorem mass_tail_hasSum {μ : ProbabilityMeasure Plane} (hp : PositivePair μ) (m n : ℕ) :
    HasSum (fun p : ℕ × ℕ => if m ≤ p.1 ∧ n ≤ p.2 then mass μ p.1 p.2 else 0)
      (lap μ m n) := by
  let f := fun p : ℕ × ℕ => if m ≤ p.1 ∧ n ≤ p.2 then mass μ p.1 p.2 else 0
  have hf (p) : 0 ≤ f p := by unfold f; split_ifs; exact mass_nonneg _ _ _; exact le_rfl
  obtain ⟨hr, hl⟩ := lap_vanish hp m n
  have hd : Tendsto (fun k => lap μ k k) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => lap_nonneg _ _ _) _ (lap_vanish hp 0 0).2
    intro k
    exact (show Antitone (lap μ k) from antitone_nat_of_succ_le (lap_right _ _)) (Nat.zero_le k)
  have hs (k : ℕ) : ∑ p ∈ window 0 0 k, f p = total μ (window m n k) := by
    unfold f total
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp only [window, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    omega
  have ht : Tendsto (fun k => ∑ p ∈ window 0 0 k, f p) atTop (𝓝 (lap μ m n)) := by
    have he := (((tendsto_const_nhds (x := lap μ m n)).sub hr).sub hl).add hd
    simp only [sub_zero, add_zero] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop n] with k hm hn
    exact ((hs k).trans (total_eq μ hm hn)).symm
  apply hasSum_of_isLUB_of_nonneg _ hf
  constructor
  · rintro _ ⟨s, rfl⟩
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (s.sup Prod.fst), eventually_gt_atTop (s.sup Prod.snd)]
      with k hk hk'
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hf p)
    intro p hp'
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, lt_of_le_of_lt (Finset.le_sup hp') hk⟩,
       Finset.mem_Ico.mpr ⟨Nat.zero_le _, lt_of_le_of_lt (Finset.le_sup hp') hk'⟩⟩
  · intro b hb
    exact le_of_tendsto' ht (fun k => hb ⟨window 0 0 k, rfl⟩)

/-- The exterior is an unordered sum over a countable set. -/
theorem outside_hasSum {μ : ProbabilityMeasure Plane} (hp : PositivePair μ) (K : ℕ) :
    HasSum (fun p : {p // p ∉ window 0 0 K} => mass μ p.val.1 p.val.2) (outside μ K) := by
  have h : HasSum (fun p : ℕ × ℕ => mass μ p.1 p.2) 1 := by
    simpa [show lap μ 0 0 = 1 by simp [lap]] using mass_tail_hasSum hp 0 0
  rw [outside_eq]
  exact (Finset.hasSum_iff_compl (window 0 0 K)).mp h

/-- All positive shortfalls outside the square, even at heights where
there is no complete block. No independence or spacing limit is used. -/
theorem gapTest_exterior_deficit {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    (T : ℝ) {K : ℕ} (hK : 0 < K) :
    (∑' p : {p // p ∉ window 0 0 K},
      max (mass (palm Q) p.val.1 p.val.2 - gapTest T p.val.1 p.val.2) 0) ≤
      4 * Real.pi ^ 2 / (3 * (K : ℝ) ^ 3) - lap (palm Q) K K := by
  have h := outside_hasSum (palm_positive hQ) K
  apply le_trans _ (palm_outside_le hQ hK)
  rw [← h.tsum_eq]
  have he (p : {p // p ∉ window 0 0 K}) :
      max (mass (palm Q) p.val.1 p.val.2 - gapTest T p.val.1 p.val.2) 0 ≤
        mass (palm Q) p.val.1 p.val.2 :=
    max_le (sub_le_self _ (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => cell_nonneg _ _ _))) (mass_nonneg _ _ _)
  exact Summable.tsum_le_tsum he
    (Summable.of_nonneg_of_le (fun _ => le_max_right _ _) he h.summable) h.summable

end RiemannResearch.Analysis.GapLaplace
