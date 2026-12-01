import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Cost of matching two ordered lists in a half-block

Source: ActualHalfPeriodOrdinateMatching.md, proof of matching. Positions
may repeat. Entries added at the right endpoint have zero effect on the
integral of the difference of counts. -/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.HalfBlockMatching

def hit (a v : ℝ) : ℝ := if a < v then 1 else 0

def count {n : ℕ} (x : Fin n → ℝ) (v : ℝ) : ℝ := ∑ i, hit (x i) v

private theorem hit_diff (a b v : ℝ) :
    |hit a v - hit b v| = (Ioc (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) v := by
  by_cases ha : a < v <;> by_cases hb : b < v <;>
    simp [hit, Set.indicator, Set.mem_Ioc, le_of_not_gt, not_le.mpr, *]

private theorem integrated_hit_diff {h a b : ℝ} (hh : 0 ≤ h)
    (ha : a ∈ Icc (0 : ℝ) h) (hb : b ∈ Icc (0 : ℝ) h) :
    (∫ v in (0 : ℝ)..h, |hit a v - hit b v|) = |a-b| := by
  simp_rw [hit_diff]
  rw [intervalIntegral.integral_of_le hh, setIntegral_indicator measurableSet_Ioc]
  have hsub : Ioc (min a b) (max a b) ⊆ Ioc (0 : ℝ) h :=
    Set.Ioc_subset_Ioc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
  rw [Set.inter_eq_right.mpr hsub]
  rw [setIntegral_const, Real.volume_real_Ioc]
  rcases le_total a b with hab | hba
  · simp [min_eq_left hab, max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab),
      sub_nonneg.mpr hab, smul_eq_mul]
  · simp [min_eq_right hba, max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba),
      sub_nonneg.mpr hba, smul_eq_mul]

/-- Sorted ranks cannot cross in opposite directions at the same threshold. -/
private theorem count_diff {n : ℕ} {x y : Fin n → ℝ}
    (hx : Monotone x) (hy : Monotone y) (v : ℝ) :
    |count x v - count y v| = ∑ i, |hit (x i) v - hit (y i) v| := by
  unfold count
  rw [← Finset.sum_sub_distrib]
  by_cases h : ∃ i, x i < v ∧ v ≤ y i
  · obtain ⟨j, hj, hj'⟩ := h
    have hp (i : Fin n) : 0 ≤ hit (x i) v - hit (y i) v := by
      rcases le_total i j with hij | hji
      · have hxi := lt_of_le_of_lt (hx hij) hj
        by_cases hyi : y i < v <;> simp [hit, hxi, hyi]
      · have hyi := not_lt.mpr (hj'.trans (hy hji))
        by_cases hxi : x i < v <;> simp [hit, hxi, hyi]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => hp i))]
    simp_rw [abs_of_nonneg (hp _)]
  · have hn (i : Fin n) : hit (x i) v - hit (y i) v ≤ 0 := by
      by_cases hxi : x i < v
      · have hyi : y i < v := by by_contra! hh; exact h ⟨i,hxi,hh⟩
        simp [hit, hxi, hyi]
      · by_cases hyi : y i < v <;> simp [hit, hxi, hyi]
    rw [abs_of_nonpos (Finset.sum_nonpos (fun i _ => hn i))]
    simp_rw [abs_of_nonpos (hn _), Finset.sum_neg_distrib]

theorem sorted_cost_eq_count_integral {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    (hxb : ∀ i, x i ∈ Icc (0 : ℝ) h) (hyb : ∀ i, y i ∈ Icc (0 : ℝ) h) :
    ∑ i, |x i-y i| = ∫ v in (0 : ℝ)..h, |count x v-count y v| := by
  simp_rw [count_diff hx hy]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integrated_hit_diff hh (hxb _) (hyb _)]
  · intro i _
    simp_rw [hit_diff]
    exact (integrableOn_const (by simp [Real.volume_Ioc]) |>.integrable_indicator
      measurableSet_Ioc).intervalIntegrable

/-- Extend a list of actual positions by right-endpoint dummy entries. -/
def pad {n : ℕ} (x : Fin n → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then x ⟨k,hk⟩ else h

theorem pad_monotone {n : ℕ} {x : Fin n → ℝ} {h : ℝ}
    (hx : Monotone x) (hb : ∀ i, x i ≤ h) : Monotone (pad x h) := by
  intro i j hij
  unfold pad
  split_ifs with hi hj hj
  · exact hx hij
  · exact hb _
  · omega
  · exact le_rfl

private theorem count_padded {n m : ℕ} {x : Fin n → ℝ} (hn : n ≤ m) {h v : ℝ} (hv : v ≤ h) :
    count (fun i : Fin m => pad x h i.val) v = count x v := by
  have he : ∀ k ∈ Finset.Ico n m, hit (pad x h k) v = 0 := by
    intro k hk
    simp [pad, not_lt.mpr (Finset.mem_Ico.mp hk).1, hit, not_lt.mpr hv]
  have hsplit := Finset.sum_range_add_sum_Ico (fun k => hit (pad x h k) v) hn
  rw [Finset.sum_eq_zero he, add_zero] at hsplit
  unfold count
  rw [Fin.sum_univ_eq_sum_range (fun k => hit (pad x h k) v), ← hsplit,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [pad, i.isLt]

theorem padded_cost_eq_count_integral {m n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    (hxb : ∀ i, x i ∈ Icc (0 : ℝ) h) (hyb : ∀ i, y i ∈ Icc (0 : ℝ) h) :
    ∑ k ∈ Finset.range (max m n), |pad x h k - pad y h k| =
      ∫ v in (0 : ℝ)..h, |count x v-count y v| := by
  let X := fun i : Fin (max m n) => pad x h i.val
  let Y := fun i : Fin (max m n) => pad y h i.val
  have hb {k : ℕ} {z : Fin k → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) h) (i : ℕ) :
      pad z h i ∈ Icc (0 : ℝ) h := by
    unfold pad
    split
    · exact hz _
    · exact ⟨hh,le_rfl⟩
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∫ v in (0 : ℝ)..h, |count X v - count Y v| :=
      sorted_cost_eq_count_integral hh ((pad_monotone hx (fun i => (hxb i).2)).comp (fun _ _ hij => hij))
        ((pad_monotone hy (fun i => (hyb i).2)).comp (fun _ _ hij => hij))
        (fun i => hb hxb i.val) (fun i => hb hyb i.val)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hh] at hv
      change |count X v - count Y v| = |count x v - count y v|
      rw [show count X v = count x v from count_padded (le_max_left ..) hv.2,
        show count Y v = count y v from count_padded (le_max_right ..) hv.2]

/-- Averaging the origin of M full periods gives exactly the integral over
their union. The common origin ranges over one whole period. -/
theorem integral_period_origins (M : ℕ) (d : ℝ) (F : ℝ → ℝ)
    (hi : ∀ a b, IntervalIntegrable F volume a b) :
    (∫ θ in (0 : ℝ)..d, ∑ k ∈ Finset.range M, F (θ+k*d)) =
      ∫ a in (0 : ℝ)..(M : ℝ)*d, F a := by
  have hint (k : ℕ) : IntervalIntegrable (fun θ : ℝ => F (θ+k*d)) volume 0 d := by
    simpa using (hi (0+k*d) (d+k*d)).comp_add_right (k*d)
  rw [intervalIntegral.integral_finsetSum (fun k _ => hint k)]
  have step (k : ℕ) : (∫ θ in (0 : ℝ)..d, F (θ+k*d)) =
      ∫ a in (k : ℝ)*d..((k+1 : ℕ) : ℝ)*d, F a := by
    rw [intervalIntegral.integral_comp_add_right]
    simp [add_mul, add_comm]
  simp_rw [step]
  simpa using intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ)*d) (n := M) (fun k _ => hi _ _)

theorem exists_period_origin (M : ℕ) {d C : ℝ} (hd : 0 < d) (hC : 0 < C)
    (F : ℝ → ℝ) (hi : ∀ a b, IntervalIntegrable F volume a b)
    (hb : (∫ a in (0 : ℝ)..(M : ℝ)*d, F a) ≤ C*d) :
    ∃ θ ∈ Icc (0 : ℝ) d, (∑ k ∈ Finset.range M, F (θ+k*d)) ≤ 2*C := by
  by_contra! h
  have hInt (k : ℕ) : IntervalIntegrable (fun θ : ℝ => F (θ+k*d)) volume 0 d := by
    simpa using (hi (0+k*d) (d+k*d)).comp_add_right (k*d)
  have hs : IntervalIntegrable (fun θ => ∑ k ∈ Finset.range M, F (θ+k*d)) volume 0 d := by
    have he : (∑ k ∈ Finset.range M, (fun θ : ℝ => F (θ+k*d))) =
        (fun θ => ∑ k ∈ Finset.range M, F (θ+k*d)) := by ext θ; simp
    rw [← he]
    exact IntervalIntegrable.sum (Finset.range M) (fun k _ => hInt k)
  have hint := intervalIntegral.integral_mono_on hd.le (f := fun _ => 2*C)
    intervalIntegrable_const (g := fun θ => ∑ k ∈ Finset.range M, F (θ+k*d))
    hs (fun θ hθ => (h θ hθ).le)
  rw [integral_period_origins M d F hi, intervalIntegral.integral_const] at hint
  simp only [sub_zero, smul_eq_mul] at hint
  nlinarith only [hb, hint, mul_pos hd hC]

end RiemannResearch.Analysis.HalfBlockMatching
