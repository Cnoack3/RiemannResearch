import RiemannResearch.Analysis.MicroscopicDyadicMoments
import RiemannResearch.Analysis.SievedGUE2
import RiemannResearch.Analysis.MontgomeryFiniteIndexGap
import Mathlib.Tactic

/-! # Truncate the positive dilation weight, keeping the zero-gap atom

On the complete occurrence list a pair contributes a nonnegative weight
bounded by r, supported on distances at most 2r. The truncation cuts both
orientations by chronological rank, including the ranks of coincident
occurrences. No collision or exceptional-set hypothesis is used.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroWindowVariance MontgomeryPositiveGap
open MicroscopicRankCover VerticalDisk DyadicGapVarianceDuality

def pairWeight (h x y : ℝ) :=
  max (2*h - |x-y|) 0 - 3/2 * max (h - |x-y|) 0

theorem pairWeight_bounds {h : ℝ} (hh : 0 ≤ h) (x y : ℝ) :
    0 ≤ pairWeight h x y ∧ pairWeight h x y ≤ h := by
  unfold pairWeight
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (x-y)]

theorem pairWeight_self {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    pairWeight h x x = h/2 := by
  rw [pairWeight, sub_self, abs_zero, sub_zero, sub_zero, max_eq_left (by linarith),
    max_eq_left hh]
  ring

def sineDilation (r : ℝ) := sineWindowEnergy (2*r) - 3/2*sineWindowEnergy r

def observedDilation (T r : ℝ) :=
  unfoldedWindowEnergy T (2*r) - 3/2*unfoldedWindowEnergy T r - sineDilation r

def highDilation (T r : ℝ) :=
  (remainderTrace T (2*r) - highVariance (2*r)) -
    3/2 * (remainderTrace T r - highVariance r)

theorem dilation_transfer {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => observedDilation T r - highDilation T r) atTop (𝓝 0) := by
  have h := (full_defect_transfer (show 0 < 2*r by positivity)).sub
    ((full_defect_transfer hr).const_mul (3/2))
  rw [mul_zero,sub_zero] at h
  apply h.congr
  intro T
  unfold observedDilation highDilation sineDilation
  ring

def rankDilation (T r : ℝ) (J : ℕ) :=
  (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
    if j ≤ i+J ∧ i ≤ j+J then
      pairWeight (r / (Real.log T / (2*Real.pi))) (cutoffOrdinate T i) (cutoffOrdinate T j)
    else 0) / T - sineDilation r

theorem observed_sorted (T r : ℝ) :
    observedDilation T r =
    (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
      pairWeight (r / (Real.log T / (2*Real.pi))) (cutoffOrdinate T i) (cutoffOrdinate T j)) /
      T - sineDilation r := by
  let w := pairWeight (r / (Real.log T / (2*Real.pi)))
  have hs :
      (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
        w (cutoffOrdinate T i) (cutoffOrdinate T j)) =
      (∑ i : Copies T, ∑ j : Copies T, w i.1.1.im j.1.1.im) := by
    calc
      _ = ∑ i ∈ Finset.range (Ncount 0 T), ∑ d : Copies T,
            w (cutoffOrdinate T i) (copyOrdinate T d) :=
        Finset.sum_congr rfl fun i _ => cutoffOrdinate_sum T (w (cutoffOrdinate T i))
      _ = _ := cutoffOrdinate_sum T (fun x => ∑ d : Copies T, w x (copyOrdinate T d))
  rw [hs]
  unfold observedDilation unfoldedWindowEnergy actualPhysicalTriangleEnergy w pairWeight
  rw [← mul_div_assoc (3/2:ℝ) _ T, ← sub_div]
  simp only [mul_div_assoc 2 r, Finset.mul_sum,Finset.sum_sub_distrib]

private theorem dropped_bounds (x : ℕ → ℝ) (i j J : ℕ) {h H : ℝ}
    (hh : 0 ≤ h) (hH : 2*h ≤ H) :
    0 ≤ pairWeight h (x i) (x j) -
        (if j ≤ i+J ∧ i ≤ j+J then pairWeight h (x i) (x j) else 0) ∧
    pairWeight h (x i) (x j) -
        (if j ≤ i+J ∧ i ≤ j+J then pairWeight h (x i) (x j) else 0) ≤
      h * ((if i+J < j ∧ x j - x i ≤ H then (1:ℝ) else 0) +
        (if j+J < i ∧ x i - x j ≤ H then (1:ℝ) else 0)) := by
  obtain ⟨hp,hb⟩ := pairWeight_bounds hh (x i) (x j)
  by_cases hc : j ≤ i+J ∧ i ≤ j+J
  · rw [if_pos hc,sub_self]
    exact ⟨le_rfl,by split_ifs <;> linarith⟩
  rw [if_neg hc,sub_zero]
  refine ⟨hp,?_⟩
  by_cases hdist : |x i - x j| ≤ H
  · have he := abs_le.mp hdist
    by_cases hij : i+J < j
    · rw [if_pos (And.intro hij (by linarith [he.1] : x j - x i ≤ H))]
      split <;> linarith
    · rw [if_pos (And.intro (show j+J < i by omega) he.2)]
      split <;> linarith
  · have hz : pairWeight h (x i) (x j) = 0 := by
      unfold pairWeight
      rw [max_eq_right (by linarith),max_eq_right (by linarith)]
      ring
    rw [hz]
    split_ifs <;> linarith

theorem observed_sub_rank_bounds {T Q r : ℝ} (ht : 1 < T)
    (hr : 0 ≤ r) (hrq : r ≤ Q) (J : ℕ) :
    0 ≤ observedDilation T r - rankDilation T r J ∧
    observedDilation T r - rankDilation T r J ≤ 2*r*actualRankTail T (2*Q) J := by
  let x := cutoffOrdinate T
  let S := Finset.range (Ncount 0 T)
  let L := Real.log T / (2*Real.pi)
  let h := r/L
  let H := 2*Q/L
  let a := fun i j => if i+J < j ∧ x j - x i ≤ H then (1:ℝ) else 0
  let e := fun i j => pairWeight h (x i) (x j) -
    (if j ≤ i+J ∧ i ≤ j+J then pairWeight h (x i) (x j) else 0)
  have hl : 0 < L := div_pos (Real.log_pos ht) (by positivity)
  have ht0 : 0 < T := by linarith
  have hh : 0 ≤ h := div_nonneg hr hl.le
  have hH : 2*h ≤ H := by
    unfold H h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  have hb (i j : ℕ) : 0 ≤ e i j ∧ e i j ≤ h * (a i j + a j i) :=
    dropped_bounds x i j J hh hH
  rw [observed_sorted,rankDilation,sub_sub_sub_cancel_right,← sub_div]
  simp only [← Finset.sum_sub_distrib]
  change 0 ≤ (∑ i ∈ S, ∑ j ∈ S, e i j) / T ∧ (∑ i ∈ S, ∑ j ∈ S, e i j) / T ≤ _
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (hb i j).1) ht0.le
  · calc
      _ ≤ (∑ i ∈ S, ∑ j ∈ S, h * (a i j + a j i)) / T :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (hb i j).2) ht0.le
      _ = (h * ((∑ i ∈ S, ∑ j ∈ S, a i j) + (∑ i ∈ S, ∑ j ∈ S, a i j))) / T := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [show (∑ i ∈ S, ∑ j ∈ S, a j i) = (∑ i ∈ S, ∑ j ∈ S, a i j) from Finset.sum_comm]
      _ = _ := by
        change _ = 2*r*((∑ i ∈ S, ∑ j ∈ S, a i j)/(T*Real.log T/(2*Real.pi)))
        unfold h L
        simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
        ring

/-- One height threshold works simultaneously on a compact width interval
and for every positive neighbor cutoff, at any fixed inverse power. -/
theorem dilation_rank_tail {Q : ℝ} (hq : 0 < Q) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ Q → ∀ J : ℕ, 0 < J →
      0 ≤ observedDilation T r - rankDilation T r J ∧
      observedDilation T r - rankDilation T r J ≤ C*r / (J:ℝ)^p := by
  obtain ⟨C,hC,h⟩ := eventually_rankTail_le_power (show 0 < 2*Q by positivity) p
    (rank_window_moments (by positivity) p)
  refine ⟨C/Q,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T h ht
  intro r hr hrq J hj
  obtain ⟨ha,hb⟩ := observed_sub_rank_bounds ht hr hrq J
  refine ⟨ha,hb.trans ((mul_le_mul_of_nonneg_left (h J hj) (by positivity)).trans ?_)⟩
  have hjp : 0 < (J:ℝ) := by exact_mod_cast hj
  exact le_of_eq (by field_simp)

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
