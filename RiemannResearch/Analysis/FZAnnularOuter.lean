import RiemannResearch.Analysis.FZAnnularCover
import RiemannResearch.Analysis.FZShiftedMollifierGain
import RiemannResearch.Analysis.FZLatticeMass
import Mathlib.Tactic

/-!
# The converse outer-disk estimate for the actual two-circle sum

Source: user-provided argument. Each distinct zero is charged with its
analytic multiplicity. No hypothesis on distances between zeros is used.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric MeromorphicOn

/-- The outer radius in units of 1 / log T. -/
def outerScale (α : ℝ) := 2 + 1 / α

def annularFactor (K c : ℝ) :=
  ((⌊2 * K⌋ : ℝ) + 1) * Real.exp (c * (K + 1))

def outerRow (α c T z : ℝ) (u : ℂ) :=
  if |α * u.im - (⌊α * u.im - z + 1 / 2⌋ + z)| ≤ α * outerScale α / Real.log T
  then Real.exp (c * Real.log T * |u.re - 1 / 2|) else 0

theorem outerScale_pos {α : ℝ} (ha : 0 < α) : 0 < outerScale α := by
  unfold outerScale
  positivity

theorem annularFactor_nonneg {K : ℝ} (hK : 0 ≤ K) (c : ℝ) : 0 ≤ annularFactor K c := by
  have hh : (0 : ℝ) ≤ ⌊2 * K⌋ := by
    exact_mod_cast (Int.floor_nonneg.mpr (by positivity : 0 ≤ 2 * K))
  unfold annularFactor
  positivity

theorem outerScale_eq {α T : ℝ} (ha : 0 < α) (hT : 1 < T) :
    2 * (1 / Real.log T + halfWidth α T) = outerScale α / Real.log T := by
  have hl := Real.log_pos hT
  unfold halfWidth outerScale
  field_simp

theorem outerRow_nonneg (α c T z : ℝ) (u : ℂ) : 0 ≤ outerRow α c T z u := by
  unfold outerRow
  split <;> positivity

theorem circleGain_le_outer {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hp : (1 : ℂ) ∉ closedBall w (2 * r)) (S : Finset ℂ)
    (hs : ∀ u ∈ closedBall w (2 * r), riemannZeta u = 0 → u ∈ S) :
    circleGain riemannZeta w r / Real.log 2 ≤
      ∑ u ∈ S, (zeroMult u : ℝ) * (if dist u w ≤ 2 * r then 1 else 0) := by
  classical
  let U := closedBall w (2 * r)
  have hf : AnalyticOnNhd ℂ riemannZeta U :=
    fun u hu => analyticAt_riemannZeta (by rintro rfl; exact hp hu)
  let D := divisor riemannZeta U
  have hd : Function.support D ⊆ (S : Set ℂ) := by
    intro u hu
    have hm := D.supportWithinDomain hu
    apply hs u hm
    by_contra hn
    apply hu
    unfold D
    rw [hf.divisor_apply hm, (hf u hm).analyticOrderAt_eq_zero.mpr hn]
    simp
  have hi : Function.support D ⊆ (insert w S : Finset ℂ) :=
    fun u hu => Finset.mem_insert_of_mem (hd hu)
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ)<2)),
    circleGain_eq hr hf (Finset.mem_insert_self w S) hi, Finset.sum_mul]
  let f (u : ℂ) := (D u : ℝ) * annulusWeight w r u
  have he : ∑ u ∈ S, f u = ∑ u ∈ insert w S, f u := by
    apply Finset.sum_subset (Finset.subset_insert _ _)
    intro u _ hu
    have hh : D u = 0 := by
      by_contra hn
      exact hu (hd hn)
    simp [f, hh]
  refine he.ge.trans (Finset.sum_le_sum fun u _ => ?_)
  unfold f D
  by_cases hu : dist u w ≤ 2 * r
  · have hm : u ∈ U := mem_closedBall.mpr hu
    rw [if_pos hu, mul_one, divisor_eq_nat hf hm, Int.cast_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [annulusWeight]
    split
    · exact le_rfl
    rename_i h
    rw [dist_eq_norm'] at h
    rw [Real.log_mul (by norm_num) hr.ne']
    linarith [Real.log_le_log hr (le_of_not_ge h)]
  · have hm : u ∉ U := hu
    rw [if_neg hu, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hm]
    simp

theorem grid_card_le {K x : ℝ} (hK : 0 ≤ K) (s : Finset ℤ)
    (h : ∀ n ∈ s, |x - n| ≤ K) :
    (s.card : ℝ) ≤ (⌊2 * K⌋ : ℝ) + 1 := by
  have hh : s ⊆ Finset.Icc ⌈x - K⌉ ⌊x + K⌋ := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := abs_le.mp (h n hn)
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hl : ⌊x + K⌋ - ⌈x - K⌉ ≤ ⌊2 * K⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le (x + K), Int.le_ceil (x - K)]
  have h0 : 0 ≤ ⌊2 * K⌋ := Int.floor_nonneg.mpr (by positivity)
  have hj := Finset.card_le_card hh
  rw [Int.card_Icc] at hj
  exact_mod_cast (show (s.card : ℤ) ≤ ⌊2 * K⌋ + 1 by omega)

theorem outer_coordinates {T t K : ℝ} {u : ℂ} {n : ℤ} (hl : 0 < Real.log T)
    (hd : dist u (center T t n) ≤ K / Real.log T) :
    |Real.log T * (u.re - 1 / 2) - n| ≤ K ∧ |u.im - t| ≤ K / Real.log T := by
  rw [dist_eq_norm] at hd
  have h := (Complex.abs_re_le_norm _).trans hd
  have h' := (Complex.abs_im_le_norm _).trans hd
  simp only [center, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at h h'
  refine ⟨?_, h'⟩
  rw [show u.re - (1 / 2 + (n : ℝ) / Real.log T) =
      (Real.log T * (u.re - 1 / 2) - n) / Real.log T by field_simp; ring,
    abs_div, abs_of_pos hl] at h
  exact (div_le_div_iff_of_pos_right hl).mp h

set_option maxHeartbeats 800000 in
-- The nested grid sums use both floor uniqueness and real-valued multiplicity bounds.
theorem outer_grid_sum {α c T : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hl : 0 < Real.log T)
    (hw : α * outerScale α / Real.log T < 1 / 2)
    (z : ℝ) (u : ℂ) (s J : Finset ℤ) :
    (∑ j ∈ J, ∑ n ∈ s, Real.exp (c * (|(n : ℝ)| + 1)) *
      (if dist u (center T (node α z j) n) ≤ outerScale α / Real.log T
        then (1 : ℝ) else 0)) ≤ annularFactor (outerScale α) c * outerRow α c T z u := by
  classical
  let K := outerScale α
  let v := α * u.im
  let j₀ := ⌊v - z + 1 / 2⌋
  have hK := outerScale_pos ha
  have h0 := mul_nonneg (annularFactor_nonneg hK.le c) (outerRow_nonneg α c T z u)
  have hv (j n : ℤ) (hd : dist u (center T (node α z j) n) ≤ K / Real.log T) :
      j = j₀ ∧ |v - (j + z)| ≤ α * K / Real.log T := by
    have hy := (outer_coordinates hl hd).2
    have he : |v - (j + z)| ≤ α * K / Real.log T := by
      rw [show v - (j + z) = α * (u.im - node α z j) by
        unfold v node; field_simp, abs_mul, abs_of_pos ha, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hy ha.le
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (he.trans_lt hw)
    exact ⟨(Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm, he⟩
  refine le_trans (b := ∑ j ∈ J, if j = j₀ then
      annularFactor K c * outerRow α c T z u else 0) (Finset.sum_le_sum fun j _ => ?_) ?_
  · let A := s.filter fun n : ℤ => dist u (center T (node α z j) n) ≤ K / Real.log T
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    change ∑ n ∈ A, Real.exp (c * (|(n : ℝ)| + 1)) ≤ _
    rcases A.eq_empty_or_nonempty with he|⟨n, hn⟩
    · rw [he, Finset.sum_empty]
      split
      · exact h0
      · exact le_rfl
    obtain ⟨hj, hv'⟩ := hv j n (Finset.mem_filter.mp hn).2
    rw [if_pos hj, outerRow, if_pos (show |v - (j₀ + z)| ≤ α * K / Real.log T by rwa [← hj])]
    let x := Real.log T * (u.re - 1 / 2)
    have hx (m : ℤ) (hm : m ∈ A) : |x - m| ≤ K :=
      (outer_coordinates hl (Finset.mem_filter.mp hm).2).1
    unfold annularFactor
    rw [mul_assoc]
    refine le_trans (b := ∑ _ ∈ A, Real.exp (c * (K + 1)) *
        Real.exp (c * Real.log T * |u.re - 1 / 2|)) ?_ ?_
    · refine Finset.sum_le_sum fun m hm => ?_
      have hm' : |(m : ℝ)| ≤ K + Real.log T * |u.re - 1 / 2| := by
        have ht := abs_sub_le (m : ℝ) x 0
        rw [sub_zero, sub_zero, abs_sub_comm (m : ℝ) x] at ht
        have he : |x| = Real.log T * |u.re - 1 / 2| := by
          unfold x; rw [abs_mul, abs_of_pos hl]
        linarith [hx m hm]
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hm' hc]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (grid_card_le hK.le A hx) (by positivity)
  · simp only [Finset.sum_ite_eq']
    split
    · exact le_rfl
    · exact h0

/-- Any finite list that contains the zeros in all outer disks is sufficient. -/
theorem annular_sum_le_outer {α c T δ z : ℝ} (ha : 0 < α) (hc : 0 ≤ c)
    (hT : 1 < T) (hw : α * outerScale α / Real.log T < 1 / 2)
    (hs : δ + 2 * (1 / Real.log T + halfWidth α T) < 1 / 2)
    (S : Finset ℂ) (hS : ∀ j ∈ nodes α T z, ∀ n ∈ horizontalGrid T δ, ∀ u : ℂ,
      dist u (center T (node α z j) n) ≤ outerScale α / Real.log T →
      riemannZeta u = 0 → u ∈ S) :
    (∑ j ∈ nodes α T z, annularRow T c δ (node α z j) (halfWidth α T)) ≤
      annularFactor (outerScale α) c * ∑ u ∈ S, (zeroMult u : ℝ) * outerRow α c T z u := by
  classical
  let f (u : ℂ) (j n : ℤ) := Real.exp (c * (|(n : ℝ)| + 1)) *
      (if dist u (center T (node α z j) n) ≤ outerScale α / Real.log T then (1 : ℝ) else 0)
  have hl := Real.log_pos hT
  refine le_trans (b := ∑ j ∈ nodes α T z, ∑ u ∈ S, (zeroMult u : ℝ) *
    ∑ n ∈ horizontalGrid T δ, f u j n) ?_ ?_
  · refine Finset.sum_le_sum fun j hj => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n hn => ?_
    have he := circleGain_le_outer (by unfold halfWidth; positivity)
      (grid_avoids_pole hT hs (t:=node α z j) hn) S (by
        intro u hu
        rw [mem_closedBall, outerScale_eq ha hT] at hu
        exact hS j hj n hn u hu)
    rw [outerScale_eq ha hT] at he
    refine (mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (outer_grid_sum ha hc hl hw z u _ _) (Nat.cast_nonneg _)

end RiemannResearch.Analysis.FZInterval
