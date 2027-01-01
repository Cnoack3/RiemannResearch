import RiemannResearch.Analysis.TwoPrimeContourProfile
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Strict growth of the critical-line contour cost

At a real rescaled direction with (x+3)/(x+2) = (4/3)^(1/(2n+1))
the profiles for orders n+1 and n+2 have strictly opposite signs.
This gives an open set of positive extra area at every step.
-/

noncomputable section
open Metric MeasureTheory
open scoped ENNReal
namespace RiemannResearch.Analysis.TwoPrimeContour

private theorem line_step_subset (m : ℕ) :
    profileRegion True m ⊆ profileRegion True (m + 1) := by
  intro w hw
  refine ⟨hw.1, ?_⟩
  have hu := hw.1 trivial
  have hlt : ‖w + 2‖^2 < ‖w + 3‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    norm_num
    nlinarith
  have h := hw.2
  simp only [areaProfile, if_true, sub_neg] at h ⊢
  rw [pow_succ (‖w + 2‖^2) m, pow_succ (‖w + 3‖^2) m, ← mul_assoc, ← mul_assoc (3 * _)]
  exact (mul_le_mul_of_nonneg_right h.le (sq_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt (by positivity) h))

private theorem line_step_witness (n : ℕ) :
    ∃ w : ℂ, 0 < w.re ∧ 0 < areaProfile True (n + 1) w ∧
      areaProfile True (n + 2) w < 0 := by
  let d := diskRatio (2*n+1)
  have hd : 1 < d := one_lt_diskRatio (Nat.succ_pos _)
  have hp : d^(2*n+1) = 4/3 := diskRatio_pow (Nat.succ_pos _)
  have hle : d ≤ 4 / 3 := by
    rw [← hp]
    exact (pow_one d).symm.le.trans (pow_le_pow_right₀ hd.le (Nat.succ_pos _))
  let t := 1 / (d - 1)
  have ht : 2 < t := (lt_div_iff₀ (by linarith : 0 < d - 1)).mpr (by linarith)
  have ht' : t + 1 = d * t := by
    have he : (d - 1) * t = 1 := mul_one_div_cancel (by linarith : d - 1 ≠ 0)
    linarith
  let w : ℂ := ((t - 2 : ℝ) : ℂ)
  have hx : w.re + 2 = t := sub_add_cancel t 2
  have hy : w.re + 3 = d * t := by linarith
  have h2 : ‖w + 2‖^2 = t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [show w.im = 0 by simp [w], hx]
    ring
  have h3 : ‖w + 3‖^2 = (d*t)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [show w.im = 0 by simp [w], hy]
    ring
  have hw (k : ℕ) : areaProfile True (k + 1) w =
      ((d*t)^2 * (t^2)^(k+1)) * (4 - 3*(d^2)^k) := by
    simp only [areaProfile, if_true, hx, hy, h2, h3, mul_pow, pow_succ]
    ring
  have hl : (d^2)^n < 4 / 3 := by
    rw [← hp, ← pow_mul]
    exact pow_lt_pow_right₀ hd (Nat.lt_succ_self _)
  have hu : 4 / 3 < (d^2)^(n+1) := by
    rw [← hp, ← pow_mul]
    exact pow_lt_pow_right₀ hd (by omega)
  have hpos : 0 < t := by linarith
  have hd' : 0 < d := by linarith
  refine ⟨w, by linarith, ?_, ?_⟩
  · rw [hw n]
    exact mul_pos (by positivity) (by linarith)
  · rw [hw (n+1)]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

private theorem larger_area_of_open {S T : Set ℂ}
    (hS : volume S ≠ ∞) (hT : volume T ≠ ∞)
    (hsub : S ⊆ T) {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty)
    (hdis : Disjoint S U) (hU : U ⊆ T) : volume.real S < volume.real T := by
  have hu' : volume U ≠ ∞ := ne_top_of_le_ne_top hT (measure_mono hU)
  have hh := measureReal_mono (μ := volume) (Set.union_subset hsub hU) hT
  rw [measureReal_union hdis ho.measurableSet hS hu'] at hh
  have hpos : 0 < volume.real U := ENNReal.toReal_pos (ho.measure_pos volume hu).ne' hu'
  linarith

theorem line_profile_strict {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    profileArea True m < profileArea True n := by
  have hs : StrictMono (fun i : ℕ => profileArea True (i + 1)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    let U := {w : ℂ | 0 < w.re ∧ 0 < areaProfile True (i+1) w ∧ areaProfile True (i+2) w < 0}
    have ho : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const (continuous_areaProfile True (i+1))).inter
          (isOpen_lt (continuous_areaProfile True (i+2)) continuous_const))
    refine larger_area_of_open (profileRegion_finite True (Nat.succ_pos i))
      (profileRegion_finite True (Nat.succ_pos (i+1))) (line_step_subset _) ho
      (line_step_witness i) ?_ ?_
    · exact Set.disjoint_left.mpr fun w hw hu => hw.2.not_gt hu.2.1
    · exact fun w hw => ⟨fun _ => hw.1.le, hw.2.2⟩
  have ht := hs (show m - 1 < n - 1 by omega)
  simpa only [Nat.sub_add_cancel hm, Nat.sub_add_cancel (hm.trans hmn.le)] using ht

private theorem line_to_off (m : ℕ) : profileRegion True (m+1) ⊆ profileRegion False m := by
  intro w hw
  have hu := hw.1 trivial
  have ha : 0 < (w.re + 2)^2 := by positivity
  have hb : 0 < (w.re + 3)^2 := by positivity
  have hX : 0 < ‖w + 2‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
    nlinarith [sq_nonneg w.im]
  have hxy : (w.re + 2)^2 * ‖w + 3‖^2 ≤ (w.re + 3)^2 * ‖w + 2‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right
      (show (w.re + 2)^2 ≤ (w.re + 3)^2 by linarith) (sq_nonneg w.im)]
  have hh := hw.2
  simp only [areaProfile, if_true, sub_neg, pow_succ _ m] at hh
  refine ⟨fun h => h.elim, ?_⟩
  simp only [areaProfile, if_false, sub_neg]
  apply lt_of_mul_lt_mul_left _ (mul_pos hb hX).le
  linarith only [hh, mul_le_mul_of_nonneg_right hxy (show 0 ≤ 3 * (‖w + 3‖^2)^m by positivity)]

theorem line_profile_one : profileArea True 1 = 0 := by
  have he : profileRegion True 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have ht := (line_to_off 0 hw).2
    norm_num [areaProfile] at ht
  simp [profileArea, he]

theorem line_profile_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 < profileArea True (m+1) ∧ profileArea True (m+1) < profileArea False m := by
  refine ⟨line_profile_one ▸ line_profile_strict (by decide : 1 ≤ 1) (by omega : 1 < m+1), ?_⟩
  let U := {w : ℂ | w.re < 0 ∧ areaProfile False m w < 0}
  have ho : IsOpen U :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_areaProfile False m) continuous_const)
  have hu : U.Nonempty := by
    refine ⟨-2, ?_, ?_⟩
    · norm_num
    · rw [areaProfile, if_neg (by simp : ¬False), neg_add_cancel,
        show (-2 : ℂ) + 3 = 1 by norm_num]
      norm_num [zero_pow (Nat.ne_of_gt hm)]
  refine larger_area_of_open (profileRegion_finite True (Nat.succ_pos m))
    (profileRegion_finite False hm) (line_to_off m) ho hu ?_ ?_
  · exact Set.disjoint_left.mpr fun w hw hu' => hu'.1.not_ge (hw.1 trivial)
  · exact fun w hw => ⟨fun h => h.elim, hw.2⟩

run_cmd do
  for decl in [``line_profile_strict, ``line_profile_one, ``line_profile_bounds] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected transitive axiom: {ax}"

end RiemannResearch.Analysis.TwoPrimeContour
