/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HarmonicSuccessorModes
import RiemannResearch.Analysis.HarmonicFejerBackground
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.FixedBandGapModes
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.RH.ParetoPalmModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Moment separation for the arithmetic successor

Source: cubic and quartic tests suggested in the Pareto–Haar question.
The argument uses only the existing mean gap theorem and works for every
finite product, with arbitrary repetitions of the coordinates.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open ParetoGap ActualOrdinatePath FejerFrequencyGrid
open RiemannResearch.RH.Pareto.ResidueMellin (mode)
open InfiniteDyadicPrimePath (count count_atTop)

theorem zero_mode_deficit {y : ℝ} (hy : 0 ≤ y) :
    |1 - mode 0 y| ≤ Real.pi / Real.sqrt 3 * y := by
  have hh : 0 ≤ Real.pi / Real.sqrt 3 * y := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (mode_unit 0 y).2)]
  rcases le_total (Real.pi / Real.sqrt 3 * y) 1 with h|h
  · have he : (Real.pi / Real.sqrt 3 * y)^2 = (Real.pi*y)^2 / 3 := by
      rw [div_mul_eq_mul_div,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hx := mul_le_mul_of_nonneg_left h hh
    rw [← sq,he,mul_one] at hx
    simp only [mode,Int.cast_zero,sub_zero]
    exact (sinc_sq_complement_le _).trans hx
  exact (sub_le_self _ (mode_unit 0 y).1).trans h

/-- All mixed powers are included, since the offsets can repeat. -/
theorem zero_lower {d : ℕ} (r : Fin d → ℤ) {b : ℝ} (hb : 0 < b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1 - Real.pi / Real.sqrt 3 * b * d - ε ≤
      frequencies b r (actualLaw T) (fun _ => 0) := by
  have hu := (tendsto_finsetSum Finset.univ (fun i _ => mean_gap (r i))).const_mul
    (Real.pi / Real.sqrt 3 * b)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hu
  filter_upwards [hu.eventually_lt_const (lt_add_of_pos_right _ he),
    count_atTop.eventually_gt_atTop 0,eventually_gt_atTop (1:ℝ)] with T ht hc hT
  have hm : mean T (fun _ => 1) ≤ averages r (fun _ => 0) (exactMode b) T +
      Real.pi / Real.sqrt 3 * b * ∑ i, mean T (fun j => realGap T j (r i)) := by
    rw [averages,← mean_sum T (fun i j => realGap T j (r i)),← mean_mul,← mean_add]
    apply mean_mono
    intro j _
    have hg (i : Fin d) : |exactMode b T 0 j (r i)| ≤ 1 := by
      have h := mode_unit 0 (b * realGap T j (r i))
      exact (abs_of_nonneg h.1).le.trans h.2
    have hp := product_bound Finset.univ (fun _ : Fin d => (1:ℝ))
      (fun i => exactMode b T 0 j (r i)) 1 le_rfl (by simp) hg
    simp only [Finset.prod_const_one,one_pow,one_mul] at hp
    rw [add_comm,← sub_le_iff_le_add,Finset.mul_sum]
    apply ((le_abs_self _).trans hp).trans
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc]
    exact zero_mode_deficit (mul_nonneg hb.le
      (mul_nonneg (positive_scale hT).le (edgeGap_nonneg T j (r i))))
  rw [mean_const hc,average_exact b r _ hc] at hm
  linarith only [ht,hm]

/-- The centered averages retain a positive contribution at small bands. -/
theorem centered_lower {d : ℕ} (r : Fin d → ℤ) {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1 - Real.pi / Real.sqrt 3 * b * d - ε ≤
      averages r (fun _ => 0) (centered α b) T := by
  filter_upwards [zero_lower r hb (half_pos he),
    (centered_limit ha hb r (fun _ => 0)).eventually_const_lt (neg_lt_zero.mpr (half_pos he))]
    with T h h'
  linarith only [h,h']

theorem centered_moment_lower (d : ℕ) (r : ℤ) {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1 - Real.pi / Real.sqrt 3 * b * d - ε ≤
      mean T (fun j => centered α b T 0 j r ^ d) := by
  simpa only [averages,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    centered_lower (fun _ : Fin d => r) ha hb he

theorem no_independent_replacement (r : ℤ) {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    (hs : Real.pi / Real.sqrt 3 * b < 1) :
    ¬ Tendsto (fun T => mean T (fun j => centered α b T 0 j r)) atTop (𝓝 0) := by
  intro h
  have he := half_pos (sub_pos.mpr hs)
  obtain ⟨T,ht,hu⟩ := ((centered_moment_lower 1 r ha hb he).and
    (h.eventually_lt_const he)).exists
  simp only [pow_one,Nat.cast_one,mul_one] at ht
  linarith only [ht,hu]

/--
info: 'RiemannResearch.Analysis.HarmonicGap.zero_mode_deficit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zero_mode_deficit

/--
info: 'RiemannResearch.Analysis.HarmonicGap.zero_lower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zero_lower

/--
info: 'RiemannResearch.Analysis.HarmonicGap.centered_lower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_lower

/--
info: 'RiemannResearch.Analysis.HarmonicGap.centered_moment_lower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_moment_lower

/--
info: 'RiemannResearch.Analysis.HarmonicGap.no_independent_replacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_independent_replacement

end RiemannResearch.Analysis.HarmonicGap
