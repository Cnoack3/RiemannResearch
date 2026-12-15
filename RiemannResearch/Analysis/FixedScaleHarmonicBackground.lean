/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HarmonicFejerBackground
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.DyadicOrdinateFourierControl
import RiemannResearch.Analysis.HarmonicCutoffTransfer
import RiemannResearch.Analysis.CircleHarmonicLimits
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The independent Fejér background at every prescribed scale

Source: the fixed-frequency signed FMZ limit. Comparing grids through
a shorter fixed grid removes the exceptional scales for absolute decay.
The sharper relative asymptotic is proved in HarmonicFejerBackground.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open FejerFrequencyGrid HorizontalCircle GeneralFrequencyFMZ ParetoGap
open InfiniteDyadicPrimePath (count count_atTop)

/-- A large Fejér grid has no peak away from peaks of a shorter grid,
even for arbitrary real arguments and in the absence of divisibility. -/
theorem compare_grid {M K : ℕ} (hm : 0 < M) (hk : 0 < K) (x : ℝ) :
    gridKernel M x ≤ gridKernel K x +
      (K:ℝ)^2 * Real.pi^2 / 12 / (M:ℝ)^2 := by
  let j := round (x / Real.pi)
  let y := x - (j:ℝ)*Real.pi
  have hy : |y| ≤ Real.pi/2 := by
    have h := abs_sub_round (x / Real.pi)
    change |x / Real.pi - (j:ℝ)| ≤ 1/2 at h
    have he : y = (x/Real.pi - (j:ℝ))*Real.pi := by
      rw [sub_mul,div_mul_cancel₀ _ Real.pi_ne_zero]
    rw [he,abs_mul,abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_right h Real.pi_pos.le).trans_eq (by ring)
  have eq (n : ℕ) : gridKernel n y = gridKernel n x := by
    rw [← gridKernel_add_int_mul_pi n y j,show y + (j:ℝ)*Real.pi = x by unfold y; ring]
  rw [← eq M,← eq K]
  have hM := gridKernel_half_pi_mul_sq_le M hm y hy
  have hK := (gridKernel_sub_sinc_sq_bounds K hk y).1
  have hL : 1 - gridKernel K y ≤ ((K:ℝ)*y)^2/3 := by
    linarith only [hK,sinc_sq_defect_le ((K:ℝ)*y)]
  have hp := gridKernel_mem_unit M hm y
  calc
    _ ≤ gridKernel K y + (1 - gridKernel K y) * gridKernel M y := by
      nlinarith only [mul_le_mul_of_nonneg_left hp.2 (gridKernel_mem_unit K hk y).1]
    _ ≤ gridKernel K y + (((K:ℝ)*y)^2/3) * gridKernel M y :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hL hp.1)
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg (K:ℝ))]

/-- FMZ may have a nonzero main term at the prescribed frequency. A
uniform bound at each fixed grid size suffices here. -/
theorem fixed_bias {α : ℝ} (ha : 0 < α) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ z, |angularBias ordinate α T K z| ≤ C := by
  let B := 1 / (Real.pi * Real.exp 1) + 1
  have hB : 0 < B := by unfold B; positivity
  have hx (u : ℝ) (hu : u ≠ 0) : ∀ᶠ T in atTop, ‖ordinate T u‖ < B := by
    have h := (ordinateMode_limit u).norm.eventually_lt_const
      (show ‖mainMode u‖ < B from (norm_mainMode_le _).trans_lt (lt_add_one _))
    filter_upwards [h] with T ht
    simpa only [ordinateMode_eq,if_neg hu,sub_zero,ordinate] using ht
  have ht : Tendsto (fun T : ℝ => 2*T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hu : ∀ᶠ T in atTop, ∀ i j : Fin K, i ≠ j →
      ‖2 * ordinate (2*T) (freq α ((i.val:ℤ)-j.val)) -
        ordinate T (freq α ((i.val:ℤ)-j.val))‖ ≤ 3*B := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hn : (i.val:ℤ) - j.val ≠ 0 :=
      sub_ne_zero.mpr fun h => hij (Fin.ext (by exact_mod_cast h))
    have hp : freq α ((i.val:ℤ)-j.val) ≠ 0 := by
      unfold freq
      exact mul_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn)) ha.ne'
    filter_upwards [hx _ hp,ht.eventually (hx _ hp)] with T h1 h2 _
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [h1,h2]
  exact ⟨3*B,by positivity,hu.mono fun T h => angularBound _ (by positivity) h⟩

/-- Absolute decay holds uniformly in the shift at *every* fixed positive
scale, including the prime resonances, for any growing number of bins. -/
theorem fixed_scale_decay {α : ℝ} (ha : 0 < α) {m : ℝ → ℕ} (hm : Tendsto m atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ z : ℝ, |independent α T (m T) z| < ε := by
  obtain ⟨K,hK⟩ := exists_nat_gt (3 / ε)
  have hp : 0 < (K:ℝ) := (by positivity : (0:ℝ)<3/ε).trans hK
  have hk := Nat.cast_pos.mp hp
  have hh : 1/(K:ℝ) < ε/3 := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [(div_lt_iff₀ he).mp hK]
  obtain ⟨C,hc,h⟩ := fixed_bias ha K
  have hx : Tendsto (fun T : ℝ => (T / count T)*C) atTop (𝓝 0) := by
    have hs := ActualOrdinatePath.dyadic_height_per_root.mul_const (C/4)
    rw [zero_mul] at hs
    exact hs.congr (fun T => by ring)
  have hm' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  have hlim := (hm'.atTop_mul_atTop₀ hm').const_div_atTop
    ((K:ℝ)^2 * Real.pi^2 / 12)
  filter_upwards [h,hx.eventually_lt_const (by positivity : (0:ℝ)<ε/3),
    hlim.eventually_lt_const (by positivity : (0:ℝ)<ε/3),hm.eventually_gt_atTop 0,
    count_atTop.eventually_gt_atTop 0,eventually_gt_atTop (1:ℝ)] with T hT hx' hl hmT hcT ht z
  have pt := zero_lt_one.trans ht
  have hn : 0 ≤ independent α T (m T) z :=
    mean_nonneg fun _ _ => (gridKernel_mem_unit _ hmT _).1
  rw [abs_of_nonneg hn]
  change (K:ℝ)^2 * Real.pi^2 / 12 / ((m T:ℝ)*(m T:ℝ)) < ε/3 at hl
  rw [← sq] at hl
  calc
    _ ≤ mean T (fun j => gridKernel K (Real.pi*α*height T j+z) +
        (K:ℝ)^2 * Real.pi^2 / 12 / (m T:ℝ)^2) :=
      mean_mono fun j _ => compare_grid hmT hk _
    _ = independent α T K z + (K:ℝ)^2 * Real.pi^2 / 12 / (m T:ℝ)^2 := by
      rw [mean_add,mean_const hcT]; rfl
    _ < ε := by
      rw [independent_eq ht hcT α hk]
      have hb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hT z))
        (show 0 ≤ T / count T by positivity)
      linarith only [hh,hb,hx',hl]

/--
info: 'RiemannResearch.Analysis.HarmonicGap.compare_grid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compare_grid

/--
info: 'RiemannResearch.Analysis.HarmonicGap.fixed_bias'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_bias

/--
info: 'RiemannResearch.Analysis.HarmonicGap.fixed_scale_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_scale_decay

end RiemannResearch.Analysis.HarmonicGap
