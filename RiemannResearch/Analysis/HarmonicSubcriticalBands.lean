/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HarmonicRadialBounds
import RiemannResearch.Analysis.HarmonicCentralLimit
import RiemannResearch.Analysis.HarmonicHeightBlocks
import RiemannResearch.Analysis.HarmonicEdgeList
import RiemannResearch.Analysis.HarmonicCover
import RiemannResearch.Analysis.HarmonicCutoffTransfer
import RiemannResearch.Analysis.CircleHarmonicLimits
import RiemannResearch.Analysis.ActualLandauOperatorResidual
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unconditional logarithmic bands for the three circle statistics

Source: the Compact Orbit harmonic transfer question. All three sums
use the same exceptional set. No prescribed-scale assertion is made.
-/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Zeta23
open scoped Topology BigOperators NNReal ENNReal
namespace RiemannResearch.Analysis.HorizontalCircle
open ActualZeroOrdinate ZeroOrdinate HorizontalGram HorizontalEdge HorizontalBlocks
open HorizontalTransferDensity

/-- The omitted part is a signed sum with precisely the complementary boundary. -/
def outerLandau (b T u : ℝ) :=
  ActualZeroOrdinate.sum T fun ρ =>
    if radialCoordinate ρ < b then wave (HorizontalBlocks.tilted ρ) u else 0

theorem landau_radial_split (b T u : ℝ) :
    landauSum T u = central b T HorizontalBlocks.tilted u + outerLandau b T u := by
  unfold landauSum central outerLandau ActualZeroOrdinate.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  rcases lt_or_ge (radialCoordinate ρ) b with h|h
  · simp [h,not_le.mpr h,wave,HorizontalBlocks.tilted,mul_comm (u : ℂ)]
  · simp [h,not_lt.mpr h,wave,HorizontalBlocks.tilted,mul_comm (u : ℂ)]

theorem outerLandau_bound (b T u : ℝ) (hu : 0 ≤ u) :
    ‖outerLandau b T u‖ ≤ realSum T (fun ρ =>
      if radialCoordinate ρ ∈ Icc 0 b then Real.exp (u * |ρ.re-1/2|) else 0) := by
  refine (ActualZeroOrdinate.norm_sum_le T _).trans ?_
  apply realSum_mono
  intro ρ hρ
  by_cases h : radialCoordinate ρ < b
  · have hmem : radialCoordinate ρ ∈ Icc 0 b :=
      ⟨sub_nonneg.mpr (displacement_lt_half hρ).le,h.le⟩
    simp only [if_pos h, if_pos hmem, wave, HorizontalBlocks.tilted,
      Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re,
      Complex.div_ofNat_re, Complex.one_re]
    exact Real.exp_le_exp.mpr ((mul_comm _ u).le.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hu))
  · rw [if_neg h,norm_zero]
    split <;> positivity

/-- The Ingham curve leaves a uniform absolute saving up to every
c < 2/(1+b), all the way down to radial coordinate zero. -/
theorem outerLandau_vanish {b c : ℝ} (hb : b ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : 0 ≤ c) (hc' : c < 2 / (1 + b)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      ∀ u ∈ Icc 0 (c * Real.log T), ‖outerLandau b T u‖ / T < ε := by
  let d := (2/(1+b)-c) * (1/2-b) / 2
  have hd : 0 < d := div_pos (mul_pos (sub_pos.mpr hc') (sub_pos.mpr hb.2)) (by norm_num)
  have hR (y) (hy : y ∈ Icc 0 b) : 3*y/(1+y) + c*(1/2-y) ≤ 1 - 2*d := by
    have hy0 : 0 < 1+y := by linarith [hy.1]
    have h1 : 2/(1+b) ≤ 2/(1+y) :=
      div_le_div_of_nonneg_left (by norm_num) hy0 (by linarith [hy.2])
    have he : 3*y/(1+y) + c*(1/2-y) = 1 - (2/(1+y)-c)*(1/2-y) := by field_simp; ring
    rw [he, show 2*d = (2/(1+b)-c)*(1/2-b) by unfold d; ring]
    exact sub_le_sub_left (mul_le_mul (sub_le_sub h1 le_rfl)
      (sub_le_sub_left hy.2 _) (sub_nonneg.mpr hb.2.le)
        (sub_nonneg.mpr (hc'.le.trans h1))) _
  have hc4 : c ≤ 4 := by
    have h := (lt_div_iff₀ (show 0 < 1+b by linarith [hb.1])).mp hc'
    nlinarith only [h, mul_nonneg hc hb.1.le]
  obtain ⟨C,hC,h⟩ := radial_exponential_budget le_rfl hb.1.le hb.2.le hc hc4 hR hd
  have hl : Tendsto (fun T => C * Real.exp (-(d * Real.log T))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop hd))).const_mul C
  intro ε he
  filter_upwards [h, hl.eventually_lt_const he, eventually_gt_atTop (1:ℝ)] with T ht hm hx u hu
  have hp := zero_lt_one.trans hx
  have hv := ht u (hu.2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (Real.log_pos hx).le))
  refine (div_le_div_of_nonneg_right ((outerLandau_bound b T u hu.1).trans hv) hp.le).trans_lt ?_
  rw [show (1-2*d+d)*Real.log T = -(d*Real.log T)+Real.log T by ring, Real.exp_add,
    Real.exp_log hp, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne']
  exact hm

/-- All three statistics on the same nonzero harmonics and all real heights. -/
def ThreeSums (c α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, k ≠ 0 →
    |freq α k| ≤ c * Real.log T →
      ‖landau T (freq α k)‖ < ε ∧ ‖ordinate T (freq α k)‖ < ε ∧
        ‖correction T (freq α k)‖ < ε

theorem subcritical_harmonic_set {b c : ℝ} (hb : b ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : 0 ≤ c) (hc' : c < 2 / (1 + b)) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ ENNReal.ofReal (radialDimension b) ∧
      ∀ α : ℝ, 0 < α → α ∉ E → ThreeSums c α := by
  have hb' : b ∈ Ioc (0:ℝ) (1/2) := ⟨hb.1,hb.2.le⟩
  have hz : Admissible HorizontalBlocks.tilted := by
    constructor <;> intro ρ <;> simp [HorizontalBlocks.tilted]
  obtain ⟨A,hA,hD,ha⟩ := central_limit (radial_saving hb') hz
  obtain ⟨B,hB,h0,ho⟩ := ordinate_exceptional_zero
  refine ⟨A ∪ B,union_subset hA hB,?_,?_⟩
  · rw [dimH_union,h0,max_eq_left (by simp),ENNReal.ofReal,
      show (radialDimension b).toNNReal = ⟨radialDimension b,(radialDimension_bounds hb').1⟩ by
        ext; exact Real.coe_toNNReal _ (radialDimension_bounds hb').1]
    exact hD
  intro α hα hE ε hε
  have h1 := ha α hα (fun h => hE (Or.inl h))
  have h2 := ho α hα (fun h => hE (Or.inr h))
  have hp : 0 < ε/3 := by positivity
  filter_upwards [h1 _ hp,h2 _ hp,outerLandau_vanish hb hc hc' _ hp,
    width_limit.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),width_pos,
    eventually_gt_atTop (1:ℝ)] with T hs hp' hf hw hw' ht k hk hu
  have hden : 0 < 1 - 2 * width T := by linarith
  have hc2 : c ≤ 2 := hc'.le.trans (div_le_self (by norm_num) (by linarith [hb.1]))
  have hband : |freq α k| ≤ HorizontalHarmonicCover.cutoff T 0 := by
    apply (le_div_iff₀ hden).mpr
    have hg := mul_le_mul_of_nonneg_right hc2 (Real.log_pos ht).le
    rw [sub_zero]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (hu.trans hg)
  have he := hs k hk hband
  have hv := hf _ ⟨abs_nonneg _, hu⟩
  have ht' := zero_lt_one.trans ht
  have hid : ‖landauSum T (freq α k)‖ = ‖landauSum T |freq α k|‖ := by
    rcases le_total 0 (freq α k) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,landauSum_neg,norm_star]
  have hL : ‖landau T (freq α k)‖ < ε/3 + ε/3 := by
    rw [landau,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht',hid,
      landau_radial_split b]
    exact (div_le_div_of_nonneg_right (norm_add_le _ _) ht'.le).trans_lt
      (by rw [add_div]; exact add_lt_add he hv)
  have hO := hp' k hk hband
  refine ⟨by linarith only [hL,hε],by linarith only [hO,hε],?_⟩
  rw [show correction T (freq α k) = landau T (freq α k) - ordinate T (freq α k) by
    rw [landau_split,add_sub_cancel_right]]
  exact (norm_sub_le _ _).trans_lt (by linarith only [hL,hO])

/-- The dimension tradeoff holds at equality in the cutoff. -/
theorem closed_harmonic_band {b c : ℝ} (hb : b ∈ Ioc (0 : ℝ) (1 / 2))
    (hc : 0 ≤ c) (hc' : c ≤ 2 / (1 + b)) :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E ≤ ENNReal.ofReal (radialDimension b) ∧
      ∀ α : ℝ, 0 < α → α ∉ E → ThreeSums c α := by
  let a := fun n : ℕ => b - b / ((n:ℝ)+2)
  have ha (n) : a n ∈ Ioo (0:ℝ) b := by
    have hp : 1 < (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hb0 := hb.1
    exact ⟨sub_pos.mpr (div_lt_self hb0 hp), sub_lt_self _ (by positivity)⟩
  have hx (n) : c < 2 / (1 + a n) :=
    hc'.trans_lt (div_lt_div_of_pos_left (by norm_num)
      (by linarith [(ha n).1]) (by linarith [(ha n).2]))
  choose E he hd hv using fun n => subcritical_harmonic_set
    ⟨(ha n).1,(ha n).2.trans_le hb.2⟩ hc (hx n)
  refine ⟨⋂ n, E n, (iInter_subset E 0).trans (he 0), ?_, ?_⟩
  · have ht : Tendsto a atTop (𝓝 b) := by
      have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
        tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num))
          tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub (h.const_div_atTop b)
    have hf : ContinuousAt radialDimension b := by
      unfold radialDimension
      fun_prop (disch := linarith [hb.1])
    exact ge_of_tendsto (ENNReal.tendsto_ofReal (hf.tendsto.comp ht))
      (Eventually.of_forall fun n => (dimH_mono (iInter_subset E n)).trans (hd n))
  · intro α hα hn
    rw [mem_iInter] at hn
    obtain ⟨n,h⟩ := not_forall.mp hn
    exact hv n α hα h

/-- At four thirds the same exceptional set can have dimension zero. -/
theorem four_thirds_exceptional_zero :
    ∃ E : Set ℝ, E ⊆ Ioi 0 ∧ dimH E = 0 ∧
      ∀ α : ℝ, 0 < α → α ∉ E → ThreeSums (4/3) α := by
  obtain ⟨E,hE,hD,he⟩ := closed_harmonic_band (b := 1/2) (c := 4/3)
    ⟨by norm_num,le_rfl⟩ (by norm_num) (by norm_num)
  norm_num [radialDimension] at hD
  exact ⟨E,hE,hD,he⟩

-- Comparing the Hausdorff and Lebesgue measure instances is expensive here.
set_option maxHeartbeats 500000 in
/-- The null set is independent of the subcritical constant c. -/
theorem ae_all_subcritical :
    ∀ᵐ α : ℝ ∂volume, 0 < α → ∀ c : ℝ, 0 ≤ c → c < 2 → ThreeSums c α := by
  let b := fun n : ℕ => 1 / ((n:ℝ)+2)
  have hb (n) : b n ∈ Ioc (0:ℝ) (1/2) := by
    unfold b
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  let c := fun n => 2 / (1 + b n)
  have ha (n : ℕ) : ∀ᵐ α : ℝ ∂volume, 0 < α → ThreeSums (c n) α := by
    have h0 := (hb n).1
    obtain ⟨E,_,hd,he⟩ := closed_harmonic_band (c := 2 / (1 + b n)) (hb n) (by positivity) le_rfl
    have hx : dimH E < ((1:ℝ≥0):ℝ≥0∞) := by
      rw [ENNReal.coe_one]
      exact hd.trans_lt (ENNReal.ofReal_lt_one.mpr (radialDimension_bounds (hb n)).2)
    have hz : volume E = 0 := by
      simpa only [NNReal.coe_one,hausdorffMeasure_real] using
        hausdorffMeasure_of_dimH_lt (d := 1) hx
    filter_upwards [show ∀ᵐ α : ℝ ∂volume, α ∉ E from ae_iff.mpr (by simpa using hz)]
      with α h hα
    exact he α hα h
  have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have ht : Tendsto c atTop (𝓝 2) := by
    simpa only [add_zero,div_one,Pi.div_def,c,b] using
      (tendsto_const_nhds (x := (2:ℝ))).div
        ((tendsto_const_nhds (x := (1:ℝ))).add (h.const_div_atTop 1)) (by norm_num)
  filter_upwards [ae_all_iff.mpr ha] with α hα hp x _ hx
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hx)).exists
  intro ε hε
  filter_upwards [hα n hp ε hε, eventually_gt_atTop (1:ℝ)] with T hv hT k hk hu
  exact hv k hk (hu.trans (mul_le_mul_of_nonneg_right hn.le (Real.log_pos hT).le))

/--
info: 'RiemannResearch.Analysis.HorizontalCircle.ae_all_subcritical'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_all_subcritical

/--
info: 'RiemannResearch.Analysis.HorizontalCircle.closed_harmonic_band'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closed_harmonic_band

/--
info: 'RiemannResearch.Analysis.HorizontalCircle.four_thirds_exceptional_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms four_thirds_exceptional_zero

/--
info: 'RiemannResearch.Analysis.HorizontalCircle.subcritical_harmonic_set'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subcritical_harmonic_set

end RiemannResearch.Analysis.HorizontalCircle
