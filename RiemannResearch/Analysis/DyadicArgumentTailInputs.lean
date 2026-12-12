/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicArgumentCountTail
import RiemannResearch.Analysis.MovingOrdinateSelbergRemainder

/-!
# Two inputs for the dyadic count detector

One may work directly with the path-argument estimate of Simonič,
Trudgian and Turnage-Butterbaugh, arXiv:2010.10675, §5 Lemma 8 at η = 2.
The alternative starts from the existing Selberg remainder or Tsang
moment hypotheses. All three are conditional inputs. At moment scale
A(k+D) the rounding in k costs only a prefactor exp(2(D+1)).
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology
namespace RiemannResearch.Analysis.MicroscopicCountTail

open ActualZeroDiscrepancy MovingOrdinateArc RiemannResearch.HighMomentTransfer

/-- The single-width hypothesis in the usual path-argument convention.
No value assigned at a zero ordinate affects the result. -/
def ContourIncrementTail (A c : ℝ) : Prop :=
  ∀ᶠ U : ℝ in atTop, ∀ r : ℝ, 0 ≤ r →
    volume.real {t : ℝ | t ∈ Icc U (2 * U) ∧
      r ≤ |contourArgument (t + argumentWidth U) - contourArgument t|} ≤
        A * U * Real.exp (-c * r)

theorem ContourIncrementTail.discrepancy_tail {A c : ℝ} (hs : ContourIncrementTail A c) :
    DyadicArgumentTail A c := by
  obtain ⟨a,b,_,hn⟩ := eventually_contourArgument_normalization
  filter_upwards [hs,eventually_ge_atTop a,eventually_gt_atTop (2 * Real.pi)] with U hu ha hp
  intro r hr
  apply le_trans _ (hu r hr)
  apply le_of_eq
  unfold Measure.real
  congr 1
  apply measure_congr
  have hw : 0 ≤ argumentWidth U := div_nonneg (by positivity)
    (Real.log_nonneg ((one_le_div (by positivity : 0 < 2 * Real.pi)).mpr hp.le))
  filter_upwards [ae_goodHeight,ae_goodHeight_shift (argumentWidth U)] with t ht htw
  change (t ∈ Icc U (2*U) ∧
      r ≤ |discrepancy (t + argumentWidth U) - discrepancy t|) =
    (t ∈ Icc U (2*U) ∧
      r ≤ |contourArgument (t + argumentWidth U) - contourArgument t|)
  by_cases hh : t ∈ Icc U (2*U)
  · have hta := ha.trans hh.1
    rw [hn _ (hta.trans (le_add_of_nonneg_right hw)) htw,hn _ hta ht,add_sub_add_right_eq_sub]
  · simp only [hh,false_and]

private theorem measure_mul_pow_le_moment {U r : ℝ} (hu : 0 < U) (hr : 0 ≤ r)
    (d : ℝ) (k : ℕ) :
    volume.real {t : ℝ | t ∈ Icc U (2 * U) ∧ r ≤ |discrepancy (t+d) - discrepancy t|} *
      r^(2*k) ≤ evenMoment (fun t => discrepancy (t+d) - discrepancy t) k U (2*U) := by
  let S := {t : ℝ | t ∈ Icc U (2 * U) ∧ r ≤ |discrepancy (t+d) - discrepancy t|}
  let f := fun t : ℝ => ‖discrepancy (t+d) - discrepancy t‖^(2*k)
  have hsub : S ⊆ Icc U (2*U) := fun _ h => h.1
  have hs : MeasurableSet S := measurableSet_Icc.inter
    (measurableSet_le measurable_const ((discrepancy_measurable.comp
      (measurable_id.add_const d)).sub discrepancy_measurable).abs)
  have huu : U ≤ 2*U := by linarith
  have hi : IntegrableOn f (Icc U (2*U)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huu).mp
      (discrepancy_increment_pow_intervalIntegrable d U (2*U) (2*k))
  calc
    _ = ∫ _ in S, r^(2*k) := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ t in S, f t := by
      apply setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set hsub)
        (hi.mono_set hsub) hs
      intro t ht
      dsimp only [f]
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ hr ht.2 _
    _ ≤ ∫ t in Icc U (2*U), f t :=
      setIntegral_mono_set hi (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _)
        (ae_of_all _ fun _ ht => hsub ht)
    _ = _ := by rw [integral_Icc_eq_integral_Ioc,evenMoment,intervalIntegral.integral_of_le huu]

/-- Optimize over integer moments. The exponent is 2/(eA) even with the
additive shift D. The prefactor absorbs the shift and integer rounding. -/
theorem argument_tail_of_moments {A D U d : ℝ} (ha : 0 < A) (hd : 0 ≤ D)
    (hu : 0 < U)
    (hm : ∀ k : ℕ, 1 ≤ k →
      evenMoment (fun t => discrepancy (t+d) - discrepancy t) k U (2*U) ≤
        U * (A * ((k:ℝ)+D))^(2*k)) (r : ℝ) (hr : 0 ≤ r) :
    volume.real {t : ℝ | t ∈ Icc U (2 * U) ∧ r ≤ |discrepancy (t+d) - discrepancy t|} ≤
      Real.exp (2 * (D+1)) * U * Real.exp (-(2 / (A * Real.exp 1)) * r) := by
  let x := r / (A * Real.exp 1) - D
  have he : Real.exp (2 * (D+1)) * U * Real.exp (-(2 / (A * Real.exp 1)) * r) =
      U * Real.exp (2 * (1-x)) := by
    rw [mul_comm _ U,mul_assoc,← Real.exp_add]
    congr 2
    dsimp only [x]
    ring
  rw [he]
  by_cases hx : 1 ≤ x
  · let k := ⌊x⌋₊
    have hk : 1 ≤ k := by
      by_contra hn
      have hn0 : k = 0 := by omega
      have hi : x < (k:ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hn0,Nat.cast_zero,zero_add] at hi
      exact hi.not_ge hx
    have hki : (k:ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
    have hl : (k:ℝ)+D ≤ r / (A * Real.exp 1) := by
      unfold x at hki
      linarith only [hki]
    have hmul := (le_div_iff₀ (by positivity : 0 < A * Real.exp 1)).mp hl
    have hr0 : 0 < r := lt_of_lt_of_le (mul_pos (add_pos_of_pos_of_nonneg
      (Nat.cast_pos.mpr (show 0 < k from hk)) hd) (by positivity)) hmul
    have hb : A * ((k:ℝ)+D) ≤ Real.exp (-1) * r := by
      rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)]
      linarith only [hmul]
    apply le_of_mul_le_mul_right _ (pow_pos hr0 (2*k))
    refine ((measure_mul_pow_le_moment hu hr d k).trans (hm k hk)).trans ?_
    calc
      _ ≤ U * (Real.exp (-1) * r)^(2*k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hu.le
      _ = U * Real.exp (-2 * (k:ℝ)) * r^(2*k) := by
        rw [mul_pow,← Real.exp_nat_mul,← mul_assoc]
        push_cast
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hu.le
        exact Real.exp_le_exp.mpr (by linarith only [show x < (k:ℝ)+1 from Nat.lt_floor_add_one _])
  · have hm' := measureReal_mono (μ := volume)
      (show {t : ℝ | t ∈ Icc U (2 * U) ∧ r ≤ |discrepancy (t+d) - discrepancy t|} ⊆
        Icc U (2*U) from fun _ h => h.1) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_real_Icc,show 2*U-U = U by ring,max_eq_left hu.le] at hm'
    exact hm'.trans (le_mul_of_one_le_right hu.le
      (Real.one_le_exp_iff.mpr (by linarith only [hx])))

/-- The existing uniform dyadic moment route gives the tail at the
unfolded width, with no new analytic assumption. -/
theorem argument_tail_of_dyadic_upper (hd : DyadicArgumentMomentUpper) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ DyadicArgumentTail A c := by
  obtain ⟨B,hB,h⟩ := hd
  let D := Real.log (2 + 4 * Real.pi)
  have hD : 0 ≤ D := Real.log_nonneg (by linarith only [Real.pi_pos])
  refine ⟨Real.exp (2*(D+1)),2 / ((B+1) * Real.exp 1),by positivity,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop
    (4*Real.pi), Real.tendsto_log_atTop.eventually_ge_atTop
    (2 * Real.log (2 * Real.pi))] with U hu hU hL hp
  have hu0 := zero_lt_one.trans hU
  have hl := Real.log_pos hU
  have hs : Real.log U / 2 ≤ Real.log (U / (2*Real.pi)) := by
    rw [Real.log_div hu0.ne' (by positivity)]
    linarith only [hp]
  have hs0 := (half_pos hl).trans_le hs
  have hw0 : 0 < argumentWidth U := div_pos (by positivity) hs0
  have hw : argumentWidth U * Real.log U ≤ 4 * Real.pi := by
    unfold argumentWidth
    rw [div_mul_eq_mul_div,div_le_iff₀ hs0]
    linarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  have hw1 : argumentWidth U < 1 := by
    apply lt_of_mul_lt_mul_right _ hl.le
    rw [one_mul]
    exact hw.trans_lt hL
  have hlog : Real.log (2 + argumentWidth U * Real.log U) ≤ D :=
    Real.log_le_log (by positivity) (add_le_add le_rfl hw)
  refine argument_tail_of_moments (by positivity : 0 < B + 1) hD hu0 ?_
  intro k hk
  apply (hu k hk _ hw0 hw1).trans
  apply mul_le_mul_of_nonneg_left _ hu0.le
  have hv : 0 ≤ Real.log (2 + argumentWidth U * Real.log U) :=
    Real.log_nonneg (by linarith only [mul_pos hw0 hl])
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (add_le_add le_rfl hlog)
    (by positivity) (by positivity)

theorem count_tail_of_dyadic_upper (h : DyadicArgumentMomentUpper) :
    ∀ q : ℝ, 0 ≤ q → ExpTranslatedCountTail q := by
  obtain ⟨A,c,hA,hc,ht⟩ := argument_tail_of_dyadic_upper h
  exact ht.all_widths hA hc

theorem count_tail_of_selberg (h : UniformSelbergPrimeRemainder) :
    ∀ q : ℝ, 0 ≤ q → ExpTranslatedCountTail q :=
  count_tail_of_dyadic_upper (dyadicArgumentMomentUpper_of_selberg_remainder h)

theorem count_tail_of_tsang (h : TsangHighMomentAsymptotic contourArgument) :
    ∀ q : ℝ, 0 ≤ q → ExpTranslatedCountTail q :=
  count_tail_of_dyadic_upper (dyadicArgumentMomentUpper_of_contour_tsang h)

#print axioms ContourIncrementTail.discrepancy_tail
#print axioms argument_tail_of_moments
#print axioms count_tail_of_selberg
#print axioms count_tail_of_tsang

end RiemannResearch.Analysis.MicroscopicCountTail
