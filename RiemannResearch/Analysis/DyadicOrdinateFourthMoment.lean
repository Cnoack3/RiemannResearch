import RiemannResearch.Analysis.ActualZeroWindowDiscrepancy
import RiemannResearch.Analysis.DyadicIntegralBound
import RiemannResearch.Analysis.MicroscopicCountTail
import RiemannResearch.Analysis.MontgomeryPolynomialRankTail

/-! # From dyadic count moments to the observed zero prefix

Arias de Reyna and Rodgers, Corollary 35 of arXiv:2311.13441v2, gives the
dyadic inequality below with an unspecified constant. Its proof uses Fujii.
The endpoint conventions, clipping and dyadic summation are handled here.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
namespace RiemannResearch.Analysis.MicroscopicRankCover

open ActualZeroWindowVariance OrdinateWindowVariance MicroscopicCountTail

/-- The dyadic count bound of order p + 2 at physical width A/log U.
The zero count includes analytic multiplicities. -/
def DyadicOrdinateCountMoment (p : ℕ) (A C : ℝ) : Prop :=
  ∀ U : ℝ, 3 ≤ U →
    (∫ t in U..2 * U, (Ncount t (t + A / Real.log U) : ℝ) ^ (p + 2)) ≤ C * U

/-- The fourth-moment specialization of Arias de Reyna–Rodgers, Corollary 35. -/
def DyadicOrdinateFourthMoment (A C : ℝ) : Prop := DyadicOrdinateCountMoment 2 A C

private theorem physical_count_vanishes {T h t : ℝ} (ht : t ∉ Ioc 0 T) :
    actualWindowCount T h t = 0 := by
  have hs : actualWindowCount T h t * pulse 0 T t = actualWindowCount T h t :=
    windowCount_mul_support _ _ _ _ _
  simpa [pulse, ht] using hs.symm

private theorem fullPower_intervalIntegrable (p : ℕ) {a b h : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t => (Ncount t (t + h) : ℝ) ^ (p + 2)) volume a b := by
  apply (actual_window_pow_add_two_integrable (b+h) h p).intervalIntegrable.congr_ae
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [ae_actualWindowCount_eq_count_min (b+h) h] with t he ht
  rw [uIoc_of_le hab] at ht
  have hm : t ∈ Ioc 0 (b+h) := ⟨ha.trans_lt ht.1, by linarith [ht.2]⟩
  change (actualWindowCount (b+h) h t) ^ (p + 2) = _
  rw [he hm, min_eq_right (by linarith [ht.2])]

/-- Dyadic assembly retains the supplied coefficient, up to a finite head
cost independent of the observation height. -/
theorem actual_power_prefix_le_dyadic_add_head (p : ℕ) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hd : DyadicOrdinateCountMoment p A C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 3 ≤ T →
      (∫ t : ℝ, (actualWindowCount T (A / Real.log T) t) ^ (p + 2)) ≤ C*T + B := by
  let M : ℝ := (Ncount 0 (6 + A / Real.log 3) : ℝ) ^ (p + 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨6*M, by positivity, ?_⟩
  intro T hT
  let h := A / Real.log T
  let f := fun t => (actualWindowCount T h t) ^ (p + 2)
  have hi : Integrable f := actual_window_pow_add_two_integrable T h p
  have h0 (t : ℝ) : 0 ≤ f t := pow_nonneg (actual_window_nonneg T h t) _
  have hwidth {U : ℝ} (hU : 3 ≤ U) (hUT : U ≤ T) : h ≤ A / Real.log U :=
    div_le_div_of_nonneg_left hA (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) hUT)
  have hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      (∫ t in (0:ℝ)..a, f t) ≤ ∫ t in (0:ℝ)..b, f t :=
    intervalIntegral.integral_mono_interval le_rfl ha hab (ae_of_all _ h0) hi.intervalIntegrable
  have hhead : (∫ t in (0:ℝ)..6, f t) ≤ 6*M := by
    have hh3 := hwidth (U := 3) le_rfl hT
    have he : (∫ t in (0:ℝ)..6, f t) ≤ ∫ _ in (0:ℝ)..6, M := by
      apply intervalIntegral.integral_mono_ae_restrict (by norm_num) hi.intervalIntegrable
        intervalIntegrable_const
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [ae_actualWindowCount_eq_count_min T h] with t he ht
      by_cases hm : t ∈ Ioc 0 T
      · change (actualWindowCount T h t) ^ (p + 2) ≤ _
        rw [he hm]
        apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ (p + 2)
        exact_mod_cast Ncount_mono (a := t) (b := min T (t+h)) (c := 0)
          (d := 6 + A / Real.log 3) ht.1
          ((min_le_right _ _).trans (add_le_add ht.2 hh3))
      · simpa [f, physical_count_vanishes hm] using hM
    simpa [intervalIntegral.integral_const, smul_eq_mul] using he
  have hblock (U : ℝ) (hU : 3 ≤ U) : (∫ t in U..2*U, f t) ≤ C * U := by
    have hpos : 0 ≤ U := by linarith
    have hle : U ≤ 2*U := by linarith
    by_cases hUT : U ≤ T
    · have hw := hwidth hU hUT
      refine le_trans (intervalIntegral.integral_mono_ae hle hi.intervalIntegrable
        (fullPower_intervalIntegrable p hpos hle
          (div_nonneg hA (Real.log_pos (by linarith)).le)) ?_) (hd U hU)
      filter_upwards [ae_actualWindowCount_eq_count_min T h] with t he
      by_cases hm : t ∈ Ioc 0 T
      · change (actualWindowCount T h t) ^ (p + 2) ≤ _
        rw [he hm]
        apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ (p + 2)
        exact_mod_cast Ncount_mono (a := t) (b := min T (t+h)) (c := t)
          (d := t + A / Real.log U) le_rfl ((min_le_right _ _).trans (add_le_add (le_refl t) hw))
      · rw [show f t = 0 by simp [f, physical_count_vanishes hm]]
        positivity
    · have hz : (∫ t in U..2*U, f t) = 0 := by
        calc
          _ = ∫ _ in U..2*U, (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le hle] at ht
            have hm : t ∉ Ioc 0 T := fun hm => hUT (ht.1.trans hm.2)
            simp [f, physical_count_vanishes hm]
          _ = 0 := by simp
      rw [hz]
      exact mul_nonneg hC hpos
  let F := fun U : ℝ => (∫ t in (0:ℝ)..U, f t) - 6*M
  have hass := RiemannResearch.Analysis.bound_of_dyadic_linear_weight F (fun _ => (1:ℝ))
    (H := 3) (D := C) (C := C) (by norm_num) hC le_rfl
    (fun a ha b hb hab => sub_le_sub_right (hmono (by linarith [show 3 ≤ a from ha]) hab) _)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ => zero_le_one)
    (by dsimp only [F]; norm_num <;> linarith) (by
      intro U hU
      have had := intervalIntegral.integral_add_adjacent_intervals
        (hi.intervalIntegrable (a := 0) (b := U))
        (hi.intervalIntegrable (a := U) (b := 2*U))
      have hb := hblock U hU
      dsimp [F]
      linarith)
  have hb := hass T hT
  have he : (∫ t : ℝ, f t) = ∫ t in (0:ℝ)..T, f t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases hm : t ∈ Ioc 0 T <;> simp [hm, f, physical_count_vanishes]
  change (∫ t : ℝ, f t) ≤ _
  rw [he]
  dsimp [F] at hb
  linarith

/-- For any order at least two, normalization absorbs the finite head with
an arbitrarily small additive slack in the supplied dyadic constant. -/
theorem eventually_normalized_windowMoment_le_of_dyadic (p : ℕ) {r C ε : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hε : 0 < ε)
    (hd : DyadicOrdinateCountMoment p (2 * Real.pi * r) C) :
    ∀ᶠ T : ℝ in atTop,
      (∫ t : ℝ, (actualWindowCount T (r / (Real.log T / (2 * Real.pi))) t) ^ (p + 2)) / T
        ≤ C + ε := by
  obtain ⟨B, _, h⟩ := actual_power_prefix_le_dyadic_add_head p (by positivity) hC hd
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (B / ε)] with T hT hB
  have hw : r / (Real.log T / (2 * Real.pi)) = (2 * Real.pi * r) / Real.log T := by
    rw [div_div_eq_mul_div, mul_comm r]
  rw [hw, div_le_iff₀ (show 0 < T by linarith)]
  linarith only [h T hT, (div_le_iff₀ hε).mp hB]

theorem boundedRankWindowMoment_of_dyadic (p : ℕ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hd : DyadicOrdinateCountMoment p (2 * Real.pi * r) C) :
    BoundedRankWindowMoment r p :=
  ⟨C + 1, by positivity, eventually_normalized_windowMoment_le_of_dyadic p hr hC zero_lt_one hd⟩

theorem actual_fourth_prefix_le_dyadic_add_head {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hd : DyadicOrdinateFourthMoment A C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 3 ≤ T →
      (∫ t : ℝ, (actualWindowCount T (A / Real.log T) t) ^ 4) ≤ C * T + B :=
  actual_power_prefix_le_dyadic_add_head 2 hA hC hd

/-- The published fourth-moment estimate at physical width
`(2πr)/log U` supplies the full-prefix rank-window moment at unfolded
width `r`. -/
theorem boundedRankWindowMoment_fourth_of_dyadic {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hd : DyadicOrdinateFourthMoment (2 * Real.pi * r) C) :
    BoundedRankWindowMoment r 2 :=
  boundedRankWindowMoment_of_dyadic 2 hr hC hd

end RiemannResearch.Analysis.MicroscopicRankCover

namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroWindowVariance MicroscopicRankCover

/-- The dyadic constant at physical width 4πQ/log U is retained with any
prescribed positive slack. The slack absorbs the bounded initial segment
after division by the observation height. -/
theorem eventually_positiveGap_rank_truncation_of_dyadic_fourth
    {Q C ε : ℝ} (hQ : 0 < Q) (hC : 0 ≤ C) (hε : 0 < ε)
    (hd : DyadicOrdinateFourthMoment (4 * Real.pi * Q) C) :
    ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J → ∀ q : ℝ, q ≤ Q →
      |positiveGapMass T q - finiteIndexGapMass T q J| ≤ (C + ε) / (32 * Q * (J : ℝ)^2) := by
  apply eventually_positiveGap_rank_truncation_fourth hQ
  obtain ⟨B, _, h⟩ := actual_fourth_prefix_le_dyadic_add_head (by positivity) hC hd
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (B / ε)] with T hT hB
  have hscale : 2*Q / (Real.log T / (2*Real.pi)) = (4*Real.pi*Q)/Real.log T := by
    rw [div_div_eq_mul_div]
    ring
  rw [hscale, div_le_iff₀ (show 0 < T by linarith)]
  linarith only [h T hT, (div_le_iff₀ hε).mp hB]

end RiemannResearch.Analysis.MontgomeryPositiveGap
