/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.ActualZeroWindowDiscrepancy
import RiemannResearch.Analysis.ActualZeroWindowVariance
import RiemannResearch.Analysis.DyadicIntegralBound
import RiemannResearch.Analysis.MicroscopicCountTail
import RiemannResearch.Analysis.OrdinateWindowVariance
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import RiemannResearch.RH.WeilExplicitFormula.RvM.LocalCount
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Complete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic argument increments give exponential prefix count tails

Source for the input: Simonič, Trudgian and Turnage-Butterbaugh,
*Some explicit and unconditional results on gaps between zeroes of the
Riemann zeta-function*, arXiv:2010.10675, §5, equation (50) and Lemma 8,
with η = 2. The estimate for the argument increment in the discrepancy
convention remains explicit. The exact drift, both clipping endpoints,
the initial interval and dyadic summation are handled here.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
namespace RiemannResearch.Analysis.MicroscopicCountTail

open ActualZeroDiscrepancy ActualZeroWindowVariance OrdinateWindowVariance

/-- Twice the width in (50), with η = 2. -/
def argumentWidth (U : ℝ) := 2 * Real.pi / Real.log (U / (2 * Real.pi))

/-- A dyadic analytic input at one width. The height threshold is uniform
in the level. The argument increment is represented by the exact discrepancy. -/
def DyadicArgumentTail (A c : ℝ) : Prop :=
  ∀ᶠ U : ℝ in atTop, ∀ r : ℝ, 0 ≤ r →
    volume.real {t : ℝ | t ∈ Icc U (2 * U) ∧
      r ≤ |discrepancy (t + argumentWidth U) - discrepancy t|} ≤
        A * U * Real.exp (-c * r)

private theorem argument_width_drift :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ U : ℝ in atTop,
      (∀ T : ℝ, U ≤ T → 1 / (Real.log T / (2 * Real.pi)) ≤ argumentWidth U) ∧
      argumentWidth U ≤ 1 ∧ ∀ t ∈ Icc U (2*U),
      (Ncount t (t + argumentWidth U) : ℝ) ≤
        |discrepancy (t + argumentWidth U) - discrepancy t| + D := by
  obtain ⟨C,hC,hmu⟩ := RvM.mu_le_log gammaFacts
  refine ⟨8 * Real.pi * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * Real.pi),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log (2 * Real.pi))]
    with U hu hl hp
  have hu0 : 0 < U := by linarith
  have hl0 : 0 < Real.log U := lt_of_lt_of_le (by positivity) hl
  have he : Real.log (U / (2 * Real.pi)) = Real.log U - Real.log (2 * Real.pi) :=
    Real.log_div hu0.ne' (by positivity)
  have hs : Real.log U / 2 ≤ Real.log (U / (2 * Real.pi)) := by
    rw [he]
    linarith only [hp]
  have hs0 := (half_pos hl0).trans_le hs
  have hw : argumentWidth U ≤ 4 * Real.pi / Real.log U := by
    unfold argumentWidth
    apply (div_le_div_iff₀ hs0 hl0).mpr
    linarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  have hw1 := hw.trans ((div_le_one hl0).mpr hl)
  have hw0 : 0 ≤ argumentWidth U := div_nonneg (by positivity) hs0.le
  refine ⟨?_,hw1,?_⟩
  · intro T ht
    rw [div_div_eq_mul_div, one_mul]
    apply div_le_div_of_nonneg_left (by positivity) hs0
    exact Real.log_le_log (by positivity) ((div_le_self hu0.le
      (by linarith only [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)).trans ht)
  intro t ht
  have ht1 : 1 ≤ t := by linarith only [hu,ht.1]
  have hbound (u : ℝ) (hmem : u ∈ uIoc t (t + argumentWidth U)) :
      ‖mu u‖ ≤ 2 * C * Real.log U := by
    rw [uIoc_of_le (le_add_of_nonneg_right hw0)] at hmem
    have hu1 := ht1.trans hmem.1.le
    have hlog : Real.log (u + 3) ≤ 2 * Real.log U := by
      calc
        _ ≤ Real.log (U*U) := Real.log_le_log (by linarith only [hu1]) (by
          nlinarith only [hmem.2,ht.2,hw1,hu,sq_nonneg (U-4)])
        _ = _ := by rw [Real.log_mul hu0.ne' hu0.ne']; ring
    rw [Real.norm_eq_abs]
    exact (hmu u hu1).trans ((mul_le_mul_of_nonneg_left hlog hC.le).trans_eq (by ring))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs,add_sub_cancel_left,abs_of_nonneg hw0] at hb
  have hd : |∫ u in t..t+argumentWidth U, mu u| ≤ 8 * Real.pi * C := by
    apply hb.trans
    calc
      _ = 2 * C * Real.log U * argumentWidth U := by ring
      _ ≤ 2 * C * Real.log U * (4 * Real.pi / Real.log U) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by field_simp; ring
  rw [discrepancy_increment (zero_le_one.trans ht1) hw0]
  linarith only [(abs_le.mp hd).2,
    le_abs_self ((Ncount t (t + argumentWidth U) : ℝ) - ∫ u in t..t+argumentWidth U, mu u)]

/-- The finite initial interval only changes the multiplicative constant.
The exponential rate c survives the transfer exactly. -/
theorem DyadicArgumentTail.exp_prefix {A c : ℝ} (hd : DyadicArgumentTail A c)
    (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ J : ℕ,
      volume.real {t : ℝ | (J : ℝ) < actualWindowCount T
        (1 / (Real.log T / (2 * Real.pi))) t} / T ≤ B * Real.exp (-c * (J : ℝ)) := by
  obtain ⟨D,_,hdrift⟩ := argument_width_drift
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((hdrift.and hd).and (eventually_ge_atTop (2 : ℝ)))
  have hH0 : 0 < H := by linarith only [(hH H le_rfl).2]
  let M : ℝ := Ncount 0 (2 * H + 1)
  let B := max (2 * Real.exp (c * M)) (A * Real.exp (c * D))
  have hB : 0 ≤ B := (show 0 ≤ 2 * Real.exp (c * M) by positivity).trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop H] with T ht
  intro J
  have ht0 := hH0.trans_le ht
  let h := 1 / (Real.log T / (2 * Real.pi))
  let S := {t : ℝ | (J : ℝ) < actualWindowCount T h t}
  let F := fun U : ℝ => volume.real (S ∩ Ioc 0 U)
  let K := B * Real.exp (-c * (J : ℝ))
  have hK : 0 ≤ K := mul_nonneg hB (Real.exp_pos _).le
  have hs : S ⊆ Ioc 0 T := by
    intro t htt
    by_contra hn
    have he : actualWindowCount T h t * pulse 0 T t = actualWindowCount T h t :=
      windowCount_mul_support _ _ _ _ _
    simp [pulse,hn] at he
    change (J : ℝ) < actualWindowCount T h t at htt
    linarith only [htt,he,Nat.cast_nonneg (α := ℝ) J]
  have hs' : ∀ᵐ t : ℝ, t ∈ S → (J : ℝ) < Ncount t (t+h) := by
    filter_upwards [ae_actualWindowCount_eq_count_min T h] with t he htS
    have hsT := hs htS
    change (J : ℝ) < actualWindowCount T h t at htS
    rw [he hsT] at htS
    apply htS.trans_le
    exact_mod_cast Ncount_mono (a := t) (b := min T (t+h)) (c := t)
      (d := t+h) le_rfl (min_le_right _ _)
  have hfin (a b : ℝ) : volume (S ∩ Ioc a b) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top))
  have hmono : MonotoneOn F (Ici H) := by
    intro a _ b _ hab
    exact measureReal_mono (fun t htS => ⟨htS.1, htS.2.1, htS.2.2.trans hab⟩) (hfin 0 b)
  have hhead : F (2 * H) ≤ K * H := by
    by_cases hj : (J : ℝ) < M
    · have hk : 2 ≤ K := by
        calc
          (2 : ℝ) ≤ 2 * Real.exp (c * M - c * (J : ℝ)) :=
            le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr
              (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hj.le hc.le)))
          _ = (2 * Real.exp (c * M)) * Real.exp (-c * (J : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg,neg_mul]
          _ ≤ K := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      have hb := measureReal_mono (μ := volume)
        (show S ∩ Ioc 0 (2*H) ⊆ Ioc 0 (2*H) from inter_subset_right)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      rw [Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity : 0 ≤ 2*H)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hk hH0.le)
    · have hz : volume (S ∩ Ioc 0 (2*H)) ≤ volume (∅ : Set ℝ) := by
        apply measure_mono_ae
        filter_upwards [hs'] with t hst hmem
        have hh : h ≤ 1 :=
          ((hH H le_rfl).1.1.1 T ht).trans (hH H le_rfl).1.1.2.1
        have hle : (Ncount t (t+h) : ℝ) ≤ M := by
          dsimp only [M]
          exact_mod_cast Ncount_mono (a := t) (b := t+h) (c := 0)
            (d := 2*H+1) hmem.2.1.le (add_le_add hmem.2.2 hh)
        exact (hj ((hst hmem.1).trans_le hle)).elim
      rw [measure_empty] at hz
      have he : F (2*H) = 0 := by
        dsimp only [F,Measure.real]
        rw [nonpos_iff_eq_zero.mp hz,ENNReal.toReal_zero]
      rw [he]
      exact mul_nonneg hK hH0.le
  have hblock (U : ℝ) (hu : H ≤ U) : F (2*U) - F U ≤ K * U := by
    have hu0 := hH0.trans_le hu
    have hsub : S ∩ Ioc 0 (2*U) ⊆ (S ∩ Ioc 0 U) ∪ (S ∩ Ioc U (2*U)) := by
      intro t hm
      rcases le_or_gt t U with hle | hlt
      · exact Or.inl ⟨hm.1,hm.2.1,hle⟩
      · exact Or.inr ⟨hm.1,hlt,hm.2.2⟩
    have hun := (measureReal_mono (μ := volume) hsub
      (measure_union_lt_top (hfin 0 U).lt_top (hfin U (2*U)).lt_top).ne).trans
        (measureReal_union_le _ _)
    apply sub_le_iff_le_add'.mpr
    apply hun.trans
    apply add_le_add le_rfl
    let r := max ((J : ℝ) - D) 0
    let Z := {t : ℝ | t ∈ Icc U (2 * U) ∧
      r ≤ |discrepancy (t + argumentWidth U) - discrepancy t|}
    have hmeas : volume (S ∩ Ioc U (2*U)) ≤ volume Z := by
      apply measure_mono_ae
      filter_upwards [hs'] with t hst hmem
      have htU : t ∈ Icc U (2*U) := ⟨hmem.2.1.le,hmem.2.2⟩
      have hwidth : h ≤ argumentWidth U :=
        (hH U hu).1.1.1 T (hmem.2.1.le.trans (hs hmem.1).2)
      have hle : (Ncount t (t+h) : ℝ) ≤ Ncount t (t+argumentWidth U) := by
        exact_mod_cast Ncount_mono (a := t) (b := t+h) (c := t)
          (d := t+argumentWidth U) le_rfl (add_le_add le_rfl hwidth)
      exact ⟨htU,max_le (sub_le_iff_le_add.mpr (((hst hmem.1).le.trans hle).trans
        ((hH U hu).1.1.2.2 t htU))) (abs_nonneg _)⟩
    have hz : volume Z ≠ ⊤ := ne_of_lt ((measure_mono
      (show Z ⊆ Icc U (2*U) from fun _ hz => hz.1)).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
    refine (ENNReal.toReal_mono hz hmeas).trans
      (((hH U hu).1.2 r (le_max_right _ _)).trans ?_)
    have he : -c * r ≤ c * D + -c * (J : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left (show (J : ℝ) - D ≤ r from le_max_left _ _) hc.le]
    calc
      _ ≤ A * U * Real.exp (c * D + -c * (J : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
      _ = (A * Real.exp (c * D)) * Real.exp (-c * (J : ℝ)) * U := by rw [Real.exp_add]; ring
      _ ≤ K * U := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) hu0.le
  have hb := bound_of_dyadic_linear_weight F (fun _ => (1 : ℝ))
    (H := H) (D := K) (C := K) hH0 hK le_rfl hmono (fun _ _ _ _ _ => le_rfl)
    (fun _ _ => zero_le_one) (by simpa only [mul_one] using hhead)
    (fun U hu => by simpa only [mul_one] using hblock U hu) T ht
  dsimp only [F] at hb
  rw [inter_eq_self_of_subset_left hs, mul_one] at hb
  exact (div_le_iff₀ ht0).mpr hb

/-- All fixed unfolded widths follow from this single dyadic input. -/
theorem DyadicArgumentTail.all_widths {A c : ℝ} (hd : DyadicArgumentTail A c)
    (hA : 0 ≤ A) (hc : 0 < c) :
    ∀ q : ℝ, 0 ≤ q → ExpTranslatedCountTail q := by
  obtain ⟨B,hB,h⟩ := hd.exp_prefix hA hc
  exact (expTranslatedCountTail_all_widths_iff zero_lt_one).mpr ⟨B,c,hB,hc,h⟩

#print axioms DyadicArgumentTail.exp_prefix
#print axioms DyadicArgumentTail.all_widths

end RiemannResearch.Analysis.MicroscopicCountTail
