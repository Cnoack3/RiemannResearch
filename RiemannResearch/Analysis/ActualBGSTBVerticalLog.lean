/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualBGSTBExcessIncrements
import RiemannResearch.Analysis.ComplexLittlewoodZeros
import RiemannResearch.Analysis.ComplexLogLiftUniqueness
import RiemannResearch.Analysis.ConreyBaluyotHorizontalPhase
import RiemannResearch.RH.WeilExplicitFormula.RvM.Backlund
import RiemannResearch.RH.WeilExplicitFormula.RvM.ReZeroCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed vertical logarithms for adjacent BGSTB abscissae

Littlewood's lemma (S. M. Gonek, *Applications of mean value theorems to the
theory of the Riemann zeta-function*, Theorem 2.2) supplies the four boundary
terms. We subtract two rectangles for the unmollified zeta function with a
common right side. Backlund's horizontal real-part crossings control the two
remaining argument integrals in proportion to the separation of the lines.
-/

noncomputable section
open Complex Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The point of real part a at height t. -/
abbrev zetaLinePoint (a t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) * I

/-- The signed vertical logarithmic integral on one line. -/
def zetaVerticalLog (H T a : ℝ) : ℝ := ∫ t in H..T, Real.log ‖riemannZeta (zetaLinePoint a t)‖

/-- The three variable sides and the fixed right side avoid zeta zeros. -/
def zetaRegularRectangle (H T a : ℝ) : Prop :=
  ∀ z ∈ RectangleBorder (zetaLinePoint a H) (zetaLinePoint 2 T), riemannZeta z ≠ 0

/-- Membership in the rectangle with a fixed right side of real part two. -/
theorem zetaLinePoint_mem_rectangle_iff {H T a : ℝ} (ha : a ≤ 2) (hHT : H ≤ T) (z : ℂ) :
    z ∈ Rectangle (zetaLinePoint a H) (zetaLinePoint 2 T) ↔
      a ≤ z.re ∧ z.re ≤ 2 ∧ H ≤ z.im ∧ z.im ≤ T := by
  simpa [zetaLinePoint] using mem_Rect (z := zetaLinePoint a H) (w := zetaLinePoint 2 T)
    (by simpa [zetaLinePoint] using ha) (by simpa [zetaLinePoint] using hHT) z

/-- A single raw-zeta rectangle, with both horizontal lifts normalized at 2. -/
private theorem single_rectangle {H T a : ℝ} (hH : 0 < H) (hHT : H ≤ T)
    (ha : 1 / 2 ≤ a) (ha2 : a ≤ 2) (hreg : zetaRegularRectangle H T a) :
    ∃ B U : ℝ → ℂ, Continuous B ∧ Continuous U ∧
      (∀ x ∈ Icc a 2, exp (B x) = riemannZeta (zetaLinePoint x H)) ∧
      (∀ x ∈ Icc a 2, exp (U x) = riemannZeta (zetaLinePoint x T)) ∧
      B 2 = log (riemannZeta (zetaLinePoint 2 H)) ∧ U 2 = log (riemannZeta (zetaLinePoint 2 T)) ∧
      logRectangleBoundary riemannZeta (fun x => (B x).im) (fun x => (U x).im) a 2 H T =
        2 * Real.pi * rightLogExcessWindow H T a := by
  classical
  have han : AnalyticOnNhd ℂ riemannZeta (Rectangle (zetaLinePoint a H) (zetaLinePoint 2 T)) := by
    apply RvM.analyticOnNhd_riemannZeta
    intro h
    have h0 := ((zetaLinePoint_mem_rectangle_iff ha2 hHT 1).mp h).2.2.1
    simpa using (not_le.mpr hH) (by simpa using h0)
  obtain ⟨Z,B,U,hZ,hB,hU,hBe,hUe,hid,hBb,hUb⟩ :=
    exists_logRectangleBoundary_eq_weighted_zeros (F := riemannZeta) ha2 hHT han hreg
  have hr (t : ℝ) (_ : t ∈ Icc H T) : riemannZeta (zetaLinePoint 2 t) ∈ slitPlane := by
    exact mem_slitPlane_iff.mpr (Or.inl (RvM.re_riemannZeta_two_pos t))
  refine ⟨B,U,hB,hU,hBe,hUe,hBb,hUb hr,?_⟩
  have hset : Z = (cutoff T).filter (fun z => H < z.im ∧ a ≤ z.re) := by
    ext z
    rw [hZ, Finset.mem_filter, mem_cutoff, zetaLinePoint_mem_rectangle_iff ha2 hHT]
    constructor
    · rintro ⟨⟨hza,hz2,hzH,hzT⟩, hz⟩
      have hlt : z.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
      have him : H < z.im := lt_of_le_of_ne hzH (by
        intro he
        apply hreg z _ hz
        exact Or.inl (Or.inl (Or.inl ⟨by simpa [zetaLinePoint, uIcc_of_le ha2] using And.intro hza hz2,
          by simpa [zetaLinePoint] using he.symm⟩)))
      exact ⟨⟨⟨hz, by linarith, hlt⟩, hH.trans him, hzT⟩, him, hza⟩
    · rintro ⟨⟨hz,_,hzT⟩,him,hza⟩
      exact ⟨⟨hza, by linarith [hz.2.2], him.le,hzT⟩, hz.1⟩
  rw [hid, hset, Finset.sum_filter]
  congr 1
  unfold rightLogExcessWindow realSum
  apply Finset.sum_congr rfl
  intro z _
  by_cases hh : H < z.im
  · by_cases hz : a ≤ z.re
    · simp [hh,hz, analyticOrderNatAt, zeroMult]
    · simp [hh,hz, max_eq_left (sub_nonpos.mpr (lt_of_not_ge hz).le)]
  · simp [hh]

private theorem same_lifts {s b t : ℝ} (hs : s ≤ b) {L K : ℝ → ℂ}
    (hL : Continuous L) (hK : Continuous K)
    (heL : ∀ x ∈ Icc s b, exp (L x) = riemannZeta (zetaLinePoint x t))
    (heK : ∀ x ∈ Icc s b, exp (K x) = riemannZeta (zetaLinePoint x t)) (hb : L b = K b) :
    EqOn L K (Icc s b) :=
  logLifts_eqOn_of_exp_eq isPreconnected_Icc hL.continuousOn hK.continuousOn
    (fun x hx => (heL x hx).trans (heK x hx).symm) (right_mem_Icc.mpr hs) hb

private theorem cap_sub {a s : ℝ} (hs : s ≤ 2) {L K : ℝ → ℂ} (hc : Continuous L)
    (he : EqOn L K (Icc s 2)) :
    (∫ x in a..2, (L x).im) - (∫ x in s..2, (K x).im) = ∫ x in a..s, (L x).im := by
  have h := (continuous_im.comp hc).intervalIntegrable (μ := volume)
  have hh : (∫ x in s..2, (L x).im) = ∫ x in s..2, (K x).im := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    exact fun x hx => congrArg Complex.im (he hx)
  have hadd : (∫ x in a..s, (L x).im) + (∫ x in s..2, (L x).im) = ∫ x in a..2, (L x).im :=
    intervalIntegral.integral_add_adjacent_intervals (h a s) (h s 2)
  rw [← hh, ← hadd, add_sub_cancel_right]

/-- Subtracting the nested rectangles cancels the common vertical integral
and the overlapping horizontal arguments. Analytic multiplicities are exact. -/
theorem zeta_adjacent_signed_littlewood {H T a s : ℝ} (hH : 0 < H) (hHT : H ≤ T)
    (ha : 1 / 2 ≤ a) (has : a ≤ s) (hs : s ≤ 2)
    (hra : zetaRegularRectangle H T a) (hrs : zetaRegularRectangle H T s) :
    ∃ B U : ℝ → ℂ, Continuous B ∧ Continuous U ∧
      (∀ x ∈ Icc a 2, exp (B x) = riemannZeta (zetaLinePoint x H)) ∧
      (∀ x ∈ Icc a 2, exp (U x) = riemannZeta (zetaLinePoint x T)) ∧
      B 2 = log (riemannZeta (zetaLinePoint 2 H)) ∧ U 2 = log (riemannZeta (zetaLinePoint 2 T)) ∧
      2 * Real.pi * (rightLogExcessWindow H T a - rightLogExcessWindow H T s) =
        zetaVerticalLog H T a - zetaVerticalLog H T s +
          (∫ x in a..s, (U x).im) - (∫ x in a..s, (B x).im) := by
  obtain ⟨B,U,hB,hU,hBe,hUe,hB2,hU2,hid⟩ := single_rectangle hH hHT ha (has.trans hs) hra
  obtain ⟨B',U',hB',hU',hBe',hUe',hB2',hU2',hid'⟩ :=
    single_rectangle hH hHT (ha.trans has) hs hrs
  have hbot := cap_sub (a := a) hs hB (same_lifts hs hB hB'
    (fun x hx => hBe x ⟨has.trans hx.1, hx.2⟩) hBe' (hB2.trans hB2'.symm))
  have htop := cap_sub (a := a) hs hU (same_lifts hs hU hU'
    (fun x hx => hUe x ⟨has.trans hx.1, hx.2⟩) hUe' (hU2.trans hU2'.symm))
  refine ⟨B,U,hB,hU,hBe,hUe,hB2,hU2,?_⟩
  unfold logRectangleBoundary at hid hid'
  unfold zetaVerticalLog
  linarith only [hid, hid', hbot, htop]

/-- A normalized logarithm has imaginary part bounded by the horizontal
Backlund crossing count, at every abscissa in the rectangle. -/
private theorem arg_bound {t a : ℝ} (ht : 4 ≤ t) (ha : 1 / 2 ≤ a) (ha2 : a ≤ 2)
    {L : ℝ → ℂ} (hL : Continuous L)
    (he : ∀ x ∈ Icc a 2, exp (L x) = riemannZeta (zetaLinePoint x t))
    (h2 : L 2 = log (riemannZeta (zetaLinePoint 2 t))) :
    ∀ x ∈ Icc a 2, |(L x).im| ≤ (((RvM.reZeroSet t).ncard : ℝ) + 3) * Real.pi := by
  classical
  have hfin := (RvM.reZeroSet_card_le_at t ht).1
  let S := hfin.toFinset
  have hc : ∀ x ∈ Icc a 2, Real.cos (L x).im = 0 → x ∈ S := by
    intro x hx hz
    apply hfin.mem_toFinset.mpr
    refine RvM.mem_reZeroSet.mpr ⟨⟨ha.trans hx.1, hx.2⟩, ?_⟩
    rw [← he x hx, exp_re, hz, mul_zero]
  have hosc := ConreyBaluyot.continuous_phase_uniform_le_of_crossing_cover
    (fun x => (L x).im) a 2 S ha2 (continuous_im.comp hL).continuousOn hc
  have hanchor : |(L 2).im| ≤ Real.pi := by rw [h2, log_im]; exact abs_arg_le_pi _
  intro x hx
  have hcard : S.card = (RvM.reZeroSet t).ncard := by simp [S, Set.ncard_eq_toFinset_card _ hfin]
  have hd := hosc x hx
  rw [hcard] at hd
  have hu := abs_add_le ((L x).im - (L 2).im) (L 2).im
  rw [sub_add_cancel] at hu
  linarith only [hu, hd, hanchor]

/-- The normalized error in the signed vertical integral is uniformly
logarithmic. The factor s-a survives even for shrinking rectangles. -/
theorem exists_zeta_adjacent_log_error :
    ∃ C : ℝ, 0 < C ∧ ∀ H T a s : ℝ, 4 ≤ H → H ≤ T → 1 / 2 ≤ a → a ≤ s → s ≤ 2 →
      zetaRegularRectangle H T a → zetaRegularRectangle H T s →
      |2 * Real.pi * (rightLogExcessWindow H T a - rightLogExcessWindow H T s) -
        (zetaVerticalLog H T a - zetaVerticalLog H T s)| ≤ (s - a) * (C * (1 + Real.log T)) := by
  let J := 1 / Real.log ((0.9 : ℝ) / 0.8) * (|Real.log (6 * (20 / 3 : ℝ))| + 2 * max (1 : ℝ) 0)
  have hJ : 0 < J := by
    have hp : 0 < Real.log ((0.9 : ℝ) / 0.8) := Real.log_pos (by norm_num)
    dsimp [J]
    positivity
  refine ⟨2 * (J + 3) * Real.pi, by positivity, ?_⟩
  intro H T a s hH hHT ha has hs hra hrs
  have hp : 0 < H := by linarith
  have ht4 := hH.trans hHT
  obtain ⟨B,U,hB,hU,hBe,hUe,hB2,hU2,hid⟩ :=
    zeta_adjacent_signed_littlewood hp hHT ha has hs hra hrs
  let A := ((J + 3) * Real.pi) * (1 + Real.log T)
  have hbound {t : ℝ} (h4 : 4 ≤ t) (ht : t ≤ T) {V : ℝ → ℂ} (hV : Continuous V)
      (heV : ∀ x ∈ Icc a 2, exp (V x) = riemannZeta (zetaLinePoint x t))
      (hbV : V 2 = log (riemannZeta (zetaLinePoint 2 t))) :
      |∫ x in a..s, (V x).im| ≤ A * (s - a) := by
    have hcard : ((RvM.reZeroSet t).ncard : ℝ) ≤ J * Real.log t :=
      (RvM.reZeroSet_card_le_at t h4).2
    have hlog := Real.log_le_log (by linarith : 0 < t) ht
    have hLT := Real.log_nonneg (show 1 ≤ T by linarith)
    have hx := arg_bound h4 ha (has.trans hs) hV heV hbV
    have hh : ‖∫ x in a..s, (V x).im‖ ≤ A * |s - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x h
      rw [uIoc_of_le has] at h
      rw [Real.norm_eq_abs]
      refine (hx x ⟨h.1.le, h.2.trans hs⟩).trans ?_
      have hj := mul_le_mul_of_nonneg_left hlog hJ.le
      have hcoeff : ((RvM.reZeroSet t).ncard : ℝ) + 3 ≤ (J + 3) * (1 + Real.log T) := by
        linarith only [hcard, hj, hLT, hJ.le]
      calc
        _ ≤ ((J + 3) * (1 + Real.log T)) * Real.pi :=
          mul_le_mul_of_nonneg_right hcoeff Real.pi_pos.le
        _ = A := by dsimp [A]; ring
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr has)] using hh
  have hbot := hbound hH hHT hB hBe hB2
  have htop := hbound ht4 le_rfl hU hUe hU2
  rw [hid, show zetaVerticalLog H T a - zetaVerticalLog H T s +
        (∫ x in a..s, (U x).im) - (∫ x in a..s, (B x).im) -
        (zetaVerticalLog H T a - zetaVerticalLog H T s) =
        (∫ x in a..s, (U x).im) - (∫ x in a..s, (B x).im) by ring]
  refine (abs_sub _ _).trans ((add_le_add htop hbot).trans_eq ?_)
  dsimp [A]
  ring

/-- Removing a fixed lower height splits the cumulative excess exactly,
including zeros at that lower height in the first summand. -/
theorem rightLogExcessWindow_split_height {H T : ℝ} (hHT : H ≤ T) (a : ℝ) :
    rightLogExcessWindow 0 T a =
      rightLogExcessWindow 0 H a + rightLogExcessWindow H T a := by
  classical
  have hf : (cutoff T).filter (fun z => z.im ≤ H) = cutoff H := by
    ext z
    rw [Finset.mem_filter, mem_cutoff, mem_cutoff]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.1, h.2.2.trans hHT⟩, h.2.2⟩⟩
  unfold rightLogExcessWindow realSum
  rw [← hf, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hp := (mem_cutoff.mp hz).2.1
  by_cases h : z.im ≤ H
  · simp [h, hp, not_lt.mpr h]
  · simp [h, hp, lt_of_not_ge h]

/-- For any fixed lower height the finite initial segment can be included in
the same logarithmic error, uniformly in both abscissae and the upper height. -/
theorem exists_zeta_cumulative_adjacent_log_error (H : ℝ) (hH : 4 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ T a s : ℝ, H ≤ T → 1 / 2 ≤ a → a ≤ s → s ≤ 2 →
      zetaRegularRectangle H T a → zetaRegularRectangle H T s →
      |2 * Real.pi * (rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s) -
        (zetaVerticalLog H T a - zetaVerticalLog H T s)| ≤ (s-a) * (C * (1+Real.log T)) := by
  obtain ⟨K,hK,herr⟩ := exists_zeta_adjacent_log_error
  let M := realSum H (fun _ => 1)
  have hM : 0 ≤ M := realSum_nonneg _ _ (fun _ _ => by norm_num)
  refine ⟨K + 2 * Real.pi * M, by positivity, ?_⟩
  intro T a s hHT ha has hs hra hrs
  have hc : rightInclusiveWindow 0 H a ≤ M := by
    unfold rightInclusiveWindow M
    apply realSum_mono
    intro z _
    split_ifs <;> norm_num
  have hb := rightLogExcessWindow_sub_bounds 0 H a s has
  have hn := le_trans (mul_nonneg (sub_nonneg.mpr has) (rightInclusiveWindow_nonneg 0 H s)) hb.1
  have hu := hb.2.trans (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr has))
  have hhead : |2 * Real.pi * (rightLogExcessWindow 0 H a - rightLogExcessWindow 0 H s)| ≤
      (s-a) * (2 * Real.pi * M) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hn)]
    calc
      _ ≤ 2 * Real.pi * ((s-a) * M) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring
  rw [rightLogExcessWindow_split_height hHT a, rightLogExcessWindow_split_height hHT s]
  have hsum :
      2 * Real.pi * (rightLogExcessWindow 0 H a + rightLogExcessWindow H T a -
        (rightLogExcessWindow 0 H s + rightLogExcessWindow H T s)) -
        (zetaVerticalLog H T a - zetaVerticalLog H T s) =
      2 * Real.pi * (rightLogExcessWindow 0 H a - rightLogExcessWindow 0 H s) +
        (2 * Real.pi * (rightLogExcessWindow H T a - rightLogExcessWindow H T s) -
          (zetaVerticalLog H T a - zetaVerticalLog H T s)) := by ring
  rw [hsum]
  have hwindow := herr H T a s hH hHT ha has hs hra hrs
  refine (abs_add_le _ _).trans ((add_le_add hhead hwindow).trans ?_)
  have hlog := Real.log_nonneg (show 1 ≤ T by linarith)
  have hmass := mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hM
  have hprod := mul_nonneg (mul_nonneg (sub_nonneg.mpr has) hmass) hlog
  linarith only [hprod]

/-- At every fixed b below one the difference between the signed vertical
mean and the cumulative zero increment is little-o at the grid scale.
The height threshold is chosen before either abscissa or the width. -/
theorem zeta_cumulative_adjacent_log_error_little_o {H b : ℝ} (hH : 4 ≤ H) (hb : b < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ a s : ℝ,
      1 / 2 ≤ a → a ≤ b → a ≤ s → s ≤ 2 →
      zetaRegularRectangle H T a → zetaRegularRectangle H T s →
      |2 * Real.pi * (rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s) -
        (zetaVerticalLog H T a - zetaVerticalLog H T s)| ≤ (s-a) * (ε * T ^ (2*(1-a))) := by
  obtain ⟨C,hC,herr⟩ := exists_zeta_cumulative_adjacent_log_error H hH
  intro ε hε
  have hd : 0 < 2 * (1-b) := by linarith
  have h2C : 0 < 2 * C := by positivity
  have hl := (isLittleO_log_rpow_atTop hd).bound (div_pos hε h2C)
  filter_upwards [hl, eventually_ge_atTop H,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hlT hHT hlog
  intro a s ha hab has hs hra hrs
  have h1 : 1 ≤ T := by linarith
  have hp : 0 < T := by linarith
  change ‖Real.log T‖ ≤ ε / (2 * C) * ‖T ^ (2*(1-b))‖ at hlT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log T),
    abs_of_pos (Real.rpow_pos_of_pos hp _)] at hlT
  have hpow : T ^ (2*(1-b)) ≤ T ^ (2*(1-a)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  apply (herr T a s hHT ha has hs hra hrs).trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr has)
  calc
    C * (1+Real.log T) ≤ (2*C) * Real.log T := by
      nlinarith only [mul_nonneg hC.le (sub_nonneg.mpr hlog)]
    _ ≤ (2*C) * (ε / (2*C) * T ^ (2*(1-b))) := mul_le_mul_of_nonneg_left hlT h2C.le
    _ = ε * T ^ (2*(1-b)) := by field_simp
    _ ≤ ε * T ^ (2*(1-a)) := mul_le_mul_of_nonneg_left hpow hε.le

end RiemannResearch.Analysis.ActualZeroOrdinate
