import RiemannResearch.Analysis.ConreyBaluyotLambertNormalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import RiemannResearch.Analysis.MonotoneMesh
import RiemannResearch.Analysis.ConreyBaluyotTransitionProfile
import RiemannResearch.NumberTheory.GcdWindowMoments

/-! # Corrected Lambert transition profile

The integral of the normalized Lambert deficit supplies the amplitude in
Baluyot’s weight. The one-sided mesh error controls actual complex mollifier
coefficients and the complete finite diagonal. -/

noncomputable section
open Complex MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot

/-- The Lambert defect divided by its argument. -/
def lambertDefectRatio (u : ℝ) : ℝ := 1 / u - 1 / (Real.exp u - 1)

theorem lambertDefectRatio_pos {u : ℝ} (hu : 0 < u) : 0 < lambertDefectRatio u := by
  have h := Real.add_one_lt_exp hu.ne'
  apply sub_pos.mpr
  exact one_div_lt_one_div_of_lt hu (by linarith only [h])

theorem lambertDefectRatio_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ lambertDefectRatio u :=
  (lambertDefectRatio_pos hu).le

theorem lambertDefectRatio_le_inv {u : ℝ} (hu : 0 < u) : lambertDefectRatio u ≤ 1 / u :=
  sub_le_self _ (one_div_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu.le)))

theorem lambertDefectRatio_le_half {u : ℝ} (hu : 0 < u) : lambertDefectRatio u ≤ 1 / 2 := by
  let F := fun t : ℝ => t * (Real.exp t + 1) - 2 * (Real.exp t - 1)
  have hder (t : ℝ) : HasDerivAt F (1 - Real.exp t + t * Real.exp t) t := by
    apply (((hasDerivAt_id t).mul ((Real.hasDerivAt_exp t).add_const 1)).sub
      (((Real.hasDerivAt_exp t).sub_const 1).const_mul 2)).congr_deriv
    change 1 * (Real.exp t + 1) + t * Real.exp t - 2 * Real.exp t = _
    ring
  have hmono : Monotone F := monotone_of_deriv_nonneg
    (fun t => (hder t).differentiableAt) (fun t => by
      rw [(hder t).deriv]
      have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
      linarith only [he])
  have h := hmono hu.le
  simp only [F, zero_mul, Real.exp_zero, sub_self, mul_zero] at h
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  unfold lambertDefectRatio
  rw [div_sub_div 1 1 hu.ne' he.ne', div_le_div_iff₀ (mul_pos hu he) (by norm_num)]
  nlinarith only [h]

theorem lambertDefectRatio_antitoneOn : AntitoneOn lambertDefectRatio (Set.Ioi 0) := by
  have hd (u : ℝ) (hu : 0 < u) :
      HasDerivAt lambertDefectRatio (-1 / u ^ 2 + Real.exp u / (Real.exp u - 1) ^ 2) u := by
    have he : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
    apply (((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) hu.ne').sub
      ((hasDerivAt_const u (1 : ℝ)).div ((Real.hasDerivAt_exp u).sub_const 1) he)).congr_deriv
    change (0 * u - 1 * 1) / u ^ 2 - (0 * (Real.exp u - 1) - 1 * Real.exp u) / (Real.exp u - 1) ^ 2 = _
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
  intro u hu
  have hp : 0 < u := interior_subset hu
  rw [(hd u hp).deriv]
  let E := Real.exp (u / 2)
  have hE : 0 < E := Real.exp_pos _
  have ht := Real.self_le_sinh_iff.mpr (show 0 ≤ u / 2 by positivity)
  rw [Real.sinh_eq, Real.exp_neg] at ht
  have hmul := mul_le_mul_of_nonneg_right ht hE.le
  have hEE : Real.exp u = E * E := by
    dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  have huE : u * E ≤ Real.exp u - 1 := by
    change u / 2 * E ≤ (E - E⁻¹) / 2 * E at hmul
    have hi : E⁻¹ * E = 1 := inv_mul_cancel₀ hE.ne'
    rw [hEE]
    linarith only [hmul, hi]
  have hs := pow_le_pow_left₀ (mul_nonneg hp.le hE.le) huE 2
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hp)
  have hratio : Real.exp u / (Real.exp u - 1) ^ 2 ≤ 1 / u ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos he) (sq_pos_of_pos hp)]
    rw [hEE] at *
    nlinarith only [hs]
  rw [neg_div]
  linarith only [hratio]

open MeasureTheory

/-- Normalized continuum mass of the Lambert deficit. -/
noncomputable def lambertCorrectionAmplitude (σ : ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), t ^ (-(2 * σ - 1)) * lambertDefectRatio t) /
    (riemannZeta ((2 * σ : ℝ) : ℂ)).re

/-- A right Riemann sum for the Lambert deficit gives a one-sided
approximation to the actual weight at every positive scale. -/
theorem weight_re_corrected_profile {σ x : ℝ} (hσ : 1 / 2 < σ)
    (hd : 2 * σ - 1 ≤ 1 / 2) (hx : 0 < x) :
    0 ≤ (weight σ x).re - (1 - lambertCorrectionAmplitude σ * x ^ (-(2 * σ - 1))) ∧
    (weight σ x).re - (1 - lambertCorrectionAmplitude σ * x ^ (-(2 * σ - 1))) ≤ (2 * σ - 1) / x := by
  let d := 2 * σ - 1
  let P := x ^ (-d)
  let Z := (riemannZeta ((2 * σ : ℝ) : ℂ)).re
  let h := 1 / x
  let q := fun t : ℝ => t ^ (-d) * lambertDefectRatio t
  let I := ∫ t in Set.Ioi (0 : ℝ), q t
  let F := fun j : ℕ => q (((j : ℝ) + 1) * h)
  have hp : 0 < P := Real.rpow_pos_of_pos hx _
  have hh : 0 < h := one_div_pos.mpr hx
  have hdp : 0 < d := by dsimp [d]; linarith
  have hdhalf : d ≤ 1 / 2 := hd
  have hd1 : d < 1 := by linarith
  let mass := fun (s : ℝ) (j : ℕ) => ((j : ℝ) + 1) ^ (-s)
  let scaledRow := fun (s z : ℝ) (j : ℕ) => mass (2 * s) j *
    lambertFactor (((j : ℝ) + 1) / z)
  obtain ⟨hms, hgs⟩ := weight_lambert_mass_hasSum hσ hx
  have hZ : ∑' j, mass (2 * σ) j = Z := hms.tsum_eq
  have hmass (j : ℕ) : mass (2 * σ) j = ((j : ℝ) + 1) ^ (-1 - d) := by
    unfold mass; congr 1; dsimp [d]; ring
  have hzlo : 1 / d ≤ Z := by
    rw [← hZ, tsum_congr hmass]; exact (PowerSumCutoff.mass_bounds hdp).1
  have hzpos := (one_div_pos.mpr hdp).trans_le hzlo
  have hqd : AntitoneOn q (Set.Ioi 0) := by
    intro u hu v hv huv
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hu huv (neg_nonpos.mpr hdp.le))
      (lambertDefectRatio_antitoneOn hu hv huv) (lambertDefectRatio_nonneg hv)
      (Real.rpow_nonneg hu.le _)
  have hqp (t : ℝ) (ht : 0 < t) : 0 ≤ q t :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (lambertDefectRatio_nonneg ht)
  have hqh (t : ℝ) (ht : 0 < t) : q t ≤ t ^ (-d) / 2 :=
    (mul_le_mul_of_nonneg_left (lambertDefectRatio_le_half ht) (Real.rpow_nonneg ht.le _)).trans_eq
      (by ring)
  have hqt (t : ℝ) (ht : 0 < t) : q t ≤ t ^ (-1 - d) := by
    rw [show - 1 - d = -d - 1 by ring, Real.rpow_sub_one ht.ne']
    exact (mul_le_mul_of_nonneg_left (lambertDefectRatio_le_inv ht) (Real.rpow_nonneg ht.le _)).trans_eq
      (by ring)
  have hm : Measurable q := by dsimp [q, lambertDefectRatio]; fun_prop
  have hqi := MonotoneMesh.integrable_of_power_bounds hdp hd1 hm hqp hqh hqt
  have hmesh := MonotoneMesh.right_sum_bounds hh hqd hqp hqi
  have hcap := MonotoneMesh.first_cell_le hh hd1 hqi hqh
  change 0 ≤ I - h * (∑' j, F j) ∧ I - h * (∑' j, F j) ≤ _ at hmesh
  have hdiff (j : ℕ) : mass (2 * σ) j - scaledRow σ x j = P * h * F j := by
    let m : ℝ := (j : ℝ) + 1
    have hmpos : 0 < m := by dsimp [m]; positivity
    have hf : F j = (m ^ (-d) / P) * (1 / (m / x) - 1 / (Real.exp (m / x) - 1)) := by
      dsimp only [F, q, lambertDefectRatio, h, m, P]
      rw [mul_one_div, Real.div_rpow hmpos.le hx.le]
    have hm' : mass (2 * σ) j = m ^ (-d) / m := by
      rw [hmass, show - 1 - d = -d - 1 by ring, Real.rpow_sub_one hmpos.ne']
    change mass (2 * σ) j - mass (2 * σ) j * (m / x / (Real.exp (m / x) - 1)) = P * h * F j
    rw [hm', hf]
    dsimp only [h]
    have hb := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hmpos hx))
    field_simp <;> ring
  have hsub := (hms.sub hgs).tsum_eq
  change (∑' j, (mass (2 * σ) j - scaledRow σ x j)) =
    Z - (weight σ x).re * Z at hsub
  rw [tsum_congr hdiff, tsum_mul_left] at hsub
  change P * h * (∑' j, F j) = Z - (weight σ x).re * Z at hsub
  have hid : ((weight σ x).re - (1 - lambertCorrectionAmplitude σ * P)) * Z =
      P * (I - h * (∑' j, F j)) := by
    change ((weight σ x).re - (1 - (I / Z) * P)) * Z = _
    have hc : I / Z * P * Z = I * P := by field_simp
    linarith only [hc, hsub]
  have hscale : P * h ^ (1 - d) = h := by
    dsimp only [P, h]
    rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      ← Real.rpow_add hx, show - d + -(1 - d) = -1 by ring, Real.rpow_neg_one]
  have hsmall : P * (I - h * (∑' j, F j)) ≤ h := by
    have hle := mul_le_mul_of_nonneg_left (hmesh.2.trans hcap) hp.le
    refine hle.trans ?_
    rw [← mul_div_assoc, hscale]
    exact div_le_self hh.le (by linarith)
  constructor
  · change 0 ≤ (weight σ x).re - (1 - lambertCorrectionAmplitude σ * P)
    apply le_of_mul_le_mul_right _ hzpos
    rw [zero_mul, hid]; exact mul_nonneg hp.le hmesh.1
  · change (weight σ x).re - (1 - lambertCorrectionAmplitude σ * P) ≤ d / x
    apply le_of_mul_le_mul_right _ hzpos
    rw [hid]
    have hdz := (div_le_iff₀ hdp).mp hzlo
    have hle := mul_le_mul_of_nonneg_left hdz hh.le
    rw [mul_one] at hle
    exact (hsmall.trans hle).trans_eq (by dsimp [h]; ring)


/-- At unit length the geometric envelope has total mass at most 24/25. -/
theorem weight_one_mul_zeta_le {σ : ℝ} (hσ : 1 / 2 < σ) :
    (weight σ 1).re * (riemannZeta ((2 * σ : ℝ) : ℂ)).re ≤ 24 / 25 := by
  let q := Real.exp (-1)
  have hE : (8 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hq : q ≤ 3 / 8 := by
    dsimp only [q]
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [hE]
  have hqpos : 0 < q := Real.exp_pos _
  have hg := (hasSum_geometric_of_lt_one hqpos.le (by linarith only [hq] : q < 1)).mul_left ((8 / 5) * q)
  have hr (j : ℕ) : weightLambertRow σ 1 (j + 1) ≤ ((8 / 5) * q) * q ^ j := by
    let v := (j : ℝ) + 1
    have h1 : 1 ≤ v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have he := hE.trans (Real.exp_le_exp.mpr h1)
    have hp := Real.one_le_rpow h1 (show 0 ≤ 2 * σ - 1 by linarith)
    have hi : (v ^ (2 * σ - 1))⁻¹ ≤ 1 := (inv_le_one₀ ((zero_lt_one.trans_le hp))).mpr hp
    have hden : 0 < Real.exp v - 1 := by linarith only [he]
    have hfactor : 1 / (Real.exp v - 1) ≤ (8 / 5) * Real.exp (-v) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ hden (Real.exp_pos _)).mpr
      linarith only [he]
    have heq : Real.exp (-v) = q * q ^ j := by
      dsimp only [q, v]
      rw [show - ((j : ℝ) + 1) = -1 + (j : ℝ) * (-1) by ring, Real.exp_add, Real.exp_nat_mul]
    simp only [weightLambertRow, Nat.succ_ne_zero,↓reduceIte, Nat.cast_add, Nat.cast_one, div_one]
    calc
      _ ≤ 1 / (Real.exp v - 1) := div_le_div_of_nonneg_right hi hden.le
      _ ≤ (8 / 5) * Real.exp (-v) := hfactor
      _ = _ := by rw [heq]; ring
  have hsum := summable_weightLambertRow σ (by norm_num : (0 : ℝ)<1)
  have hsplit := hsum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, show weightLambertRow σ 1 0 = 0 by simp [weightLambertRow],
    zero_add] at hsplit
  have hs := ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum hr hg.summable
  rw [hsplit, hg.tsum_eq] at hs
  have hgeom : ((8 / 5) * q) * (1 - q)⁻¹ ≤ 24 / 25 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by linarith only [hq])).mpr
    linarith only [hq]
  have hz : riemannZeta ((2 * σ : ℝ) : ℂ) = ((riemannZeta ((2 * σ : ℝ) : ℂ)).re : ℂ) := by
    rw [riemannZeta_real_eq_tsum_norm (by linarith)]; simp
  have h := congrArg Complex.re (weight_mul_scale_zeta_eq_lambert hσ (by norm_num : (0 : ℝ)<1))
  rw [hz] at h
  simp only [Complex.ofReal_one, one_mul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, Complex.ofReal_re] at h
  exact h.le.trans (hs.trans hgeom)

private theorem weight_one_le_of_power_lower {σ : ℝ} (hσ : 1 / 2 < σ)
    (hZ : 1 / (2 * σ - 1) ≤ (riemannZeta ((2 * σ : ℝ) : ℂ)).re) :
    (weight σ 1).re ≤ 2 * σ - 1 := by
  have hd : 0 < 2 * σ - 1 := by linarith
  have h := mul_le_mul_of_nonneg_left hZ (weight_re_pos_of_pos hσ zero_lt_one).le
  have he : (weight σ 1).re / (2 * σ - 1) ≤ 1 := calc
    _ = (weight σ 1).re * (1 / (2 * σ - 1)) := by ring
    _ ≤ _ := (h.trans (weight_one_mul_zeta_le hσ)).trans (by norm_num : (24 / 25 : ℝ) ≤ 1)
  simpa only [one_mul] using (div_le_iff₀ hd).mp he

private theorem amplitude_le_of_corrected_one {W A d : ℝ} (hw : 0 ≤ W) (hd : W ≤ d)
    (hl : 0 ≤ W - (1 - A)) (hu : W - (1 - A) ≤ d) :
    |1 - A| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩

private theorem transition_error_two_of_corrected {x W A d : ℝ} (hx : 1 ≤ x)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hA : |1 - A| ≤ d)
    (hlo : 0 ≤ W - (1 - A * x ^ (-d))) (hhi : W - (1 - A * x ^ (-d)) ≤ d / x) :
    |W - (1 - x ^ (-d))| ≤ 2 * d * x ^ (-d) := by
  have hxpos := zero_lt_one.trans_le hx
  have hpow : x⁻¹ ≤ x ^ (-d) := by
    simpa only [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (-1 : ℝ) ≤ -d by linarith)
  have hscale : d / x ≤ d * x ^ (-d) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hpow hd
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp hA).1 (Real.rpow_nonneg hxpos.le (-d))
  have hu := mul_le_mul_of_nonneg_right (abs_le.mp hA).2 (Real.rpow_nonneg hxpos.le (-d))
  have hpos := mul_nonneg hd (Real.rpow_nonneg hxpos.le (-d))
  apply abs_le.mpr
  constructor <;> linarith only [hlo, hhi.trans hscale, hl, hu, hpos]

/-- Unit-length normalization controls the bias of the corrected amplitude. -/
theorem weight_one_le_transition_delta {σ : ℝ} (hσ : 1 / 2 < σ) :
    (weight σ 1).re ≤ 2 * σ - 1 :=
  weight_one_le_of_power_lower hσ (weightZeta_power_bounds hσ).1

theorem lambertCorrectionAmplitude_bias {σ : ℝ} (hσ : 1 / 2 < σ)
    (hd : 2 * σ - 1 ≤ 1 / 2) : |1 - lambertCorrectionAmplitude σ| ≤ 2 * σ - 1 := by
  have h := weight_re_corrected_profile hσ hd (by norm_num : (0 : ℝ)<1)
  simp only [Real.one_rpow, mul_one, div_one] at h
  exact amplitude_le_of_corrected_one (weight_re_pos_of_pos hσ zero_lt_one).le
    (weight_one_le_transition_delta hσ) h.1 h.2

/-- The scalar correction gives a factor two on the complete transition strip. -/
theorem weight_re_transition_approx_two {σ x : ℝ} (hσ : 1 / 2 < σ)
    (hd : 2 * σ - 1 ≤ 1 / 2) (hx : 1 ≤ x) :
    |(weight σ x).re - (1 - x ^ (-(2 * σ - 1)))| ≤ 2 * (2 * σ - 1) * x ^ (-(2 * σ - 1)) := by
  have h := weight_re_corrected_profile hσ hd (zero_lt_one.trans_le hx)
  exact transition_error_two_of_corrected hx (by linarith) (by linarith)
    (lambertCorrectionAmplitude_bias hσ hd) h.1 h.2


/-- The amplitude-corrected compact profile, extended by zero above its length. -/
def correctedCompactMollifierCoefficient (A δ y : ℝ) (n : ℕ) : ℂ :=
  if (n : ℝ) ≤ y then (ArithmeticFunction.moebius n : ℂ) *
    (((1 - A * ((n : ℝ) / y) ^ δ) / (1 - A * y ^ (-δ)) : ℝ) : ℂ) else 0

/-- Positive one-sided remainders in the numerator and denominator give a
linear taper in the normalized error. -/
private theorem corrected_ratio_bound {X Y V W E e : ℝ}
    (hY : 0 < Y) (hW : 1 / 4 ≤ W) (hq : 0 ≤ X / Y) (hq1 : X / Y ≤ 1)
    (hX : 0 ≤ X - V ∧ X - V ≤ E) (hr : 0 ≤ Y - W ∧ Y - W ≤ e)
    (he : e ≤ E) : |X / Y - V / W| ≤ 4 * E := by
  have hw : 0 < W := by linarith
  have hE := hX.1.trans hX.2
  have hp := mul_nonneg hq hr.1
  have hm := (mul_le_mul_of_nonneg_right hq1 hr.1).trans
    ((one_mul _).le.trans (hr.2.trans he))
  have hdiff : |(X - V) - X / Y * (Y - W)| ≤ E := by
    exact abs_le.mpr ⟨by linarith only [hm, hX.1], by linarith only [hp, hX.2]⟩
  have hEq : X / Y - V / W = ((X - V) - X / Y * (Y - W)) / W := by
    field_simp <;> ring
  rw [hEq, abs_div, abs_of_pos hw]
  apply (div_le_iff₀ hw).mpr
  linarith only [hdiff, mul_le_mul_of_nonneg_left hW hE]

theorem mollifierCoefficient_corrected_error {σ y : ℝ} {n : ℕ}
    (hσ : 1 / 2 < σ) (hd : 2 * σ - 1 ≤ 1 / 2) (hy : 6 ≤ y)
    (hw : 1 / 3 ≤ (weight σ y).re) (hn : 0 < n) (hny : (n : ℝ) ≤ y) :
    ‖mollifierCoefficient σ y n -
        correctedCompactMollifierCoefficient (lambertCorrectionAmplitude σ) (2 * σ - 1) y n‖ ≤
      4 * (2 * σ - 1) * ((n : ℝ) / y) := by
  let δ := 2 * σ - 1
  let A := lambertCorrectionAmplitude σ
  have hd0 : 0 < δ := by dsimp [δ]; linarith
  have hy0 : 0 < y := by linarith
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx := div_pos hy0 hn0
  have hxy : y / (n : ℝ) ≤ y := div_le_self hy0.le hn1
  have hpow : (y / (n : ℝ)) ^ (-δ) = ((n : ℝ) / y) ^ δ := by
    rw [Real.rpow_neg hx.le, ← Real.inv_rpow hx.le, inv_div]
  have hyR := weight_re_corrected_profile hσ hd hy0
  have hxR := weight_re_corrected_profile hσ hd hx
  change 0 ≤ _ - (1 - A * (y / (n : ℝ)) ^ (-δ)) ∧
    (weight σ (y / n)).re - (1 - A * (y / (n : ℝ)) ^ (-δ)) ≤ δ / (y / n) at hxR
  rw [hpow] at hxR
  have hW : 1 / 4 ≤ 1 - A * y ^ (-δ) := by
    have he : δ / y ≤ 1 / 12 := (div_le_iff₀ hy0).mpr (by
      change 2 * σ - 1 ≤ _; linarith only [hd, hy])
    linarith only [he, hyR.2, hw]
  have hwp := weight_re_pos_of_pos hσ hy0
  have hq1 := (div_le_one hwp).mpr (weight_re_mono_scale hσ hx hxy)
  have hrat := corrected_ratio_bound hwp hW
    (div_nonneg (weight_re_pos_of_pos hσ hx).le hwp.le) hq1 hxR hyR
    (div_le_div_of_nonneg_left hd0.le hx hxy)
  have hreal (x : ℝ) (hx : 0 < x) : weight σ x = ((weight σ x).re : ℂ) := by
    apply Complex.ext <;> simp [weight_im_eq_zero (σ := σ) hx]
  have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  rw [correctedCompactMollifierCoefficient, if_pos hny, mollifierCoefficient, hreal _ hx,
    hreal _ hy0, ← Complex.ofReal_div, ← mul_sub, ← Complex.ofReal_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
  rw [one_mul]
  exact hrat.trans_eq (by change 4 * (δ / (y / n)) = 4 * δ * (n / y); field_simp)

/-- Absolute weighted head error, uniform up to every integer cutoff below y. -/
theorem mollifierCoefficient_corrected_head_mass {σ y : ℝ} {N : ℕ}
    (hσ : 1 / 2 < σ) (hd : 2 * σ - 1 ≤ 1 / 2) (hy : 6 ≤ y)
    (hw : 1 / 3 ≤ (weight σ y).re) (hN : 0 < N) (hNy : (N : ℝ) ≤ y) :
    (∑ n ∈ Finset.Icc 1 N, ‖mollifierCoefficient σ y n -
        correctedCompactMollifierCoefficient (lambertCorrectionAmplitude σ) (2 * σ - 1) y n‖ *
        (n : ℝ) ^ (-(1 + (2 * σ - 1)))) ≤ 8 * (2 * σ - 1) * y ^ (-(2 * σ - 1)) := by
  let d := 2 * σ - 1
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd1 : 0 < 1 - d := by dsimp [d]; linarith
  have hy0 : 0 < y := by linarith
  let C := 4 * d / y
  have hC : 0 ≤ C := div_nonneg (by positivity) hy0.le
  have hsum := RiemannResearch.NumberTheory.sum_Icc_rpow_sub_two_le N hN (2 - d)
    (by linarith) (by linarith)
  rw [show 2 - d - 2 = -d by ring, show 2 - d - 1 = 1 - d by ring] at hsum
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, C * (n : ℝ) ^ (-d) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have h := mollifierCoefficient_corrected_error hσ hd hy hw (Finset.mem_Icc.mp hn).1
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hNy)
      apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn0.le _)).trans_eq
      change 4 * d * ((n : ℝ) / y) * (n : ℝ) ^ (-(1 + d)) = _
      rw [show - (1 + d) = -d - 1 by ring, Real.rpow_sub_one hn0.ne']
      dsimp only [C]
      field_simp
    _ = C * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-d) := (Finset.mul_sum ..).symm
    _ ≤ C * (y ^ (1 - d) / (1 - d)) := mul_le_mul_of_nonneg_left
      (hsum.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
        hNy hd1.le) hd1.le)) hC
    _ = (4 * d * y ^ (-d)) / (1 - d) := by
      dsimp only [C]
      rw [show 1 - d = -d + 1 by ring, Real.rpow_add_one hy0.ne']
      field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ hd1).mpr
      have hdp := mul_nonneg hd0.le (Real.rpow_nonneg hy0.le (-d))
      have he : d ≤ 1 / 2 := hd
      change 4 * d * y ^ (-d) ≤ 8 * d * y ^ (-d) * (1 - d)
      nlinarith only [mul_nonneg hdp (sub_nonneg.mpr he)]


/-- One-sided cost of replacing the complete finite physical diagonal,
including every retained coefficient beyond the real mollifier length. -/
theorem mollifierCoefficient_corrected_diagonal_cost {σ y : ℝ}
    (hσ : 1 / 2 < σ) (hd : 2 * σ - 1 ≤ 1 / 2) (hy : 6 ≤ y)
    (hw : 1 / 3 ≤ (weight σ y).re) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N,
      (‖mollifierCoefficient σ y n‖ ^ 2 -
        ‖correctedCompactMollifierCoefficient (lambertCorrectionAmplitude σ)
          (2 * σ - 1) y n‖ ^ 2) * (n : ℝ) ^ (-2 * σ)) ≤
      144 * (2 * σ - 1) * y ^ (-(2 * σ - 1)) := by
  classical
  let d := 2 * σ - 1
  let a := mollifierCoefficient σ y
  let b := correctedCompactMollifierCoefficient (lambertCorrectionAmplitude σ) d y
  let F := Finset.Icc 1 N
  let e := fun n : ℕ => ‖a n - b n‖ * (n : ℝ) ^ (-(1 + d))
  let D := fun n : ℕ => (‖a n‖ ^ 2 - ‖b n‖ ^ 2) * (n : ℝ) ^ (-(1 + d))
  let P := fun n : ℕ => (n : ℝ) ≤ y
  have hy0 : 0 < y := by linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hf : 0 < ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hmass := mollifierCoefficient_corrected_head_mass hσ hd hy hw hf (Nat.floor_le hy0.le)
  change ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, e n ≤ 8 * d * y ^ (-d) at hmass
  have hh : ∑ n ∈ F.filter P, D n ≤ 16 * d * y ^ (-d) := calc
    _ ≤ ∑ n ∈ F.filter P, 2 * e n := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have ha : ‖a n‖ ≤ 1 := norm_mollifierCoefficient_le_one_of_pos hσ hy0 hn0
      have hdiff := norm_sub_norm_le (a n) (b n)
      have hsq : ‖a n‖ ^ 2 - ‖b n‖ ^ 2 ≤ 2 * ‖a n - b n‖ := by
        nlinarith only [sq_nonneg (‖a n‖ - ‖b n‖),
          mul_le_mul_of_nonneg_left hdiff (norm_nonneg (a n)),
          mul_le_mul_of_nonneg_right ha (norm_nonneg (a n - b n))]
      exact (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
        (by dsimp only [e]; ring)
    _ = 2 * ∑ n ∈ F.filter P, e n := (Finset.mul_sum ..).symm
    _ ≤ 2 * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, e n := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hnF, hnY⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnF).1, Nat.le_floor hnY⟩
      · intro n _ _
        exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 2)]
  let T := F.filter (fun n => ¬ P n)
  have hT (n : ℕ) (hn : n ∈ T) : y < (n : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hn).2
  have htail := mollifierCoefficient_transition_tail_energy hσ hy0
    (show 1 / 4 ≤ (weight σ y).re by linarith only [hw]) T (fun n hn => (hT n hn).le)
  have hTsum : ∑ n ∈ T, D n ≤ 256 * d ^ 2 * y ^ (-d) := by
    convert htail using 1
    apply Finset.sum_congr rfl
    intro n hn
    simp [D, b, a, correctedCompactMollifierCoefficient, not_le.mpr (hT n hn), d]
  have he : -2 * σ = -(1 + d) := by dsimp [d]; ring
  rw [he]
  change ∑ n ∈ F, D n ≤ 144 * d * y ^ (-d)
  rw [← Finset.sum_filter_add_sum_filter_not F P D]
  have hdhalf : d ≤ 1 / 2 := hd
  have hprod := mul_nonneg (mul_nonneg hd0.le (Real.rpow_nonneg hy0.le (-d)))
    (sub_nonneg.mpr hdhalf)
  change (∑ n ∈ F.filter P, D n) + ∑ n ∈ T, D n ≤ _
  nlinarith only [hh, hTsum, hprod]


#print axioms weight_re_corrected_profile
#print axioms weight_re_transition_approx_two
#print axioms mollifierCoefficient_corrected_diagonal_cost

end RiemannResearch.Analysis.ConreyBaluyot
