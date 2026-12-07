import RiemannResearch.Analysis.ModFourCenteredTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The phase of the centered conductor-four Mellin tail

Retaining the argument of the cutoff term certifies the whole open critical
strip through height two. The estimate uses the actual summatory character.
-/

noncomputable section
open RiemannResearch.RH.Burnol
namespace RiemannResearch.ImprimitiveEuler.ModFourTrial

theorem zero_phase_floor {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1)
    (hz : chiFour.LFunction s = 0) :
    4 * s.re ^ 2 * (1 - (1 / 3 : ℝ) ^ s.re * Real.cos (s.im * Real.log 3)) ≤
      ((1 / 3 : ℝ) ^ s.re) ^ 2 * s.im ^ 2 := by
  let w : ℂ := ((1 / 3 : ℝ) : ℂ) ^ s
  let q : ℝ := (1 / 3 : ℝ) ^ s.re
  have hw : ‖w‖ = q := by
    dsimp only [w, q]
    exact Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 1 / 3) s
  have hw2 : w.re * w.re + w.im * w.im = q ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]
  have hc : w.re = q * Real.cos (s.im * Real.log 3) := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.ofReal_log (by norm_num), Complex.exp_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    simp only [q, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      show Real.log (1 / 3 : ℝ) = -Real.log 3 by rw [one_div, Real.log_inv],
      neg_mul, Real.cos_neg]
    rw [mul_comm (Real.log 3) s.im]
  have he : ‖1 - w / 2‖ ^ 2 = 1 + q ^ 2 / 4 - w.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    nlinarith only [hw2]
  have hh := centered_tail_bound hs hs'
  change ‖chiFour.LFunction s - (1 - w / 2)‖ ≤ ‖s‖ * (q / (2 * s.re)) at hh
  rw [hz, zero_sub, norm_neg] at hh
  have hsq := pow_le_pow_left₀ (norm_nonneg (1 - w / 2)) hh 2
  rw [he, hc, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  change 4 * s.re ^ 2 * (1 - q * Real.cos (s.im * Real.log 3)) ≤ q ^ 2 * s.im ^ 2
  field_simp [hs.ne'] at hsq
  nlinarith only [hsq]

/-- The critical real part is the weakest value of this zero constraint
throughout the right half of the strip. -/
theorem right_zero_phase_floor {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs' : s.re < 1)
    (hz : chiFour.LFunction s = 0) :
    3 - Real.sqrt 3 * Real.cos (|s.im| * Real.log 3) ≤ s.im ^ 2 := by
  let q : ℝ := (1 / 3 : ℝ) ^ s.re
  let y : ℝ := 1 / q
  let c := Real.cos (s.im * Real.log 3)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  have hc : c ≤ 1 := Real.cos_le_one _
  have hσ : 1 ≤ 4 * s.re ^ 2 := by nlinarith only [hs, sq_nonneg (s.re - 1 / 2)]
  have hb : 1 - q * c ≤ q ^ 2 * s.im ^ 2 := by
    have hqc : q * c ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hc hq.le) (by simpa using hq1)
    calc
      _ ≤ 4 * s.re ^ 2 * (1 - q * c) := le_mul_of_one_le_left (sub_nonneg.mpr hqc) hσ
      _ ≤ _ := zero_phase_floor (by linarith) hs' hz
  have hxb : y ^ 2 - y * c ≤ s.im ^ 2 := by
    dsimp only [y]
    rw [div_pow, one_pow, div_mul_eq_mul_div]
    field_simp [hq.ne']
    nlinarith only [hb]
  have hxy : Real.sqrt 3 ≤ y := by
    have hy : y = (3 : ℝ) ^ s.re := by
      dsimp only [y, q]
      rw [one_div, one_div, Real.inv_rpow (by norm_num : 0 ≤ (3 : ℝ)), inv_inv]
    rw [hy, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  have hr : 1 ≤ Real.sqrt 3 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  have hprod := mul_nonneg (sub_nonneg.mpr hxy) (by linarith only [hr, hxy, hc] :
    0 ≤ y + Real.sqrt 3 - c)
  have hcos : Real.cos (|s.im| * Real.log 3) = c := by
    rcases le_total 0 s.im with h | h
    · simp [c, abs_of_nonneg h]
    · simp [c, abs_of_nonpos h, neg_mul, Real.cos_neg]
  rw [hcos]
  nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), hprod, hxb]

private theorem phase_height_two {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hlow : 5 / 4 < t ^ 2) : t ^ 2 < 3 - Real.sqrt 3 * Real.cos (t * Real.log 3) := by
  have hlo : (549 / 500 : ℝ) ≤ Real.log 3 := by linarith only [Real.log_three_gt_d9]
  have hhi : Real.log 3 ≤ 11 / 10 := by linarith only [Real.log_three_lt_d9]
  have hpiL : (157 / 50 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d4]
  have hpiU : Real.pi ≤ 1571 / 500 := by linarith only [Real.pi_lt_d4]
  have hroot : 173 / 100 ≤ Real.sqrt 3 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  have hrootU : Real.sqrt 3 ≤ 7 / 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  have hthetaL := mul_le_mul_of_nonneg_left hlo ht
  have hthetaU := mul_le_mul_of_nonneg_left hhi ht
  by_cases hm : t ≤ 29 / 20
  · have ht1 : 1 ≤ t := by
      by_contra! h
      nlinarith only [hlow, mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ (1 : ℝ) + t by linarith)]
    have hc : Real.cos (t * Real.log 3) ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.antitoneOn_cos ⟨by linarith only [hpiL], by linarith only [hpiL]⟩
        ⟨by nlinarith only [ht1, hthetaL], by linarith only [hthetaU, ht', hpiL]⟩
        (by linarith only [ht1, hthetaL, hpiU])
    have hsc := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg 3)
    have hsq := pow_le_pow_left₀ ht hm 2
    nlinarith only [hsc, hsq, hrootU]
  · let u := t * Real.log 3 - Real.pi / 2
    have hu : 0 < u := by dsimp only [u]; linarith only [hm, hthetaL, hpiU]
    have hu' : u ≤ 63 / 100 := by dsimp only [u]; linarith only [hthetaU, ht', hpiL]
    have hu2 : u ^ 2 ≤ 2 / 5 := (pow_le_pow_left₀ hu.le hu' 2).trans (by norm_num)
    have hu3 := mul_le_mul_of_nonneg_right hu2 hu.le
    have hsine : 14 / 15 * u ≤ Real.sin u := by
      nlinarith only [Real.sin_gt_sub_cube hu, hu3]
    have hcos : Real.cos (t * Real.log 3) = -Real.sin u := by
      rw [show t * Real.log 3 = Real.pi / 2 + u by dsimp only [u]; ring, Real.cos_add]
      simp
    have hmult := mul_le_mul hroot hsine (by positivity : 0 ≤ 14 / 15 * u) (Real.sqrt_nonneg 3)
    have hquad := mul_nonneg (show 0 ≤ 2 - t by linarith) (show 0 ≤ t - 29 / 20 by linarith)
    rw [hcos]
    dsimp only [u] at hmult ⊢
    nlinarith only [hmult, hquad, hthetaL, hpiU, ht']

/-- Every nontrivial zero of the primitive Dirichlet beta function has
absolute imaginary part strictly greater than two. -/
theorem nonzero_strip_height_two {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1)
    (ht : |s.im| ≤ 2) : chiFour.LFunction s ≠ 0 := by
  have right {z : ℂ} (hr : 1 / 2 ≤ z.re) (hr' : z.re < 1) (hi : |z.im| ≤ 2) :
      chiFour.LFunction z ≠ 0 := by
    by_cases hlow : z.im ^ 2 ≤ 5 / 4
    · exact nonzero_low_strip (by linarith) hr' hlow
    intro hz
    have h := phase_height_two (abs_nonneg z.im) hi (by simpa only [sq_abs] using lt_of_not_ge hlow)
    rw [sq_abs] at h
    exact h.not_ge (right_zero_phase_floor hr hr' hz)
  by_cases hr : 1 / 2 ≤ s.re
  · exact right hr hs' ht
  intro hz
  have hf := Zeta23.ThmE.L_reflect_zero (by decide : 1 < 4) chiFour_isPrimitive s ⟨hz, hs, hs'⟩
  exact right (z := 1 - star s)
    (by simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]; linarith)
    (by simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]; linarith)
    (by simpa [Complex.star_def] using ht) hf.1

#print axioms right_zero_phase_floor
#print axioms nonzero_strip_height_two
end RiemannResearch.ImprimitiveEuler.ModFourTrial
