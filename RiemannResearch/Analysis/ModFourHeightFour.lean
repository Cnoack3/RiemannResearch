import RiemannResearch.Analysis.ModFourMellinPhase
import RiemannResearch.Analysis.ModFourFiniteMellin
import RiemannResearch.RH.AnnularModelCoefficientBounds

/-!
# The primitive beta strip through height four

Use the centered finite heads with odd physical cutoffs five and seven.
The real parts are bounded on cells of width one eighth. Trigonometric
enclosures use the double-angle identity and the quadratic cosine bound.
-/

noncomputable section
namespace RiemannResearch.ImprimitiveEuler.ModFourTrial

private def weight (d : ℝ) (s : ℂ) := (1 / d) ^ s.re
private def wave (d : ℝ) (s : ℂ) : ℂ := ((1 / d : ℝ) : ℂ) ^ s
private def angleCos (d t : ℝ) := Real.cos (t * Real.log d)

private theorem wave_re {d : ℝ} (hd : 0 < d) (s : ℂ) :
    (wave d s).re = weight d s * angleCos d |s.im| := by
  unfold wave weight angleCos
  have hp : 0 < 1 / d := by positivity
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le,
    Complex.exp_re, Real.rpow_def_of_pos hp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have hl : Real.log (1 / d) = -Real.log d := by rw [one_div, Real.log_inv]
  simp only [hl, neg_mul, Real.cos_neg]
  rcases le_total 0 s.im with h | h
  · simp only [abs_of_nonneg h, mul_comm (Real.log d) s.im]
  · simp only [abs_of_nonpos h, neg_mul, Real.cos_neg, mul_comm (Real.log d) s.im]

private theorem weight_pos {d : ℝ} (hd : 0 < d) (s : ℂ) : 0 < weight d s :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem ratio_lower {d m L : ℝ} (hm : 0 < m) (hmd : m ≤ d) (hL : L ^ 2 ≤ d / m)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) : L ≤ weight m s / weight d s := by
  have hd := hm.trans_le hmd
  have hr : 1 ≤ d / m := (le_div_iff₀ hm).mpr (by simpa using hmd)
  calc
    L ≤ Real.sqrt (d / m) := le_of_sq_le_sq (by simpa [Real.sq_sqrt (div_nonneg hd.le hm.le)] using hL) (Real.sqrt_nonneg _)
    _ ≤ (d / m) ^ s.re := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hr hs
    _ = weight m s / weight d s := by
      unfold weight
      rw [← Real.div_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [hm.ne', hd.ne']

private theorem head_five (s : ℂ) :
    centeredHead s 2 = 1 - wave 3 s + wave 5 s / 2 := by
  norm_num [centeredHead, cellBit, oddEdge, wave] <;> ring

private theorem head_seven (s : ℂ) :
    centeredHead s 3 = 1 - wave 3 s + wave 5 s - wave 7 s / 2 := by
  norm_num [centeredHead, cellBit, oddEdge, wave] <;> ring

private theorem zero_head_re {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1)
    (hz : chiFour.LFunction s = 0) (n : ℕ) :
    (centeredHead s n).re / ((oddEdge n) ^ s.re) ≤ ‖s‖ / (2 * s.re) := by
  have h := centeredHead_error hs hs' n
  rw [hz, zero_sub, norm_neg] at h
  have hp : 0 < oddEdge n := by unfold oddEdge; positivity
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
  exact ((Complex.re_le_norm _).trans h).trans_eq (by ring)

private theorem zero_cut_five {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs' : s.re < 1)
    (hz : chiFour.LFunction s = 0) (hc3 : 0 ≤ -angleCos 3 |s.im|) :
    223 / 100 + (129 / 100) * (-angleCos 3 |s.im|) + angleCos 5 |s.im| / 2 ≤
      ‖s‖ / (2 * s.re) := by
  have h := zero_head_re (by linarith) hs' hz 2
  rw [head_five, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
    wave_re (by norm_num), wave_re (by norm_num), show oddEdge 2 = 1 / 5 by norm_num [oddEdge]] at h
  have h5 := ratio_lower (d := 5) (m := 1) (L := 223 / 100) (by norm_num) (by norm_num) (by norm_num) hs
  have h3 := ratio_lower (d := 5) (m := 3) (L := 129 / 100) (by norm_num) (by norm_num) (by norm_num) hs
  have h1 : weight 1 s = 1 := by simp [weight]
  rw [h1] at h5
  have h3' := mul_le_mul_of_nonneg_right h3 hc3
  calc
    _ ≤ 1 / weight 5 s + (weight 3 s / weight 5 s) * (-angleCos 3 |s.im|) + angleCos 5 |s.im| / 2 := by linarith only [h5, h3']
    _ = (1 - weight 3 s * angleCos 3 |s.im| + weight 5 s * angleCos 5 |s.im| / 2) / weight 5 s := by
      field_simp [(weight_pos (by norm_num : (0 : ℝ) < 5) s).ne'] <;> ring
    _ ≤ _ := h

private theorem zero_cut_seven {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs' : s.re < 1)
    (hz : chiFour.LFunction s = 0) (hc3 : 0 ≤ -angleCos 3 |s.im|) (hc5 : 0 ≤ angleCos 5 |s.im|) :
    264 / 100 + (152 / 100) * (-angleCos 3 |s.im|) + (118 / 100) * angleCos 5 |s.im| - angleCos 7 |s.im| / 2 ≤
      ‖s‖ / (2 * s.re) := by
  have h := zero_head_re (by linarith) hs' hz 3
  rw [head_seven, Complex.sub_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
    wave_re (by norm_num), wave_re (by norm_num), wave_re (by norm_num),
    show oddEdge 3 = 1 / 7 by norm_num [oddEdge]] at h
  have h7 := ratio_lower (d := 7) (m := 1) (L := 264 / 100) (by norm_num) (by norm_num) (by norm_num) hs
  have h3 := ratio_lower (d := 7) (m := 3) (L := 152 / 100) (by norm_num) (by norm_num) (by norm_num) hs
  have h5 := ratio_lower (d := 7) (m := 5) (L := 118 / 100) (by norm_num) (by norm_num) (by norm_num) hs
  have h1 : weight 1 s = 1 := by simp [weight]
  rw [h1] at h7
  have h3' := mul_le_mul_of_nonneg_right h3 hc3
  have h5' := mul_le_mul_of_nonneg_right h5 hc5
  calc
    _ ≤ 1 / weight 7 s + (weight 3 s / weight 7 s) * (-angleCos 3 |s.im|) +
        (weight 5 s / weight 7 s) * angleCos 5 |s.im| - angleCos 7 |s.im| / 2 := by linarith only [h7,h3',h5']
    _ = (1 - weight 3 s * angleCos 3 |s.im| + weight 5 s * angleCos 5 |s.im| -
          weight 7 s * angleCos 7 |s.im| / 2) / weight 7 s := by
      field_simp [(weight_pos (by norm_num : (0 : ℝ) < 7) s).ne'] <;> ring
    _ ≤ _ := h

private def lowerEdge (k : ℕ) : ℝ := k / 8
private def upperEdge (k : ℕ) : ℝ := min 4 ((k + 1 : ℝ) / 8)
private def radius (k : ℕ) (al au ll lu : ℝ) : ℝ :=
  max (au - lowerEdge k * ll) (upperEdge k * lu - al)
private def rad3 (k : ℕ) := radius k (3141/1000) (3142/1000) (1098/1000) (1099/1000)
private def rad5 (k : ℕ) := radius k (2*3141/1000) (2*3142/1000) (1609/1000) (1610/1000)
private def rad7 (k : ℕ) := radius k (5*3141/2000) (5*3142/2000) (194/100) 2
private def cosLower (r : ℝ) := if r^2 ≤ 8 then 2*(1-r^2/8)^2-1 else -1

private theorem cos_lower {x r : ℝ} (hr : |x| ≤ r) : cosLower r ≤ Real.cos x := by
  unfold cosLower
  split_ifs with h
  · have hs : x ^ 2 ≤ r ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hr 2
    have hcos := Real.one_sub_sq_div_two_le_cos (x := x/2)
    have hp : 0 ≤ 1 - r ^ 2 / 8 := by linarith only [h]
    have hh : 1 - r ^ 2 / 8 ≤ Real.cos (x/2) := by nlinarith only [hs,hcos]
    have hsq := pow_le_pow_left₀ hp hh 2
    rw [show x = 2 * (x/2) by ring, Real.cos_two_mul]
    linarith only [hsq]
  · exact Real.neg_one_le_cos x

private theorem radius_bound {k : ℕ} {t a l al au ll lu : ℝ}
    (ht0 : 0 ≤ t) (hl0 : 0 ≤ ll) (hl : ll ≤ l) (hu : l ≤ lu)
    (ha : al ≤ a) (hb : a ≤ au) (hL : lowerEdge k ≤ t) (hU : t ≤ upperEdge k) :
    |t*l-a| ≤ radius k al au ll lu := by
  have hlow := mul_le_mul hL hl hl0 ht0
  have hhigh := mul_le_mul hU hu (hl0.trans hl) (ht0.trans hU)
  apply abs_le.mpr
  constructor
  · have h := le_max_left (au - lowerEdge k * ll) (upperEdge k * lu - al)
    dsimp only [radius]
    linarith only [h,hb,hlow]
  · have h := le_max_right (au - lowerEdge k * ll) (upperEdge k * lu - al)
    dsimp only [radius]
    linarith only [h,ha,hhigh]

private theorem phase_bounds {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hL : lowerEdge k ≤ t) (hU : t ≤ upperEdge k) :
    cosLower (rad3 k) ≤ -angleCos 3 t ∧ cosLower (rad5 k) ≤ angleCos 5 t ∧
      angleCos 7 t ≤ min 1 (rad7 k) := by
  have pL : 3141 / 1000 ≤ Real.pi := by linarith only [Real.pi_gt_d4]
  have pU : Real.pi ≤ 3142 / 1000 := by linarith only [Real.pi_lt_d4]
  have lL : 194/100 ≤ Real.log 7 := by linarith only [RiemannResearch.RH.AnnularPrimePair.ninety_seven_fiftieths_lt_log_seven]
  have lU : Real.log 7 ≤ 2 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 7)).mpr
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9, sq_nonneg (Real.exp 1 - 2.7182818283)]
  have h3 : |t * Real.log 3 - Real.pi| ≤ rad3 k := radius_bound ht (by norm_num)
    (by linarith only [Real.log_three_gt_d9]) (by linarith only [Real.log_three_lt_d9]) pL pU hL hU
  have h5 : |t * Real.log 5 - 2*Real.pi| ≤ rad5 k := radius_bound ht (by norm_num)
    (by linarith only [Real.log_five_gt_d9]) (by linarith only [Real.log_five_lt_d9])
    (by linarith only [pL]) (by linarith only [pU]) hL hU
  have h7 : |t * Real.log 7 - 5*Real.pi/2| ≤ rad7 k := radius_bound ht (by norm_num)
    lL lU (by linarith only [pL]) (by linarith only [pU]) hL hU
  refine ⟨?_,?_,le_min (Real.cos_le_one _) ?_⟩
  · simpa [angleCos,Real.cos_sub] using cos_lower h3
  · simpa only [angleCos,Real.cos_sub_two_pi] using cos_lower h5
  · have hsin : Real.sin (5 * Real.pi / 2 - t * Real.log 7) = angleCos 7 t := by
      rw [show 5*Real.pi/2 - t*Real.log 7 = (Real.pi/2 - t*Real.log 7) + 2*Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_sub]
      simp [angleCos]
    rw [← hsin]
    exact (le_abs_self _).trans ((Real.abs_sin_le_abs (x := 5 * Real.pi / 2 - t * Real.log 7)).trans (by simpa only [abs_sub_comm] using h7))

private theorem cell_five (k : ℕ) (ha : 16 ≤ k) (hb : k < 24) :
    0 ≤ cosLower (rad3 k) ∧ upperEdge k + 1/16 <
      223/100 + 129/100 * cosLower (rad3 k) + cosLower (rad5 k)/2 := by
  interval_cases k <;> norm_num [cosLower, rad3, rad5, radius, lowerEdge, upperEdge, min_def, max_def]

private theorem cell_seven (k : ℕ) (ha : 24 ≤ k) (hb : k ≤ 32) :
    0 ≤ cosLower (rad3 k) ∧ 0 ≤ cosLower (rad5 k) ∧ upperEdge k + 1/16 <
      264/100 + 152/100 * cosLower (rad3 k) + 118/100 * cosLower (rad5 k) - min 1 (rad7 k)/2 := by
  interval_cases k <;> norm_num [cosLower,rad3,rad5,rad7,radius,lowerEdge,upperEdge,min_def,max_def]

private theorem window_upper {s : ℂ} (hs : 1/2 ≤ s.re) (ht : 2 ≤ |s.im|) :
    ‖s‖ / (2*s.re) ≤ |s.im| + 1/16 := by
  have hp : 0 < 2*s.re := by linarith only [hs]
  apply (div_le_iff₀ hp).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have H : s.im^2 ≤ (|s.im|+1/16)^2 - 1/4 := by
    nlinarith only [sq_abs s.im, ht]
  have hσ : 1 ≤ 4*s.re^2 := by nlinarith only [hs,sq_nonneg (s.re-1/2)]
  have hm := mul_le_mul_of_nonneg_right hσ (show 0 ≤ (|s.im|+1/16)^2 - 1/4 by linarith [sq_nonneg s.im])
  nlinarith only [H,hm]

private theorem nonzero_right_four {s : ℂ} (hs : 1/2 ≤ s.re) (hs' : s.re < 1)
    (ht : |s.im| ≤ 4) : chiFour.LFunction s ≠ 0 := by
  by_cases hsmall : |s.im| ≤ 2
  · exact nonzero_strip_height_two (by linarith) hs' hsmall
  have h2 : 2 ≤ |s.im| := (lt_of_not_ge hsmall).le
  let k := ⌊8 * |s.im|⌋₊
  have hlo : lowerEdge k ≤ |s.im| := by
    have h := Nat.floor_le (by positivity : 0 ≤ 8 * |s.im|)
    dsimp only [lowerEdge,k]
    linarith only [h]
  have hhi : |s.im| ≤ upperEdge k := by
    have h := Nat.lt_floor_add_one (8 * |s.im|)
    apply le_min ht
    dsimp only [k]
    linarith only [h]
  have hkl : 16 ≤ k := Nat.le_floor (by push_cast; linarith only [h2])
  have hku : k ≤ 32 := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    linarith only [ht]
  intro hz
  obtain ⟨c3,c5,c7⟩ := phase_bounds (abs_nonneg s.im) hlo hhi
  have upper := window_upper hs h2
  by_cases hcut : k < 24
  · obtain ⟨b3,b⟩ := cell_five k hkl hcut
    have lower := zero_cut_five hs hs' hz (b3.trans c3)
    linarith only [upper,lower,hhi,b,c3,c5]
  · obtain ⟨b3,b5,b⟩ := cell_seven k (by omega) hku
    have lower := zero_cut_seven hs hs' hz (b3.trans c3) (b5.trans c5)
    linarith only [upper,lower,hhi,b,c3,c5,c7]

/-- Every nontrivial zero of the primitive character modulo four is above
height four in absolute imaginary part. -/
theorem nonzero_strip_height_four {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1)
    (ht : |s.im| ≤ 4) : chiFour.LFunction s ≠ 0 := by
  by_cases hright : 1/2 ≤ s.re
  · exact nonzero_right_four hright hs' ht
  intro hz
  have hf := Zeta23.ThmE.L_reflect_zero (by decide : 1 < 4) chiFour_isPrimitive s ⟨hz,hs,hs'⟩
  exact nonzero_right_four (s := 1 - star s)
    (by simp only [Complex.sub_re,Complex.one_re,Complex.star_def,Complex.conj_re]; linarith)
    (by simp only [Complex.sub_re,Complex.one_re,Complex.star_def,Complex.conj_re]; linarith)
    (by simpa [Complex.star_def] using ht) hf.1

#print axioms nonzero_strip_height_four
end RiemannResearch.ImprimitiveEuler.ModFourTrial
