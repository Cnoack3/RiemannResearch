import RiemannResearch.Analysis.LogarithmicFejerKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First chord moment of the ordinary Fejér packet

The degree-`H-1` packet is the squared modulus of the first `H` circle
characters, divided by `H`. Haar measure has mass one. The geometric sum
and the chord lower bound give an integrable majorant on a centered period.
This supplies the one-coordinate smoothing estimate in the prime-passage
comparison. See also Ford and Zaharescu, §3, https://arxiv.org/abs/math/0405459,
for the use of positive circle kernels on empirical ordinate phases.
-/

noncomputable section
open Finset MeasureTheory AddCircle
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.FractionalFejer

private theorem dirichlet_continuous (H : ℕ) : Continuous (dirichlet H) := by
  unfold dirichlet
  exact continuous_finsetSum _ fun j _ => (fourier (T := (1 : ℝ)) (j : ℤ)).continuous

theorem dirichlet_mul_first_sub_one (H : ℕ) (t : Circle₁) :
    dirichlet H t * (fourier 1 t - 1) = fourier (H : ℤ) t - 1 := by
  induction H with
  | zero => simp [dirichlet]
  | succ H ih =>
    have h : dirichlet (H+1) t = dirichlet H t + fourier (H : ℤ) t := by
      simp [dirichlet, sum_range_succ]
    rw [h, add_mul, ih, Nat.cast_succ, fourier_add]
    ring

/-- The normalized squared packet has exactly unit mass for every positive width. -/
theorem normalized_dirichlet_mass {H : ℕ} (hH : 0 < H) :
    (∫ t : Circle₁, ‖dirichlet H t‖ ^ 2 / (H : ℝ) ∂haarAddCircle) = 1 := by
  have h := integral_kernel_mode H 0 0
  have hraw : (∫ t : Circle₁, ‖dirichlet H t‖ ^ 2 ∂haarAddCircle) = H := by
    have hk : (∫ t : Circle₁, kernel H 0 t ∂haarAddCircle) = (H : ℝ) := by
      simpa [integral_complex_ofReal] using congrArg Complex.re h
    simpa only [kernel, sub_zero, one_mul, zero_mul, add_zero] using hk
  rw [integral_div, hraw, div_self (by exact_mod_cast hH.ne')]

private theorem dirichlet_norm_le_width (H : ℕ) (t : Circle₁) :
    ‖dirichlet H t‖ ≤ H := by
  calc
    ‖dirichlet H t‖ ≤ ∑ j ∈ range H, ‖fourier (j : ℤ) t‖ := norm_sum_le _ _
    _ = H := by simp [fourier_apply, Circle.norm_coe]

private theorem dirichlet_mul_chord_le (H : ℕ) (t : Circle₁) :
    ‖dirichlet H t‖ * ‖fourier 1 t - 1‖ ≤ 2 := by
  rw [← norm_mul, dirichlet_mul_first_sub_one]
  calc
    ‖fourier (H : ℤ) t - 1‖ ≤ ‖fourier (H : ℤ) t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [fourier_apply, Circle.norm_coe]

private theorem chord_lower_centered {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖fourier 1 (x : Circle₁) - 1‖ := by
  have he : fourier (1 : ℤ) (x : Circle₁) =
      Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    rw [fourier_coe_apply]
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * x / 2 = Real.pi * x by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hπ : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hπ
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show (2 / Real.pi) * (Real.pi * |x|) = 2 * |x| by field_simp] at hs
  linarith

private theorem mass_times_chord_bound {H : ℕ} (hH : 0 < H) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ‖dirichlet H (x : Circle₁)‖ ^ 2 * ‖fourier 1 (x : Circle₁) - 1‖ ≤
      3 / (|x| + 1 / (H : ℝ)) := by
  let d := ‖dirichlet H (x : Circle₁)‖
  let c := ‖fourier 1 (x : Circle₁) - 1‖
  have hd : 0 ≤ d := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hwidth : d ≤ (H : ℝ) := dirichlet_norm_le_width H _
  have hdc : d * c ≤ 2 := dirichlet_mul_chord_le H _
  have hdc0 : 0 ≤ d * c := mul_nonneg hd hc
  have hx' : 4 * |x| ≤ c := chord_lower_centered hx
  have hraw : d ^ 2 * c * |x| ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx' (mul_nonneg (sq_nonneg d) hc),
      pow_le_pow_left₀ hdc0 hdc 2]
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hinv : d ^ 2 * c * (1 / (H : ℝ)) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ hH']
    nlinarith only [mul_le_mul_of_nonneg_left hdc hd, hwidth]
  change d ^ 2 * c ≤ 3 / (|x| + 1 / (H : ℝ))
  apply (le_div_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg _) (one_div_pos.mpr hH'))).2
  rw [mul_add]
  linarith

private theorem integral_abs_shift_inv {q : ℝ} (hq : 0 < q) :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), 1 / (|x| + q)) =
      2 * (Real.log (1 / 2 + q) - Real.log q) := by
  let g := fun x : ℝ => 1 / (|x| + q)
  have cg : Continuous g := continuous_const.div (continuous_abs.add continuous_const)
    (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg x) hq))
  have hh : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt
      (fun t : ℝ => Real.log (t + q)) (g x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    have hn : x + q ≠ 0 := by linarith [hx.1]
    have hd := (Real.hasDerivAt_log hn).comp x ((hasDerivAt_id x).add_const q)
    simpa [g, abs_of_nonneg hx.1, one_div, Function.comp_def] using hd
  have half : (∫ x in (0 : ℝ)..(1 / 2), g x) = Real.log (1 / 2 + q) - Real.log q := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hh (cg.intervalIntegrable _ _)
  have eqhalf : (∫ x in (-(1 / 2) : ℝ)..0, g x) = ∫ x in (0 : ℝ)..(1 / 2), g x := by
    simpa [g] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) g).symm
  change (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable (-(1 / 2)) 0)
    (cg.intervalIntegrable 0 (1 / 2)), eqhalf, half]
  ring

/-- A unit-mass ordinary Fejér packet has logarithmic first chord moment. -/
theorem normalized_dirichlet_chordMoment_le {H : ℕ} (hH : 0 < H) :
    (∫ t : Circle₁, (‖dirichlet H t‖ ^ 2 / (H : ℝ)) * ‖fourier 1 t - 1‖ ∂haarAddCircle)
      ≤ 6 * Real.log (1 + (H : ℝ) / 2) / (H : ℝ) := by
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  let f := fun t : Circle₁ => ‖dirichlet H t‖ ^ 2 * ‖fourier 1 t - 1‖
  have hf : Continuous f :=
    ((dirichlet_continuous H).norm.pow 2).mul (((fourier 1).continuous.sub continuous_const).norm)
  let q : ℝ := 1 / (H : ℝ)
  have hq : 0 < q := one_div_pos.mpr hH'
  have hg : Continuous (fun x : ℝ => 3 / (|x| + q)) :=
    continuous_const.div (continuous_abs.add continuous_const)
      (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg x) hq))
  have hm : (∫ t : Circle₁, f t ∂haarAddCircle) =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), f (x : Circle₁) := by
    rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage 1 (-(1 / 2) : ℝ) f]
    norm_num
  have hdom : (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), f (x : Circle₁)) ≤
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), 3 / (|x| + q) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hf.comp (by fun_prop : Continuous (fun x : ℝ => (x : Circle₁)))).intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
    intro x hx
    exact mass_times_chord_bound hH (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  have hgint : (∫ x in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), 3 / (|x| + q)) =
      6 * Real.log (1 + (H : ℝ) / 2) := by
    simp_rw [show ∀ x : ℝ, 3 / (|x| + q) = 3 * (1 / (|x| + q)) from fun x => by ring]
    rw [intervalIntegral.integral_const_mul, integral_abs_shift_inv hq,
      ← Real.log_div (by positivity : 1 / 2 + q ≠ 0) hq.ne']
    have hrat : (1 / 2 + q) / q = 1 + (H : ℝ) / 2 := by
      dsimp [q]
      field_simp
      ring
    rw [hrat]
    ring
  simp_rw [show ∀ t : Circle₁, (‖dirichlet H t‖ ^ 2 / (H : ℝ)) * ‖fourier 1 t - 1‖ =
    f t / H from fun t => by dsimp [f]; ring]
  rw [integral_div, hm]
  exact div_le_div_of_nonneg_right (hdom.trans_eq hgint) hH'.le


/-- Geodesic distance on the period-one additive circle is bounded by a quarter
of the Euclidean chord length of the first character. -/
theorem four_mul_norm_le_chord (t : Circle₁) :
    4 * ‖t‖ ≤ ‖fourier 1 t - 1‖ := by
  let u := equivIco (1 : ℝ) (-(1 / 2) : ℝ) t
  have hu : |(u : ℝ)| ≤ 1 / 2 := by
    apply abs_le.mpr
    exact ⟨u.property.1, by linarith [u.property.2]⟩
  have ht : ((u : ℝ) : Circle₁) = t := AddCircle.coe_equivIco
  rw [← ht, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := (u : ℝ)) one_ne_zero).2
    (by simpa using hu)]
  exact chord_lower_centered hu

/-- First moment for the period-one geodesic metric and the same packet. -/
theorem normalized_dirichlet_normMoment_le {H : ℕ} (hH : 0 < H) :
    (∫ t : Circle₁, (‖dirichlet H t‖ ^ 2 / (H : ℝ)) * ‖t‖ ∂haarAddCircle)
      ≤ (6 * Real.log (1 + (H : ℝ) / 2) / (H : ℝ)) / 4 := by
  let k := fun t : Circle₁ => ‖dirichlet H t‖ ^ 2 / (H : ℝ)
  let c := fun t : Circle₁ => ‖fourier 1 t - 1‖
  have hk : Continuous k := ((dirichlet_continuous H).norm.pow 2).div_const _
  have hc : Continuous c := ((fourier 1).continuous.sub continuous_const).norm
  have hn : ∀ t, 0 ≤ k t := fun t => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  calc
    (∫ t : Circle₁, k t * ‖t‖ ∂haarAddCircle) ≤ ∫ t, k t * c t / 4 ∂haarAddCircle := by
      apply integral_mono
        ((hk.mul continuous_norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((hk.mul hc).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro t
      have h := mul_le_mul_of_nonneg_left (four_mul_norm_le_chord t) (hn t)
      change k t * ‖t‖ ≤ k t * ‖fourier 1 t - 1‖ / 4
      nlinarith only [h]
    _ = (∫ t, k t * c t ∂haarAddCircle) / 4 := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right (normalized_dirichlet_chordMoment_le hH) (by norm_num)

end RiemannResearch.Analysis.FractionalFejer
