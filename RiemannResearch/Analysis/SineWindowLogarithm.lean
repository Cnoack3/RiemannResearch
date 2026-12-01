import RiemannResearch.Analysis.SineGapTail
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation

/-! # Logarithmic variance of the sine window

Integrating the reciprocal-width term of the squared-sinc tail gives a bounded
remainder for the sine window variance. This is the model term needed when
subtracting the GLSS triangle (Goldston–Lee–Schettler–Suriajaya, §3).
-/
noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.MontgomeryPositiveGap

theorem sineWindowEnergy_log_bounded :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℝ, 1 ≤ v →
      |sineWindowEnergy v - v ^ 2 - Real.log (2 + v) / Real.pi ^ 2| ≤ B := by
  let a : ℝ := 1 / (2 * Real.pi ^ 2)
  let b : ℝ := 1 / (2 * Real.pi ^ 3)
  let D := fun x : ℝ => sineGapMass x - (x - 1 / 2)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hi (v w : ℝ) : IntervalIntegrable D volume v w :=
    sineGapMass_mono.intervalIntegrable.sub ((continuous_id.sub continuous_const).intervalIntegrable ..)
  have hfull : IntegrableOn (fun x : ℝ => Real.sinc (Real.pi * x) ^ 2) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [integral_sinc_sq_pi_Ioi] at h
    norm_num at h
  have htail (x : ℝ) (hx : 0 < x) : |D x - a * (1 / x)| ≤ b * (1 / x ^ 2) := by
    have h := intervalIntegral.integral_Ioi_sub_Ioi hfull hx.le
    rw [integral_sinc_sq_pi_Ioi, MontgomeryPrimeTrace.primeSineHoleMass_eq] at h
    have hd : D x = ∫ t in Ioi x, Real.sinc (Real.pi * t) ^ 2 := by dsimp [D]; linarith
    rw [hd]
    convert SineGapTail.sinc_sq_tail_error_le hx using 1 <;> dsimp [a, b] <;> ring
  let I := ∫ x in (0 : ℝ)..1, D x
  refine ⟨2 * |I| + 2 * b + 2 * a * Real.log 3, by positivity, ?_⟩
  intro v hv
  have vp := zero_lt_one.trans_le hv
  have pos (x : ℝ) (hx : x ∈ uIcc 1 v) : 0 < x := by
    rw [uIcc_of_le hv] at hx
    exact zero_lt_one.trans_le hx.1
  have hk : IntervalIntegrable (fun x : ℝ => 1 / x ^ 2) volume 1 v :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun x hx => pow_ne_zero 2 (pos x hx).ne')).intervalIntegrable
  have hk1 : IntervalIntegrable (fun x : ℝ => 1 / x) volume 1 v :=
    (continuousOn_const.div continuousOn_id (fun x hx => (pos x hx).ne')).intervalIntegrable
  have hkval : (∫ x in (1 : ℝ)..v, 1 / x ^ 2) ≤ 1 := by
    have hd (x : ℝ) (hx : x ∈ uIcc 1 v) : HasDerivAt (fun y : ℝ => -y⁻¹) (1 / x ^ 2) x := by
      have h : HasDerivAt (fun y : ℝ => (-1) / y) ((0 * x - (-1) * 1) / x ^ 2) x :=
        (hasDerivAt_const x (-1 : ℝ)).div (hasDerivAt_id x) (pos x hx).ne'
      simpa [neg_div, one_div] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hk]
    simp
    positivity
  have herr := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun x : ℝ => D x - a * (1 / x)) (g := fun x : ℝ => b * (1 / x ^ 2)) hv
    (Filter.Eventually.of_forall (fun x hx => by
      simpa only [Real.norm_eq_abs] using htail x (zero_lt_one.trans hx.1))) (hk.const_mul b)
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (hi _ _) (hk1.const_mul a),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos zero_lt_one vp, div_one] at herr
  have hrest := abs_le.mp (herr.trans ((mul_le_mul_of_nonneg_left hkval hb).trans_eq (mul_one b)))
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 v)
  have hed : sineWindowEnergy v - v ^ 2 = 2 * (∫ x in (0 : ℝ)..v, D x) := by
    unfold sineWindowEnergy D
    have hj : Continuous (fun x : ℝ => x - 1 / 2) := by fun_prop
    rw [intervalIntegral.integral_sub (f := sineGapMass) (g := fun x : ℝ => x - 1 / 2)
      sineGapMass_mono.intervalIntegrable (hj.intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => 1 / 2)
        (continuous_id.intervalIntegrable _ _) intervalIntegrable_const]
    simp [integral_id, smul_eq_mul]
    <;> ring
  rw [hed, ← hsum]
  have hlo := Real.log_le_log vp (show v ≤ 2 + v by linarith)
  have hup := Real.log_le_log (by linarith : 0 < 2 + v) (show 2 + v ≤ 3 * v by linarith)
  rw [Real.log_mul (by norm_num) vp.ne'] at hup
  have hcoef (x : ℝ) : x / Real.pi ^ 2 = 2 * a * x := by dsimp [a]; ring
  rw [hcoef]
  change |2 * (I + _) - _| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith only [hrest.1, hrest.2, neg_abs_le I, le_abs_self I,
    mul_le_mul_of_nonneg_left hlo ha, mul_le_mul_of_nonneg_left hup ha,
    mul_nonneg ha (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]

end RiemannResearch.Analysis.MontgomeryPositiveGap
