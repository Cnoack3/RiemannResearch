import RiemannResearch.Analysis.SineFourthCumulative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite interval separating a subunit occupation cap from sine statistics

The reference process has unit intensity relative to Lebesgue measure.
The variance is written as the integral of the triangular window loss for
the sine projection. The explicit upper bound only uses the unit bound on
sinc and the inverse-square bound on its tail. For the classical count law
see Soshnikov, Ann. Probab. 30 (2002), 171–187.
-/

noncomputable section
open MeasureTheory Set Real
open scoped Interval
namespace RiemannResearch.Analysis.SineWindowVariance

def hole (u : ℝ) : ℝ := Real.sinc (Real.pi * u) ^ 2

def countVariance (R : ℝ) : ℝ :=
  2 * (∫ u in 0..R, u * hole u) + 2 * R * ∫ u in Ioi R, hole u

private theorem hole_integrable : Integrable hole := by
  by_contra h
  have hz := integral_undef h
  change (∫ x : ℝ, Real.sinc (Real.pi * x) ^ 2) = 0 at hz
  rw [GaussianGapTests.full_sincSq_pi] at hz
  norm_num at hz

private theorem hole_le_one (x : ℝ) : hole x ≤ 1 := by
  have h := abs_le.mp (Real.abs_sinc_le_one (Real.pi * x))
  unfold hole
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1 + Real.sinc (Real.pi*x) by linarith [h.1])]

private theorem hole_le_inv {x : ℝ} (hx : 0 < x) :
    hole x ≤ (Real.pi ^ 2)⁻¹ * (x ^ 2)⁻¹ := by
  rw [hole, Real.sinc_of_ne_zero (mul_pos Real.pi_pos hx).ne', div_pow, mul_pow]
  have hb := abs_le.mp (Real.abs_sin_le_one (Real.pi * x))
  have hs : Real.sin (Real.pi * x) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2)
      (show 0 ≤ 1 + Real.sin (Real.pi*x) by linarith [hb.1])]
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, one_mul, mul_one] using
    (div_le_div_of_nonneg_right hs (mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hx)).le)

/-- One-sided mass beyond a positive distance. -/
theorem tail_le {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi a, hole u) ≤ (Real.pi ^ 2)⁻¹ / a := by
  have hpow (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    norm_cast
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha
  calc
    _ ≤ ∫ u in Ioi a, (Real.pi ^ 2)⁻¹ * u ^ (-2 : ℝ) := by
      apply setIntegral_mono_on hole_integrable.integrableOn (hi.const_mul _) measurableSet_Ioi
      intro x hx
      rw [hpow]
      exact hole_le_inv (ha.trans hx)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha]
      norm_num [div_eq_mul_inv]
      exact Real.rpow_neg_one a

private theorem weighted_continuous : Continuous (fun u => u * hole u) := by
  unfold hole
  fun_prop

/-- The one-dimensional integral is the variance computed from the actual
interval overlap and the sine second factorial density. -/
theorem countVariance_eq_overlap {R : ℝ} (hR : 0 ≤ R) :
    countVariance R = R - ∫ u : ℝ, max (R - |u|) 0 * hole u := by
  let g (u : ℝ) := min R |u| * hole u
  have hm : Integrable g := by
    apply (hole_integrable.const_mul R).mono'
    · dsimp [g, hole]
      fun_prop
    · apply ae_of_all _
      intro u
      change ‖min R |u| * hole u‖ ≤ R * hole u
      rw [Real.norm_of_nonneg (mul_nonneg (le_min hR (abs_nonneg _))
        (show 0 ≤ hole u from sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)
  have hmass : (∫ t, R * hole t) = R := by
    rw [integral_const_mul, show (∫ t, hole t) = 1 from GaussianGapTests.full_sincSq_pi, mul_one]
  have hov (u : ℝ) : max (R - |u|) 0 * hole u = R * hole u - g u := by
    dsimp [g]
    rcases le_total R |u| with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [hov]
  rw [integral_sub (hole_integrable.const_mul R) hm, hmass, sub_sub_cancel,
    integral_eq_two_smul_Ioi_of_even g hm (by intro t; simp [g, hole]), smul_eq_mul]
  have hsets : Ioc 0 R ∪ Ioi R = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (hu | hu)
      · exact hu.1
      · exact hR.trans_lt hu
    · intro hu
      by_cases h : u ≤ R
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hdis : Disjoint (Ioc (0 : ℝ) R) (Ioi R) :=
    Set.disjoint_left.2 fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hl : (∫ u in Ioc 0 R, g u) = ∫ u in 0..R, u * hole u := by
    rw [intervalIntegral.integral_of_le hR]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp only [g, abs_of_pos hu.1, min_eq_right hu.2]
  have hr : (∫ u in Ioi R, g u) = R * ∫ u in Ioi R, hole u := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change R < u at hu
    simp only [g, abs_of_pos (hR.trans_lt hu), min_eq_left hu.le]
  rw [← hsets, setIntegral_union hdis measurableSet_Ioi hm.integrableOn hm.integrableOn, hl, hr]
  unfold countVariance
  ring

theorem countVariance_le_log {R : ℝ} (hR : 1 ≤ R) :
    countVariance R ≤ 1 + (2 / Real.pi ^ 2) * (1 + Real.log R) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsmall : (∫ u in (0 : ℝ)..1, u * hole u) ≤ 1 / 2 := by
    calc
      _ ≤ ∫ u in (0 : ℝ)..1, u :=
        intervalIntegral.integral_mono_on zero_le_one
          (weighted_continuous.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
          (fun u hu => (mul_le_mul_of_nonneg_left (hole_le_one u) hu.1).trans_eq (mul_one u))
      _ = _ := by rw [integral_id]; norm_num
  have hinv : ContinuousOn (fun u : ℝ => u⁻¹) (uIcc 1 R) := by
    apply continuousOn_id.inv₀
    intro x hx
    rw [uIcc_of_le hR] at hx
    exact (lt_of_lt_of_le zero_lt_one hx.1).ne'
  have hmid : (∫ u in (1 : ℝ)..R, u * hole u) ≤ (Real.pi ^ 2)⁻¹ * Real.log R := by
    calc
      _ ≤ ∫ u in (1 : ℝ)..R, (Real.pi ^ 2)⁻¹ * u⁻¹ := by
        apply intervalIntegral.integral_mono_on hR (weighted_continuous.intervalIntegrable _ _)
          ((continuousOn_const.mul hinv).intervalIntegrable)
        intro u hu
        have hu0 := lt_of_lt_of_le zero_lt_one hu.1
        refine (mul_le_mul_of_nonneg_left (hole_le_inv hu0) hu0.le).trans_eq ?_
        change u * ((Real.pi ^ 2)⁻¹ * (u ^ 2)⁻¹) = (Real.pi ^ 2)⁻¹ * u⁻¹
        field_simp
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hR0, div_one]
  have htail := mul_le_mul_of_nonneg_left (tail_le hR0) (show 0 ≤ 2 * R by positivity)
  have he : 2 * R * ((Real.pi ^ 2)⁻¹ / R) = 2 * (Real.pi ^ 2)⁻¹ := by
    field_simp
  rw [he] at htail
  unfold countVariance
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (weighted_continuous.intervalIntegrable 0 1) (weighted_continuous.intervalIntegrable 1 R)]
  rw [div_eq_mul_inv]
  linarith

/-- By evenness and translation, the two tails give the sine covariance of
the interval (a,b] with its enlargement (a-d,b+d]. -/
def nestedCovariance (a b d : ℝ) : ℝ :=
  ∫ t in Ioc a b, ((∫ u in Ioi (t - a + d), hole u) +
    ∫ u in Ioi (b - t + d), hole u)

theorem nestedCovariance_nonneg (a b d : ℝ) : 0 ≤ nestedCovariance a b d :=
  integral_nonneg fun _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

theorem nestedCovariance_le {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d) :
    nestedCovariance a b d ≤ (2 * (Real.pi ^ 2)⁻¹ / d) * (b-a) := by
  let f (t : ℝ) := (∫ u in Ioi (t-a+d), hole u) + ∫ u in Ioi (b-t+d), hole u
  have bound {v : ℝ} (hv : d ≤ v) :
      (∫ u in Ioi v, hole u) ≤ (Real.pi ^ 2)⁻¹ / d :=
    (tail_le (hd.trans_le hv)).trans (div_le_div_of_nonneg_left (by positivity) hd hv)
  have h := norm_setIntegral_le_of_norm_le_const (f := f) (μ := volume)
    (s := Ioc a b) (C := 2 * (Real.pi ^ 2)⁻¹ / d)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) (by
      intro t ht
      have ht' := ht.1.le
      have ht'' := ht.2
      dsimp [f]
      have hpos (y : ℝ) : 0 ≤ ∫ u in Ioi y, hole u :=
        integral_nonneg fun x => (show 0 ≤ hole x from sq_nonneg _)
      rw [abs_of_nonneg (add_nonneg (hpos _) (hpos _))]
      exact (add_le_add (bound (v := t-a+d) (by linarith))
        (bound (v := b-t+d) (by linarith))).trans_eq (by ring))
  rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h
  exact (Real.le_norm_self _).trans h

theorem nestedCovariance_tendsto {a b : ℝ} (hab : a ≤ b) :
    Filter.Tendsto (fun k : ℕ => nestedCovariance a b ((k : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun k : ℕ => nestedCovariance_nonneg a b ((k : ℝ) + 1))
    (fun k : ℕ => nestedCovariance_le hab (show 0 < (k : ℝ) + 1 by positivity))
  have hd : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using ((tendsto_const_nhds (x := 2 * (Real.pi ^ 2)⁻¹)).div_atTop hd).mul_const (b-a)

/-- At this explicit length the cap forces strictly more variance than sine. -/
theorem cap_witness {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) :
    countVariance ((2 / (1 - c)) ^ 2) < (1 - c) * (2 / (1 - c)) ^ 2 := by
  let a := 2 / (1 - c)
  have hd : 0 < 1 - c := sub_pos.mpr hc
  have ha : 1 ≤ a := (le_div_iff₀ hd).2 (by linarith)
  have ha0 := lt_of_lt_of_le zero_lt_one ha
  have hsq : 1 ≤ a ^ 2 := by nlinarith
  have hl := Real.log_le_sub_one_of_pos ha0
  have hπ := Real.pi_gt_three
  have hπ2 : 4 < Real.pi ^ 2 := by nlinarith
  have hcpos : 0 < 2 / Real.pi ^ 2 := by positivity
  have hsmall : 2 / Real.pi ^ 2 < 1 / 2 := (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).2 (by linarith)
  have hlog := countVariance_le_log hsq
  rw [Real.log_pow] at hlog
  have he : (1 - c) * a ^ 2 = 2 * a := by dsimp [a]; field_simp
  change countVariance (a ^ 2) < (1 - c) * a ^ 2
  rw [he]
  calc
    _ ≤ 1 + (2 / Real.pi ^ 2) * (1 + 2 * Real.log a) := by simpa using hlog
    _ ≤ 1 + (2 / Real.pi ^ 2) * (2 * a - 1) := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (by linarith) hcpos.le
    _ < 2 * a := by
      nlinarith [mul_lt_mul_of_pos_right hsmall (show 0 < 2*a-1 by linarith)]

end RiemannResearch.Analysis.SineWindowVariance
