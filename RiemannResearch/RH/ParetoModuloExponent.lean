import RiemannResearch.RH.ParetoModuloDyadicBound
import RiemannResearch.RH.ParetoFiniteSimplicity
import Mathlib.Tactic

/-! # Exact growth exponent of the signed modulo Gram forms

Source: the user's passing problem. The horizontal shift approaches each
critical point from the right. The exponent applies to bounds uniform in the finite section size.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.ModuloGram

open ModuloSimplicity
open MellinFrequency (criticalPoint criticalPoint_ne_zero)

def shift (c d : ℝ) := criticalPoint c + (d : ℂ)

theorem shift_zero (c : ℝ) : Tendsto (shift c) (𝓝[>] (0:ℝ)) (𝓝 (criticalPoint c)) := by
  have hc : Continuous (shift c) := by unfold shift; fun_prop
  simpa [shift] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem ratio_shift (c d : ℝ) :
    ratio (shift c d) = Real.exp (-2 * d * Real.log 2) := by
  unfold ratio
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2), Complex.sub_re,
    Complex.one_re, shift, Complex.add_re, MellinFrequency.criticalPoint_re,
    Complex.ofReal_re, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  push_cast
  apply (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  conv_rhs => rhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← Real.exp_add]
  congr 1
  ring

theorem first_exact {s : ℂ} (hs : 1 / 2 < s.re) :
    paretoMellin first s = (1 - (2:ℂ) ^ (-s)) / s := by
  have he : first = hilbertOne - (1 / 2 : ℝ) • double hilbertOne := by
    rw [first, CoefficientStabilization.paretoPoint_eq_scaled_dilation_difference]
    norm_num [double, hilbertDilation_one]
  have hm (f : ThresholdHilbert) : paretoMellinContinuous s hs f = paretoMellin f s := rfl
  rw [he, ← hm, map_sub, hm, hm, paretoMellin_smul, double, paretoMellin_dilation,
    paretoMellin_one s hs, Complex.real_smul]
  push_cast
  rw [sub_eq_add_neg (1:ℂ) s, Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),
    Complex.cpow_one]
  ring

theorem first_floor (c : ℝ) :
    ∃ b > (0:ℝ), ∀ᶠ d in 𝓝[>] (0:ℝ), b ≤ ‖paretoMellin first (shift c d)‖ ^ 2 := by
  let w := fun s : ℂ => (1 - (2:ℂ) ^ (-s)) / s
  have hn : (2:ℂ) ^ (-criticalPoint c) ≠ 1 := by
    intro h
    have hh := congrArg norm h
    rw [norm_one, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2),
      Complex.neg_re, MellinFrequency.criticalPoint_re] at hh
    have hl := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
      (by norm_num : -(1 / 2 : ℝ) < 0)
    exact hl.ne hh
  have hp : 0 < ‖w (criticalPoint c)‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hn.symm)
      (criticalPoint_ne_zero c))) _
  have hw : ContinuousAt w (criticalPoint c) := by
    unfold w
    simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
    fun_prop (disch := exact criticalPoint_ne_zero c)
  refine ⟨_, half_pos hp, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ((hw.tendsto.comp (shift_zero c)).norm.pow 2).eventually
    (lt_mem_nhds (half_lt_self hp))] with d hd hh
  have hs : 1 / 2 < (shift c d).re := by
    change 0 < d at hd
    simpa [shift] using hd
  rw [first_exact hs]
  exact hh.le

/-- Horizontal factorization, with the order of the actual zeta zero. -/
theorem quotient_bounds (c : ℝ) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ d in 𝓝[>] (0:ℝ),
      a * d ^ (2 * order c) ≤ ‖riemannZeta (shift c d) / shift c d‖ ^ 2 ∧
      ‖riemannZeta (shift c d) / shift c d‖ ^ 2 ≤ b * d ^ (2 * order c) := by
  obtain ⟨g,hg,hn,_,he⟩ := actualMellinZetaQuotient_factor c (order c)
    (by rw [actualMellinZetaQuotient_analyticOrderAt, order_cast])
  have hp := pow_pos (norm_pos_iff.mpr hn) 2
  have ht := ((hg.continuousAt.tendsto.comp (shift_zero c)).norm.pow 2)
  refine ⟨_, half_pos hp, ‖g (criticalPoint c)‖ ^ 2 + 1, by linarith, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (shift_zero c).eventually he,
    ht.eventually (lt_mem_nhds (half_lt_self hp)),
    ht.eventually (gt_mem_nhds (lt_add_one _))] with d hd h hl hu
  change 0 < d at hd
  have hh : ‖riemannZeta (shift c d) / shift c d‖ ^ 2 =
      ‖g (shift c d)‖ ^ 2 * d ^ (2 * order c) := by
    change ‖actualMellinZetaQuotient (shift c d)‖ ^ 2 = _
    rw [h, norm_mul, norm_pow, show shift c d - criticalPoint c = (d:ℂ) by
      simp [shift], Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
      mul_pow, ← pow_mul, Nat.mul_comm (order c), mul_comm]
  rw [hh]
  exact ⟨mul_le_mul_of_nonneg_right hl.le (by positivity),
    mul_le_mul_of_nonneg_right hu.le (by positivity)⟩

theorem sharp_exponent (rh : RiemannHypothesis) (c : ℝ) :
    ∃ L > (0:ℝ), ∃ U > (0:ℝ), ∀ᶠ d in 𝓝[>] (0:ℝ),
      Bound (shift c d) (U / d ^ (2 * order c + 1)) ∧
      ∀ B : ℝ, 0 ≤ B → Bound (shift c d) B → L ≤ d ^ (2 * order c + 1) * B := by
  obtain ⟨a,ha,b,hb,hq⟩ := quotient_bounds c
  obtain ⟨e,he,hf⟩ := first_floor c
  refine ⟨e / (2 * b), by positivity, 1 / (2 * a), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hq, hf,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))]
    with d hd h hdw hd1
  change 0 < d at hd
  have hr : (shift c d).re = 1 / 2 + d := by simp [shift]
  have hs : 1 / 2 < (shift c d).re := by linarith
  have h1 : shift c d ≠ 1 := by
    intro hx
    rw [hx, Complex.one_re] at hr
    linarith
  constructor
  · apply upper hs h1
    rw [hr, show (2:ℝ) * (1 / 2 + d) - 1 = 2 * d by ring, pow_succ]
    calc
      _ = 2 * d * (a * d ^ (2 * order c)) * (1 / (2 * a) / (d ^ (2 * order c) * d)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.1
        (by positivity)) (by positivity)
  · intro B hB hg
    have hratio : 1 - ratio (shift c d) ≤ 2 * d := by
      rw [ratio_shift]
      have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith [Real.add_one_le_exp (-2 * d * Real.log 2),
        mul_le_mul_of_nonneg_left hl hd.le]
    apply (div_le_iff₀ (by positivity : 0 < 2 * b)).mpr
    calc
      e ≤ ‖paretoMellin first (shift c d)‖ ^ 2 := hdw
      _ ≤ _ := lower rh hs h1 hg
      _ ≤ 2 * d * (‖riemannZeta (shift c d) / shift c d‖ ^ 2 * B) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ ≤ 2 * d * (b * d ^ (2 * order c) * B) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h.2 hB) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- One fixed threshold on arbitrarily small positive shifts. -/
def FourthTest (c : ℝ) : Prop :=
  ∃ᶠ d in 𝓝[>] (0:ℝ), Bound (shift c d) (1 / d ^ 4)

theorem fourth_iff (rh : RiemannHypothesis) (c : ℝ) : FourthTest c ↔ order c ≤ 1 := by
  obtain ⟨L,hL,U,hU,h⟩ := sharp_exponent rh c
  constructor
  · intro hf
    by_contra! hm
    apply hf
    filter_upwards [h, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hL),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
      with d hh hd hdl hd1
    change 0 < d at hd
    intro hc
    have hl := hh.2 _ (by positivity) hc
    have hu := pow_le_pow_of_le_one hd.le hd1.le (show 5 ≤ 2 * order c + 1 by omega)
    have hlt := mul_le_mul_of_nonneg_right hu (show 0 ≤ 1 / d ^ 4 by positivity)
    rw [show d ^ 5 * (1 / d ^ 4) = d by field_simp] at hlt
    exact hdl.not_ge (hl.trans hlt)
  · intro hm
    apply Eventually.frequently
    filter_upwards [h, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (inv_pos.mpr hU)), eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with d hh hd hdu hd1
    change 0 < d at hd
    intro n a
    apply (hh.1 n a).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hu : d * U < 1 := (lt_div_iff₀ hU).mp (by rwa [one_div])
    have hp := pow_le_pow_of_le_one hd.le hd1.le (show 2 * order c + 1 ≤ 3 by omega)
    linarith only [hp, mul_lt_mul_of_pos_right hu (pow_pos hd 3)]

theorem passing_iff (rh : RiemannHypothesis) :
    (∀ R : ℕ, ∃ n : ℕ, 32 ≤ n ∧ Pass ((R:ℝ) + 1) n) ↔ ∀ c : ℝ, FourthTest c := by
  simp_rw [fourth_iff rh]
  rw [← finite_criterion rh, allSimple_iff_grid rh, critical_iff_grid]

end RiemannResearch.RH.Pareto.ModuloGram
