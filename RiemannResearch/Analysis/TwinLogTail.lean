import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncating the signed logarithmic pair integral

Source: user-provided argument for the interval (X, 3X/2]. We keep the
two sinc factors without the translation and bound their absolute tail.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.Analysis.TwinLogFilter

def weight (k : ℕ) (u : ℝ) : ℝ :=
  5/4 * Real.sinc (5*u/8) * Real.sinc (u/(8*k))^k

theorem weight_neg (k : ℕ) (u : ℝ) : weight k (-u) = weight k u := by
  simp only [weight, mul_neg, neg_div, Real.sinc_neg]

private theorem sinc_bd {x : ℝ} (hx : 0 < x) : |Real.sinc x| ≤ 1/x := by
  rw [Real.sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hx.le

theorem weight_bd {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    |weight k u| ≤ 2 * (8 * (k : ℝ))^k * u ^ (-((↑(k+1) : ℝ))) := by
  have h₁ := sinc_bd (show 0 < 5*u/8 by positivity)
  have h₂ := sinc_bd (show 0 < u/(8*k) by positivity)
  simp only [weight, abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < 5/4 by positivity)]
  calc
    _ ≤ 5/4 * (1 / (5*u/8)) * (1 / (u/(8*k)))^k := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) h₂ k) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.rpow_neg hu.le, Real.rpow_natCast, pow_succ,
        show 1 / (u/(8*k)) = 8*k/u by field_simp, div_pow]
      field_simp
      ring

private theorem weight_major {k : ℕ} (hk : 0 < k) :
    IntegrableOn (fun u : ℝ => 2 * (8 * (k : ℝ))^k * u ^ (-((↑(k+1) : ℝ))))
      (Ioi (16 * (k : ℝ))) := by
  have ha : -((↑(k+1) : ℝ)) < -1 := by
    push_cast
    linarith [show (0 : ℝ) < k by positivity]
  exact (integrableOn_Ioi_rpow_of_lt ha (by positivity : (0:ℝ) < 16*k)).const_mul _

theorem weight_integrable {k : ℕ} (hk : 0 < k) : Integrable (weight k) := by
  have hc : (0 : ℝ) < 16*k := by positivity
  have hw : Continuous (weight k) := by unfold weight; fun_prop
  have hr : IntegrableOn (weight k) (Ioi (16 * (k : ℝ))) := by
    refine Integrable.mono' (weight_major hk) hw.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact weight_bd hk (hc.trans hx)
  have hl : IntegrableOn (weight k) (Iio (-(16 * (k : ℝ)))) := by
    have hr' : IntegrableOn (weight k) (Ioi (- -(16 * (k : ℝ)))) := by rwa [neg_neg]
    simpa only [Function.comp_def, weight_neg] using hr'.comp_neg_Iio
  have h := (hl.union (show IntegrableOn (weight k) (Icc (-(16*(k : ℝ))) (16*k))
    from hw.integrableOn_Icc)).union hr
  rwa [Iio_union_Icc_eq_Iic (by linarith : -(16*(k : ℝ)) ≤ 16*k),
    Iic_union_Ioi, integrableOn_univ] at h

theorem weight_tail {k : ℕ} (hk : 0 < k) :
    (∫ u in (Icc (-(16*(k : ℝ))) (16*k))ᶜ, |weight k u|) ≤ 4 / ((k : ℝ)*2^k) := by
  have hc : (0 : ℝ) < 16*k := by positivity
  have ha : -((↑(k+1) : ℝ)) < -1 := by
    push_cast
    linarith [show (0 : ℝ) < k by positivity]
  have hw := (weight_integrable hk).abs
  have hr : (∫ u in Ioi (16*(k : ℝ)), |weight k u|) ≤ 2 / ((k : ℝ)*2^k) := by
    refine (setIntegral_mono_on hw.integrableOn (weight_major hk) measurableSet_Ioi
      (fun u hu => weight_bd hk (hc.trans hu))).trans ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hc,
      show -((↑(k+1) : ℝ)) + 1 = -(k : ℝ) by push_cast; ring,
      Real.rpow_neg hc.le, Real.rpow_natCast,
      show (16 : ℝ)*k = 2 * (8*k) by ring, mul_pow (2:ℝ) (8*k)]
    apply le_of_eq
    field_simp
  have hs : (Icc (-(16*(k : ℝ))) (16*k))ᶜ = Iio (-(16*(k : ℝ))) ∪ Ioi (16*k) := by
    ext u
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hd : Disjoint (Iio (-(16*(k : ℝ)))) (Ioi (16*k)) := by
    refine Set.disjoint_left.mpr fun u hl hr' => ?_
    linarith [mem_Iio.mp hl, mem_Ioi.mp hr']
  rw [hs, setIntegral_union hd measurableSet_Ioi hw.integrableOn hw.integrableOn,
    ← integral_Iic_eq_integral_Iio,
    ← integral_comp_neg_Ioi (16*(k : ℝ)) (fun u => |weight k u|)]
  simp only [weight_neg]
  refine (add_le_add hr hr).trans ?_
  apply le_of_eq
  ring

end RiemannResearch.Analysis.TwinLogFilter
