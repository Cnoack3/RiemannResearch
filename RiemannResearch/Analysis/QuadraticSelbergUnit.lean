/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergMajorant
import RiemannResearch.Analysis.QuadraticSelbergIntegral
import RiemannResearch.Analysis.QuadraticSelbergContour
import RiemannResearch.Analysis.QuadraticSelbergModes
import RiemannResearch.Analysis.QuadraticSelbergMain
import RiemannResearch.Analysis.QuadraticSelbergDecay
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A uniform bound on the approaching Mellin line in each unit interval

For the tail step of THEOREM_CATALOG_QUADRATIC_SELBERG_20261226.md, integrate
the local majorant one Cauchy kernel at a time. Each full-line integral is
π independently of the horizontal displacement. The exponential divided
by the square root of the dyadic height has constant norm exp(1).
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private theorem poisson_mass {a : ℝ} (ha : 0 < a) (γ : ℝ) :
    Integrable (fun t : ℝ => a / (a ^ 2 + (t - γ) ^ 2)) ∧
      (∫ t : ℝ, a / (a ^ 2 + (t - γ) ^ 2)) = Real.pi := by
  have he (t : ℝ) : a / (a ^ 2 + (t - γ) ^ 2) =
      a⁻¹ * (1 + (a⁻¹ * (t - γ)) ^ 2)⁻¹ := by
    field_simp
  simp_rw [he]
  constructor
  · have h := (integrable_comp_mul_left_iff (fun x : ℝ => (1 + x ^ 2)⁻¹)
      (inv_ne_zero ha.ne')).mpr integrable_inv_one_add_sq
    exact (h.comp_sub_right γ).const_mul _
  · rw [integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ => (1 + (a⁻¹ * u) ^ 2)⁻¹) γ,
      Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) a⁻¹,
      integral_univ_inv_one_add_sq, inv_inv, abs_of_pos ha, smul_eq_mul]
    field_simp

private theorem integrate_majorant {a B M k : ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    (hm : 0 ≤ M) (S : Finset ℂ) (m : ℂ → ℝ) (hn : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hs : (∑ ρ ∈ S, m ρ) ≤ M) {f : ℝ → ℝ} (hf : Integrable f)
    (h : ∀ t ∈ Ioc k (k + 1), f t ≤ B * (M ^ 2 + M *
      ∑ ρ ∈ S, m ρ * (a / (a ^ 2 + (t - ρ.im) ^ 2)))) :
    (∫ t in Ioc k (k + 1), f t) ≤ B * ((1 + Real.pi) * M ^ 2) := by
  let g (ρ : ℂ) (t : ℝ) := m ρ * (a / (a ^ 2 + (t - ρ.im) ^ 2))
  let G (t : ℝ) := ∑ ρ ∈ S, g ρ t
  have hi (ρ : ℂ) : Integrable (g ρ) := (poisson_mass ha ρ.im).1.const_mul _
  have hG : Integrable G := integrable_finsetSum S fun ρ _ => hi ρ
  have hmass : (∫ t in Ioc k (k + 1), G t) ≤ M * Real.pi := by
    have hp : ∀ t : ℝ, 0 ≤ G t := fun t => Finset.sum_nonneg fun ρ hρ =>
      mul_nonneg (hn ρ hρ) (by positivity)
    apply (setIntegral_le_integral hG (Filter.Eventually.of_forall hp)).trans
    unfold G
    rw [integral_finsetSum S (fun ρ _ => hi ρ)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hs Real.pi_pos.le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ρ _
    unfold g
    rw [integral_const_mul, (poisson_mass ha ρ.im).2]
  have hconst : IntegrableOn (fun _ : ℝ => M ^ 2) (Ioc k (k + 1)) :=
    integrableOn_const (by simp)
  have hmul : IntegrableOn (fun t => M * G t) (Ioc k (k + 1)) :=
    (hG.const_mul M).integrableOn
  calc
    _ ≤ ∫ t in Ioc k (k + 1), B * (M ^ 2 + M * G t) :=
      setIntegral_mono_on hf.integrableOn
        (by simpa only [Pi.add_apply] using! (hconst.add hmul).const_mul B) measurableSet_Ioc h
    _ = B * (M ^ 2 + M * ∫ t in Ioc k (k + 1), G t) := by
      rw [integral_const_mul, integral_add hconst hmul, integral_const_mul,
        setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
        ENNReal.toReal_ofReal zero_le_one, one_smul]
    _ ≤ B * (M ^ 2 + M * (M * Real.pi)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hm)) hb
    _ = _ := by ring

private theorem density_abs {j : ℕ} (hj : 2 < scale j) (t : ℝ) :
    let s : ℂ := (abscissa j : ℂ) + t * Complex.I
    ‖density j t‖ = Real.exp 1 / (2 * Real.pi) * ‖dyadicWeight s‖ *
      (1 / scale j * ‖deriv (deriv riemannZeta) s / riemannZeta s‖) := by
  have hy : 0 < scale j := by linarith
  have h : abscissa j * scale j = scale j / 2 + 1 := by
    rw [abscissa, add_mul, div_mul_cancel₀ _ hy.ne']
    ring
  have he : ‖Complex.exp (((abscissa j : ℂ) + t * Complex.I) * scale j)‖ =
      Real.sqrt ((2 : ℝ) ^ j) * Real.exp 1 := by
    rw [Complex.norm_exp]
    have hr : (((abscissa j : ℂ) + t * Complex.I) * scale j).re =
        abscissa j * scale j := by simp
    rw [hr, h, Real.exp_add, Real.exp_half, scale_eq, Real.exp_log (by positivity)]
  dsimp only [density, integrand]
  rw [norm_div, norm_mul, norm_mul, he, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < Real.sqrt ((2 : ℝ) ^ j) * scale j)]
  field_simp

private theorem weight_unit {j : ℕ} (hj : 2 < scale j) {k t : ℝ} (hk : 6 ≤ |k|)
    (ht : t ∈ Ioc k (k + 1)) :
    ‖dyadicWeight ((abscissa j : ℂ) + t * Complex.I)‖ ≤ 88 / (1 + k ^ 2) := by
  have hd : |k - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hb := abs_add_le (k - t) t
  rw [sub_add_cancel] at hb
  have ht' : 1 ≤ |t| := by linarith
  have hs : k ^ 2 ≤ (2 * |t|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  rw [mul_pow, sq_abs] at hs
  obtain ⟨hl, hu⟩ := abscissa_mem hj
  have h := dyadicWeight_strip_bound (s := (abscissa j : ℂ) + t * Complex.I)
    (by simpa using hl.le) (by simp; linarith) (by simpa using ht')
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, zero_mul, add_zero, zero_add, mul_one] at h
  apply h.trans
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem unit_of_majorant
    (hi : ∀ j : ℕ, 2 < scale j → Integrable (density j))
    (hloc : ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℝ, 5 ≤ |k| → ∃ (S : Finset ℂ) (m : ℂ → ℝ),
      (∀ ρ ∈ S, 0 ≤ m ρ) ∧ (∑ ρ ∈ S, m ρ) ≤ C * Real.log (|k| + 3) ∧
        ∀ a t : ℝ, 0 < a → a < 1 / 2 → |t - k| ≤ 1 / 2 →
          let s : ℂ := ((1 / 2 + a : ℝ) : ℂ) + t * Complex.I
          a * ‖deriv (deriv riemannZeta) s / riemannZeta s‖ ≤
            (C * Real.log (|k| + 3)) ^ 2 + (C * Real.log (|k| + 3)) *
              ∑ ρ ∈ S, m ρ * (a / (a ^ 2 + (t - ρ.im) ^ 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℤ, 6 ≤ |(k : ℝ)| → ∀ j : ℕ, 2 < scale j →
      (∫ t in Ioc (k : ℝ) ((k : ℝ) + 1), ‖density j t‖) ≤
        C * (Real.log (|(k : ℝ)| + 3) ^ 2 / (1 + (k : ℝ) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := hloc
  have hc : 0 < C := by linarith
  let P := Real.exp 1 / (2 * Real.pi)
  have hp : 0 < P := by unfold P; positivity
  refine ⟨P * 88 * (1 + Real.pi) * (2 * C) ^ 2, by positivity, ?_⟩
  intro k hk j hj
  let x := (k : ℝ) + 1 / 2
  have hx : 5 ≤ |x| := by
    have g := abs_add_le x (-(1 / 2 : ℝ))
    rw [show x + -(1 / 2) = k by unfold x; ring,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at g
    linarith
  obtain ⟨S, m, hn, hs, hdom⟩ := h x hx
  let M := C * Real.log (|x| + 3)
  have hm : 0 ≤ M := mul_nonneg hc.le (Real.log_nonneg (by linarith))
  have hw : M ≤ 2 * C * Real.log (|(k : ℝ)| + 3) := by
    have g := abs_add_le (k : ℝ) (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at g
    have hb : |x| + 3 ≤ (|(k : ℝ)| + 3) ^ 2 := by
      unfold x
      nlinarith [sq_nonneg |(k : ℝ)|]
    have he := Real.log_le_log (by positivity) hb
    rw [Real.log_pow] at he
    norm_num at he
    exact (mul_le_mul_of_nonneg_left he hc.le).trans_eq (by ring)
  have ha : 0 < 1 / scale j := one_div_pos.mpr (by linarith)
  let B := P * (88 / (1 + (k : ℝ) ^ 2))
  have hb : 0 ≤ B := by unfold B; positivity
  have hbound := integrate_majorant (k := (k : ℝ)) ha hb hm S m hn hs (hi j hj).norm
    (by
      intro t ht
      have ht' : |t - x| ≤ 1 / 2 := by
        unfold x
        exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h' := hdom _ t ha (one_div_lt_one_div_of_lt (by norm_num) hj) ht'
      rw [density_abs hj t]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (weight_unit hj hk ht) hp.le)
        h' (mul_nonneg ha.le (norm_nonneg _)) hb)
  apply hbound.trans
  calc
    _ ≤ B * ((1 + Real.pi) * (2 * C * Real.log (|(k : ℝ)| + 3)) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hm hw _) (by positivity)) hb
    _ = _ := by unfold B; ring

/-- The bound is uniform in every j with log(2^j) > 2, for positive
and negative unit intervals outside the displayed compact range. -/
theorem unit_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℤ, 6 ≤ |(k : ℝ)| → ∀ j : ℕ, 2 < scale j →
      (∫ t in Ioc (k : ℝ) ((k : ℝ) + 1), ‖density j t‖) ≤
        C * (Real.log (|(k : ℝ)| + 3) ^ 2 / (1 + (k : ℝ) ^ 2)) :=
  unit_of_majorant (fun _ hj => density_integrable rh hj) (local_majorant rh)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.unit_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_bound

end RiemannResearch.Analysis.QuadraticSelbergWindow
