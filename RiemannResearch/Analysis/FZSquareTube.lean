import RiemannResearch.Analysis.FZSquaredLevels
import Mathlib.Tactic

/-!
# Paying for the full square rate in a lattice tube
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem SquareLevel.mono {L C d H A B : ℝ} {f : ℂ → ℂ}
    (h : SquareLevel L C d H A f) (hab : A ≤ B) : SquareLevel L C d H B f :=
  ⟨h.1.trans hab, fun r hr hr' w hw => (h.2.1 r hr hr' w hw).trans
    (mul_le_mul_of_nonneg_right hab (Real.exp_nonneg _)),
    fun w hi hx hy => (h.2.2 w hi hx hy).trans
    (mul_le_mul_of_nonneg_right hab (Real.exp_nonneg _))⟩

/-- The quadratic correction has error exactly minus the square of the original error. -/
theorem product_of_square {α T C κ t A δ : ℝ} {f : ℂ → ℂ}
    (hα : 0 < α) (ht : 1 < T) (hk : 1 ≤ κ) (hd : 256 * δ ≤ 1)
    (hm : Represents (Real.log T) t f)
    (hsq : SquareLevel (Real.log T) C (1 / κ) (1 / (2 * α)) A f) :
    ProductControl T δ t (halfWidth α T) κ (2 * circleCost C) A := by
  obtain ⟨ha, hl, hr⟩ := hsq
  let L := Real.log T
  let r := κ * (1 + Real.log A)
  have hL : 0 < L := Real.log_pos ht
  have hr1 : 1 ≤ r := one_le_mul_of_one_le_of_one_le hk
    (le_add_of_nonneg_right (Real.log_nonneg ha))
  obtain ⟨m, hma, hf⟩ := hm
  let m' : ℂ → ℂ := fun w => m w * (2 - riemannZeta w * m w)
  have hid (w : ℂ) : ‖(riemannZeta * m') w - 1‖ = ‖f (scaled L t w)‖ ^ 2 := by
    have he : (riemannZeta * m') w - 1 = -((riemannZeta * m) w - 1) ^ 2 := by
      simp only [Pi.mul_apply, m']
      ring
    rw [he, norm_neg, norm_pow, hf]
  intro hs
  change 256 * r < L at hs
  refine ⟨m', ?_, ?_, ?_⟩
  · intro w hw
    have hn : w ≠ 1 := by
      rintro rfl
      have hi := (Complex.abs_re_le_norm (1 - center T t r)).trans
        (show ‖1 - center T t r‖ ≤ 6 * (r / Real.log T) from mem_closedBall_iff_norm.mp hw)
      simp only [center, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
        add_zero] at hi
      have hsmall : r / Real.log T < 1 / 256 := (div_lt_iff₀ hL).mpr (by linarith)
      linarith [(abs_le.mp hi).2]
    exact (hma w).mul (analyticAt_const.sub ((analyticAt_riemannZeta hn).mul (hma w)))
  · intro w hw
    have he : ‖w - center T t r‖ = 6 * (r / L) := mem_sphere_iff_norm.mp hw
    have hh : scaled L t w = (L : ℂ) * (w - center T t r) + r := by
      simp only [scaled, center, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      have hn : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      dsimp [L] at hn ⊢
      field_simp [hn]
      ring
    have hv : ‖scaled L t w‖ ≤ 7 * r := by
      rw [hh]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, he, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hL, abs_of_pos (by linarith : 0 < r)]
      field_simp
      linarith
    have hu := hl r hr1 hs.le _ hv
    rw [← hid] at hu
    have h := norm_sub_norm_le ((riemannZeta * m') w) 1
    rw [norm_one] at h
    change ‖(riemannZeta * m') w‖ ≤ A * Real.exp (2 * circleCost C * r)
    linarith
  · intro w hw hx hy
    have hi : |(scaled L t w).im| ≤ 1 / (2 * α) := by
      rw [scaled_im, abs_mul, abs_of_pos hL]
      refine (mul_le_mul_of_nonneg_left hw hL.le).trans_eq ?_
      change L * (1 / (2 * α * L)) = _
      field_simp
    have hv : 256 * (scaled L t w).re ≤ L := by
      rw [scaled_re]
      have hmax : max δ (r / L) ≤ 1 / 256 :=
        max_le (by linarith) ((div_le_iff₀ hL).mpr (by linarith))
      have hxy : w.re - 1 / 2 ≤ 1 / 256 := hy.trans hmax
      nlinarith
    have hu := hr _ hi (by rw [scaled_re]; exact mul_nonneg hL.le hx) hv
    rw [← hid, scaled_re] at hu
    convert hu using 3
    ring
/-- Width is absorbed into a constant additive enlargement of the level. -/
theorem square_tube {α C κ c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hk : 1 ≤ κ) (hck : c * κ < 1) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ {T t A δ : ℝ} {f : ℂ → ℂ}, 4 ≤ T → |t| ≤ T + 1 →
      halfWidth α T < 1 / 2 → 256 * δ ≤ 1 → Represents (Real.log T) t f →
      SquareLevel (Real.log T) C (1 / κ) (1 / (2 * α)) A f →
      tubeMass T c δ t (halfWidth α T) ≤ F * (A + Real.exp (1 / (2 * α))) := by
  have hκ := zero_lt_one.trans_le hk
  have ht : 0 < 1 / κ - c := sub_pos.mpr ((lt_div_iff₀ hκ).mpr hck)
  obtain ⟨D, hD, hd⟩ := uniform_tubeCost (K := 2 * circleCost C + 1)
    (by unfold circleCost; positivity)
  refine ⟨D * ((1 / κ - c)⁻¹ * Real.exp 1), by positivity, ?_⟩
  intro T t A δ f hT hh hw hδ hm hsq
  have hT' : 1 < T := by linarith
  have hl := Real.log_pos hT'
  let B := A + Real.exp (1 / (2 * α))
  let r := κ * (1 + Real.log B)
  have hB : 1 ≤ B := hsq.1.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
  have he : Real.exp (1 / (2 * α)) ≤ B := le_add_of_nonneg_left (by linarith [hsq.1])
  have hu : 1 / (2 * α) ≤ Real.log B := by
    simpa using Real.log_le_log (Real.exp_pos _) he
  have hb := Real.log_nonneg hB
  have hr : 1 + Real.log B ≤ r := le_mul_of_one_le_left (by linarith) hk
  have hwidth : halfWidth α T ≤ r / Real.log T := by
    rw [halfWidth, show 1 / (2 * α * Real.log T) = (1 / (2 * α)) / Real.log T by ring]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tube_price hκ hB (le_refl r) hck) hD)
  apply hd hT hc hh hw (by linarith) hwidth
  by_cases hs : 256 * r < Real.log T
  · exact Or.inr (small_disk_test hT' (by unfold halfWidth; positivity) hk hB
      (product_of_square hα hT' hk hδ hm
        (hsq.mono (le_add_of_nonneg_right (Real.exp_nonneg _)))) hs)
  · exact Or.inl ⟨le_of_not_gt hs, by nlinarith⟩

theorem thin_tube {c ε : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ t h : ℝ, |t| ≤ T + 1 → h < 1 / 2 →
      tubeMass T c (coreRadius c T) t h ≤ D * Real.exp (ε * Real.log T) := by
  obtain ⟨B, hB, hb⟩ := local_zero_count
  refine ⟨2 * B * (2 / ε), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (coreRadius_tendsto c).eventually_le_const (by positivity : (0 : ℝ) < ε / 2)] with T hT hδ
  intro t h ht hh
  have hT' : 1 < T := by linarith
  have hl := Real.log_pos hT'
  have hlt : |t - 1 / 2| + 3 ≤ T ^ 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp ht
    have h' : |t - 1 / 2| ≤ T + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hlog := Real.log_le_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hc0 : c * coreRadius c T ≤ ε / 2 := by nlinarith
  have he : c * (Real.log T * coreRadius c T) ≤ ε / 2 * Real.log T := by
    linarith only [mul_le_mul_of_nonneg_right hc0 hl.le]
  have hl' : Real.log T ≤ 2 / ε * Real.exp (ε / 2 * Real.log T) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith [Real.add_one_le_exp (ε / 2 * Real.log T)]
  have hcount : (Ncount (t - 1 / 2) (t - 1 / 2 + 1) : ℝ) ≤
      2 * B * (2 / ε * Real.exp (ε / 2 * Real.log T)) := by
    refine (hb _).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hlog.trans
      (mul_le_mul_of_nonneg_left hl' (by norm_num : (0 : ℝ) ≤ 2))) (by linarith : 0 ≤ B)]
  refine (tubeMass_unit hT' hc hh le_rfl).trans ((mul_le_mul (Real.exp_le_exp.mpr he)
    hcount (by positivity) (Real.exp_nonneg _)).trans_eq ?_)
  rw [show ε * Real.log T = ε / 2 * Real.log T + ε / 2 * Real.log T by ring, Real.exp_add]
  ring

#print axioms square_tube
#print axioms thin_tube

end RiemannResearch.Analysis.FZInterval
