import RiemannResearch.Analysis.MellinSampleCircle
import RiemannResearch.Analysis.MellinSampleCancel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A uniform lower bound on the pole-clearing product along one circle

The circle surrounds an upper pole and excludes all lower poles. The
choice of the radius depends only on the finite list of nearby labels.
-/
noncomputable section
open Set Real Metric
namespace RiemannResearch.Analysis.MellinSampleOscillation

private theorem denom_lower {a t r : ℝ} (hr : r ≤ 1/2) {z : ℂ}
    (hz : z ∈ sphere ((t:ℂ)+Complex.I) r) :
    |r - (|a-t|)| ≤ ‖denom a z‖ := by
  have hd : ‖z - ((t:ℂ)+Complex.I)‖ = r := by
    rwa [mem_sphere,dist_eq_norm] at hz
  have hh : 1 ≤ ‖z - (a:ℂ) + Complex.I‖ := by
    have h := (Complex.abs_im_le_norm (z - ((t:ℂ)+Complex.I))).trans_eq hd
    apply le_trans _ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.I_im] at h ⊢
    linarith [(abs_le.mp h).1,le_abs_self (z.im - 0 + 1)]
  have hl := abs_norm_sub_norm_le (z - ((t:ℂ)+Complex.I)) (((a:ℂ)-t))
  rw [hd,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_sub,
    show z - ((t:ℂ)+Complex.I) - (a-t) = z-a-Complex.I by ring] at hl
  have he : denom a z = (z-a-Complex.I)*(z-a+Complex.I) := by
    unfold denom
    calc
      _ = (z-a)^2 - Complex.I^2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  rw [he,norm_mul]
  exact hl.trans (le_mul_of_one_le_right (norm_nonneg _) hh)

theorem circle_clearing {ι : Type*} (A : ι → ℝ) (s : Finset ι) (i₀ : ι)
    {K : ℝ} (hk : 1 ≤ K) (hs : (s.card:ℝ) ≤ 4100 * K) :
    ∃ r ∈ Icc (1/4:ℝ) (1/2), ∀ z ∈ sphere ((A i₀ : ℂ)+Complex.I) r,
      Real.exp (-1200000 * K) ≤ ‖clearing A s z‖ := by
  obtain ⟨r,hr,w,hw,hw'⟩ := choose_radius s (fun i => |A i - A i₀|)
  refine ⟨r,hr,?_⟩
  intro z hz
  have hl : Real.log 64 ≤ 63 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)]
  have hlog : -1200000 * K ≤ ∑ i ∈ s, (2 * log (w i) - 4 * log 64) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    linarith only [hw',hs,hk,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg s.card)]
  rw [clearing,norm_prod]
  apply (Real.exp_le_exp.mpr hlog).trans
  rw [Real.exp_sum]
  apply Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le)
  intro i hi
  have h := (hw i hi).2.trans (denom_lower hr.2 hz)
  rw [Real.exp_sub,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log (hw i hi).1,Real.exp_log (by norm_num : (0:ℝ)<64),
    norm_div,norm_pow,norm_pow,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hw i hi).1.le h _) (by positivity)

end RiemannResearch.Analysis.MellinSampleOscillation
