import RiemannResearch.Analysis.MellinBandDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A signed band-limited test for dyadic holes

We evaluate the cosine transform, including its two exceptional frequencies.
The factorization isolates the sign change at distance one without dividing
by zero at either endpoint.
-/

noncomputable section
open MeasureTheory Set Real
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling

def hat (b : ℝ) := (1-b) + Real.sin (2*Real.pi*b)/(2*Real.pi)
def profile (z : ℝ) := ∫ b in (0:ℝ)..1, hat b * Real.cos (b*z)

private theorem sin_integral (k : ℝ) :
    (∫ b in (0:ℝ)..1, sin (k*b)) = (1-cos k)/k := by
  by_cases hk : k = 0
  · simp [hk]
  have hd (b : ℝ) : HasDerivAt (fun x => -cos (k*x)/k) (sin (k*b)) b := by
    have h := (((hasDerivAt_id' b).const_mul k).cos.neg).div_const k
    simp only [Pi.neg_apply, mul_one, neg_mul, neg_neg, mul_div_cancel_right₀ _ hk] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
    ((show Continuous (fun b => sin (k*b)) by fun_prop).intervalIntegrable _ _),
    mul_one, mul_zero, cos_zero]
  ring

private theorem tent_integral {z : ℝ} (hz : z ≠ 0) :
    (∫ b in (0:ℝ)..1, (1-b) * cos (b*z)) = (1-cos z)/z^2 := by
  let F (b : ℝ) := (1-b) * sin (b*z)/z - cos (b*z)/z^2
  have hd (b : ℝ) : HasDerivAt F ((1-b) * cos (b*z)) b := by
    have hx := (hasDerivAt_id' b).mul_const z
    have h := ((((hasDerivAt_id' b).const_sub 1).mul hx.sin).div_const z).sub
      (hx.cos.div_const (z^2))
    have he : (1-b) * cos (b*z) =
        ((-1)*sin (b*z) + (1-b) * (cos (b*z) * (1*z)))/z -
        (-sin (b*z) * (1*z))/z^2 := by
      field_simp
      ring
    rw [he]
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
    ((show Continuous (fun b => (1-b)*cos (b*z)) by fun_prop).intervalIntegrable _ _)]
  simp only [F, sub_self, zero_mul, one_mul, sin_zero, cos_zero]
  ring

private theorem profile_decomposition (z : ℝ) :
    profile z = (∫ b in (0:ℝ)..1, (1-b) * cos (b*z)) +
      ((1-cos z)/(2 * π+z) + (1-cos z)/(2 * π-z))/(2*(2 * π)) := by
  let f (b : ℝ) := (1-b) * cos (b*z)
  let g (b : ℝ) := sin ((2 * π+z)*b)
  let h (b : ℝ) := sin ((2 * π-z)*b)
  have he (b : ℝ) : hat b * cos (b*z) = f b + (g b + h b)/(2*(2 * π)) := by
    unfold f g h hat
    rw [add_mul (2 * π), sub_mul (2 * π), sin_add, sin_sub, mul_comm z b]
    ring
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have hgh : Continuous (fun b => (g b + h b)/(2*(2 * π))) :=
    (hg.add hh).div_const _
  unfold profile
  simp only [he]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hgh.intervalIntegrable _ _),
    intervalIntegral.integral_div,
    intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  unfold g h f
  rw [sin_integral, sin_integral, cos_add, cos_sub, cos_two_pi, sin_two_pi]
  ring

theorem profile_zero : profile 0 = 1/2 := by
  rw [profile_decomposition]
  simp only [mul_zero, cos_zero, mul_one, sub_self, zero_div, add_zero, sub_zero]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

theorem profile_edge {z : ℝ} (hz : z = 2 * π ∨ z = -(2 * π)) : profile z = 0 := by
  have hz' : z ≠ 0 := by rcases hz with h|h <;> rw [h] <;> linarith [pi_pos]
  have he : cos z = 1 := by rcases hz with h|h <;> simp [h,cos_two_pi]
  rw [profile_decomposition, tent_integral hz', he]
  simp

theorem profile_formula {z : ℝ} (hz : z ≠ 0) (hp : z ≠ 2 * π) (hm : z ≠ -(2 * π)) :
    profile z = (1 - cos z) / z^2 / (1 - (z/(2 * π))^2) := by
  have hp' : 2 * π-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hm' : 2 * π+z ≠ 0 := by intro h; apply hm; linarith
  have he : 1-(z/(2 * π))^2 = (2 * π-z)*(2 * π+z)/(2 * π)^2 := by
    field_simp
    ring
  rw [profile_decomposition,tent_integral hz,he]
  field_simp
  ring

theorem hat_bound {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) : |hat b| ≤ 2 := by
  unfold hat
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π),
    abs_of_nonneg (sub_nonneg.mpr hb.2)]
  have hs : |sin (2 * π*b)| / (2 * π) ≤ 1 :=
    (div_le_one (by positivity)).mpr ((abs_sin_le_one _).trans (by linarith [pi_gt_three]))
  linarith [hb.1]

theorem profile_bound (z : ℝ) : |profile z| ≤ 514 / (1 + z^2) := by
  have hz2 : 0 < 1 + z^2 := by positivity
  rcases le_total |z| 16 with hz|hz
  · have ht := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun b => hat b * cos (b*z)) (a := (0:ℝ)) (b := 1) (C := 2) (by
        intro b hb
        rw [uIoc_of_le zero_le_one] at hb
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
          (hat_bound ⟨hb.1.le,hb.2⟩))
    rw [Real.norm_eq_abs,sub_zero,abs_one,mul_one] at ht
    apply ht.trans
    rw [le_div_iff₀ hz2]
    have hs := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at hs
    linarith
  have hp : 2 * (2 * π) ≤ |z| := by linarith [pi_lt_four]
  have ha : 2 * π < |z| := by linarith [pi_pos]
  have h0 : z ≠ 0 := abs_pos.mp (by linarith [pi_pos])
  have h1 : z ≠ 2 * π := by
    intro h
    rw [h, abs_of_pos (by positivity : 0 < 2 * π)] at ha
    exact lt_irrefl _ ha
  have h2 : z ≠ -(2 * π) := by
    intro h
    rw [h,abs_neg,abs_of_pos (by positivity : 0 < 2 * π)] at ha
    exact lt_irrefl _ ha
  have hl : 2 ≤ |z/(2 * π)| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
    exact (le_div_iff₀ (by positivity)).mpr hp
  have hd : 1 ≤ |1 - (z/(2 * π))^2| := by
    have hs := pow_le_pow_left₀ (by norm_num) hl 2
    rw [sq_abs] at hs
    linarith [neg_le_abs (1 - (z/(2 * π))^2)]
  rw [profile_formula h0 h1 h2, abs_div]
  apply (div_le_self (abs_nonneg _) hd).trans
  rw [abs_div, abs_of_nonneg (sq_nonneg z), div_le_div_iff₀ (sq_pos_of_ne_zero h0) hz2]
  have hnum : |1 - cos z| ≤ 2 := (abs_sub _ _).trans (by
    rw [abs_one]
    linarith [abs_cos_le_one z])
  have hs := pow_le_pow_left₀ (by norm_num) hz 2
  rw [sq_abs] at hs
  linarith [mul_le_mul_of_nonneg_right hnum hz2.le]

theorem signed_profile : ∃ g : ℝ → ℝ, (∀ x, 0 ≤ g x) ∧
    (∀ x, profile (2*Real.pi*x) = (1-x^2)*g x) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℝ, |profile z| ≤ C/(1+z^2) := by
  let g (x : ℝ) :=
    if x = 0 then 1/2 else (1 - cos (2 * π*x))/(2 * π*x)^2/(1-x^2)^2
  refine ⟨g,?_,?_,514,by norm_num,profile_bound⟩
  · intro x
    have h : 0 ≤ 1 - cos (2 * π*x) := sub_nonneg.mpr (cos_le_one _)
    unfold g
    split <;> positivity
  intro x
  by_cases hx : x = 0
  · simp [g,hx,profile_zero]
  have hp : 2 * π ≠ 0 := by positivity
  by_cases he : x = 1 ∨ x = -1
  · rw [profile_edge (z := 2 * π*x) (by rcases he with h|h <;> simp [h])]
    rcases he with h|h <;> simp [h]
  have hp' : 2 * π*x ≠ 2 * π := fun h => he (Or.inl ((mul_right_inj' hp).mp (by simpa using h)))
  have hm' : 2 * π*x ≠ -(2 * π) := fun h => he (Or.inr ((mul_right_inj' hp).mp (by simpa using h)))
  have hn : 1 - x^2 ≠ 0 := by
    rw [show 1 - x^2 = (1-x)*(1+x) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm (not_or.mp he).1)) (by
      intro h; apply he; right; linarith)
  unfold g
  rw [if_neg hx, profile_formula (mul_ne_zero hp hx) hp' hm', mul_div_cancel_left₀ _ hp]
  field_simp

theorem admissible_signed : admissibleHat hat := by
  refine ⟨by unfold hat; fun_prop, by simp [hat], 2, by norm_num, ?_⟩
  intro b hb
  have h : |sin (2 * π*b)/(2 * π)| ≤ b := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2 * π),div_le_iff₀ (by positivity)]
    apply abs_sin_le_abs.trans
    rw [abs_of_nonneg (mul_nonneg (by positivity) hb.1),mul_comm]
  unfold hat
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1,h.2]

end RiemannResearch.Analysis.UnitProbe.MellinSampling
