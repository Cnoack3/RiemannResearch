import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic

/-!
# Exact Poisson formula for a translated progression

In (5) of RH/FZPhaseSelberg.md change variables to x = t/h. The
phase v below is the translation divided by h, and a is h times the
logarithm of the frequency ratio. The integral is in the x variable.
-/

noncomputable section
open MeasureTheory Filter
open scoped FourierTransform SchwartzMap ContDiff Real
namespace RiemannResearch.Analysis.FZInterval

def oscillatory (f : ℝ → ℂ) (a : ℝ) :=
  ∫ x : ℝ, Complex.exp (↑(x * a) * Complex.I) * f x

theorem modulated_fourier (f : ℝ → ℂ) (a u : ℝ) :
    𝓕 (fun x => Complex.exp (↑(x * a) * Complex.I) * f x) u =
      oscillatory f (a - 2 * π * u) := by
  rw [Real.fourier_real_eq_integral_exp_smul, oscillatory]
  congr 1
  ext x
  rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem progression_poisson (f : ℝ → ℂ) (hc : HasCompactSupport f)
    (hd : ContDiff ℝ ∞ f) (a v : ℝ) :
    ∑' j : ℤ, Complex.exp (↑((v + j) * a) * Complex.I) * f (v + j) =
      ∑' q : ℤ, oscillatory f (a - 2 * π * q) * fourier q (v : UnitAddCircle) := by
  let g := fun x : ℝ => Complex.exp (↑(x * a) * Complex.I) * f x
  have h : HasCompactSupport g := hc.mul_left
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun x => Complex.exp
      (Complex.ofRealCLM (x * a) * Complex.I) * f x)
    fun_prop
  let F := h.toSchwartzMap hg
  refine (F.tsum_eq_tsum_fourier v).trans ?_
  refine tsum_congr fun q => ?_
  rw [SchwartzMap.fourier_coe]
  exact congrArg (fun z : ℂ => z * fourier q (v : UnitAddCircle))
    (modulated_fourier f a q)

theorem oscillatory_summable (f : ℝ → ℂ) (hc : HasCompactSupport f)
    (hd : ContDiff ℝ ∞ f) (a : ℝ) :
    Summable (fun q : ℤ => ‖oscillatory f (a - 2 * π * q)‖) := by
  let g := fun x : ℝ => Complex.exp (↑(x * a) * Complex.I) * f x
  have h : HasCompactSupport g := hc.mul_left
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun x => Complex.exp
      (Complex.ofRealCLM (x * a) * Complex.I) * f x)
    fun_prop
  let F := h.toSchwartzMap hg
  have hsum : Summable (fun q : ℤ => 𝓕 F (q : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 F).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  refine hsum.norm.congr fun q => ?_
  rw [SchwartzMap.fourier_coe]
  exact congrArg norm (modulated_fourier f a q)

theorem progression_poisson_bound (f : ℝ → ℂ) (hc : HasCompactSupport f)
    (hd : ContDiff ℝ ∞ f) (a v : ℝ) :
    ‖∑' j : ℤ, Complex.exp (↑((v + j) * a) * Complex.I) * f (v + j)‖ ≤
      ∑' q : ℤ, ‖oscillatory f (a - 2 * π * q)‖ := by
  rw [progression_poisson f hc hd]
  have he (q : ℤ) : ‖oscillatory f (a - 2 * π * q) * fourier q (v : UnitAddCircle)‖ =
      ‖oscillatory f (a - 2 * π * q)‖ := by
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  refine (norm_tsum_le_tsum_norm ((oscillatory_summable f hc hd a).congr
    (fun q => (he q).symm))).trans_eq ?_
  exact tsum_congr he

#print axioms progression_poisson
#print axioms progression_poisson_bound

end RiemannResearch.Analysis.FZInterval
