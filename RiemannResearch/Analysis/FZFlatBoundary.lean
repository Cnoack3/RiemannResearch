import RiemannResearch.Analysis.FZFlatMollifier
import RiemannResearch.Analysis.ActualMollifierRightBoundary
import RiemannResearch.Analysis.SymmetricZetaRatio
import RiemannResearch.RH.WeilExplicitFormula.RvM.ZetaGrowth
import Mathlib.Tactic

/-!
# Outer bounds for actual flat mollifiers

For the vertical moment in RH/FZCommonShift.md, pass the sharp Möbius
remainder to the positive logarithmic average before squaring. The
functional equation controls the whole strip, including negative abscissae.
The taper is motivated by Li and Radziwiłł, IMRN 2015, Theorem 3
(https://arxiv.org/abs/1208.2684). No sampled moment is used here.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate
open InghamMollifier SymmetricZetaRatio

def flatError (X Y : ℕ) (s : ℂ) := riemannZeta s * flatMollifier X Y s - 1

theorem flat_error_sum {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y) (s : ℂ) :
    flatError X Y s = ∑ k ∈ Finset.Ico X Y, (taperWeight X Y k : ℂ) *
      (riemannZeta s * mollifier k s - 1) := by
  simp only [flatError, flatMollifier, Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [← Complex.ofReal_sum, taper_sum hx hy, Complex.ofReal_one]
  exact congrArg (fun z : ℂ => z - 1) (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)

theorem flat_tail_exact {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y)
    {s : ℂ} (hs : 1 < s.re) :
    flatError X Y s = -riemannZeta s *
      ∑ k ∈ Finset.Ico X Y, (taperWeight X Y k : ℂ) * mobiusTail k s := by
  rw [flat_error_sum hx hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mollifier_error_exact hs, mul_left_comm]

theorem flat_right_square {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y)
    {s : ℂ} (hs : s.re = 3 / 2) : ‖flatError X Y s‖ ^ 2 ≤ 36 / X := by
  have hxp : 0 < (X : ℝ) := by exact_mod_cast hx
  have h : ‖flatError X Y s‖ ≤ 6 / Real.sqrt X := by
    rw [flat_error_sum hx hy]
    refine (_root_.norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ k ∈ Finset.Ico X Y, taperWeight X Y k * (6 / Real.sqrt X))
      (Finset.sum_le_sum fun k hk => ?_) (by rw [← Finset.sum_mul, taper_sum hx hy, one_mul])
    have hkx := (Finset.mem_Ico.mp hk).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (taper_nonneg hx hy hk)]
    exact mul_le_mul_of_nonneg_left ((mollifier_error_norm_le_right (hx.trans hkx) hs).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (Real.sqrt_le_sqrt (by exact_mod_cast hkx)))) (taper_nonneg hx hy hk)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [div_pow, Real.sq_sqrt hxp.le]
  norm_num

theorem sharp_left_growth {s : ℂ} (hs : -1 / 2 ≤ s.re) {k : ℕ} :
    ‖mollifier k s‖ ≤ (k : ℝ) ^ 2 := by
  unfold mollifier
  refine (_root_.norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ Finset.Icc 1 k, (k : ℝ)) (Finset.sum_le_sum fun n hn => ?_)
    (by simp [Nat.card_Icc, sq])
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  rw [norm_mul, Complex.norm_exp]
  refine (mul_le_of_le_one_left (Real.exp_nonneg _) hm).trans ?_
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  refine le_trans (b := Real.exp (Real.log n)) (Real.exp_le_exp.mpr ?_) ?_
  · nlinarith [Real.log_nonneg h1]
  rw [Real.exp_log (by linarith : 0 < (n : ℝ))]
  exact_mod_cast hn2

theorem flat_left_growth {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y) {s : ℂ} (hs : -1 / 2 ≤ s.re) :
    ‖flatMollifier X Y s‖ ≤ (Y : ℝ) ^ 2 := by
  unfold flatMollifier
  refine (_root_.norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ k ∈ Finset.Ico X Y, taperWeight X Y k * (Y : ℝ) ^ 2)
    (Finset.sum_le_sum fun k hk => ?_) (by rw [← Finset.sum_mul, taper_sum hx hy, one_mul])
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hk
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (taper_nonneg hx hy hk)]
  exact mul_le_mul_of_nonneg_left ((sharp_left_growth (k := k) hs).trans
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr.le) _)) (taper_nonneg hx hy hk)

theorem chi_left_growth {s : ℂ} (ha : -1 / 2 ≤ s.re) (hb : s.re ≤ 1 / 2) (ht : 2 ≤ |s.im|) :
    ‖XiPrime.chiFE s‖ ≤ 2 * Real.exp 20 * |s.im| := by
  let e := 1 / 2 - s.re
  have h0 : 0 ≤ e := by unfold e; linarith
  have h1 : e ≤ 1 := by unfold e; linarith
  have he : (((1 / 2 - e : ℝ) : ℂ) + Complex.I * s.im) = s := by
    apply Complex.ext <;> simp [e]
  have hp : Real.pi ^ (-e) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have hg : (|s.im| / 2) ^ e ≤ |s.im| := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ |s.im| / 2) h1).trans ?_
    rw [Real.rpow_one]
    linarith
  have ht' : 1 ≤ s.im ^ 2 := by nlinarith [sq_abs s.im]
  have hm (x : ℝ) (hx : |x| ≤ 1) : Real.exp (20 * |x| / s.im ^ 2) ≤ Real.exp 20 :=
    Real.exp_le_exp.mpr ((div_le_iff₀ (by linarith : 0 < s.im ^ 2)).mpr (by linarith))
  rcases lt_or_ge e (1 / 2) with h|h
  · have hi := norm_chiFE_symmetric_le_of_abs_lt
      (show |e| < 1 / 2 by rw [abs_of_nonneg h0]; exact h) (by linarith : 1 ≤ |s.im|)
    rw [he] at hi
    refine hi.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul (hp.trans (by norm_num))
      (hm _ (by rw [abs_of_nonneg h0]; exact h1)) (by positivity) (by norm_num)) hg
      (by positivity) (by positivity)
  have hi := norm_chiFE_symmetric_le_of_half_le h (by linarith) (by linarith : 1 ≤ |s.im|)
  rw [he] at hi
  refine hi.trans ?_
  exact mul_le_mul (mul_le_mul (by linarith : 2 * Real.pi ^ (-e) ≤ 2)
    (hm _ (abs_le.mpr ⟨by linarith, by linarith⟩)) (by positivity) (by norm_num)) hg
    (by positivity) (by positivity)

theorem wide_zeta_growth {s : ℂ} (ha : -1 / 2 ≤ s.re) (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 10 * Real.exp 20 * |s.im| ^ 2 := by
  have hz (w : ℂ) (hw : 1 / 2 ≤ w.re) (hw' : |w.im| = |s.im|) :
      ‖riemannZeta w‖ ≤ 5 * |s.im| := by
    have h := RvM.riemannZeta_linear_growth (δ:=1 / 2) (by norm_num) hw
      (by linarith : 1 ≤ |w.im|)
    rw [hw'] at h
    norm_num at h
    linarith
  rcases le_total s.re (1 / 2) with h|h
  · rw [XiPrime.Hardy.zeta_eq_chiFE_mul (abs_pos.mp (by linarith : 0 < |s.im|)), norm_mul]
    exact (mul_le_mul (chi_left_growth ha h ht) (hz (1 - s)
      (by simp; linarith) (by simp)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine (hz s h rfl).trans ?_
  have hp := Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 20)
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg |s.im|)]

end RiemannResearch.Analysis.FZInterval
