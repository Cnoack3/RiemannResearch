import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.MarkedFourierTail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A double average for complex frequencies

For the block estimate in HorizontalTransferExceptionalDimension.md (7),
average the interval [-1,V] translated by s in [0,1]. Its coverage is exactly
one on [0,V]. The two boundary differences give quadratic decay in the gap,
so the actual Cauchy row estimate applies even in the presence of ties.
-/

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate BigOperators
namespace RiemannResearch.Analysis.HorizontalGram
open MontgomeryPoisson MontgomeryLocalMass MarkedFourierTail

def wave (z : ℂ) (t : ℝ) := Complex.exp (z * t)

theorem wave_cont (z : ℂ) : Continuous (wave z) := by unfold wave; fun_prop

theorem wave_deriv (z : ℂ) (t : ℝ) : HasDerivAt (wave z) (z * wave z t) t := by
  unfold wave
  simpa [mul_comm] using! (((hasDerivAt_id t).ofReal_comp).const_mul z).cexp

def segment (z : ℂ) (a b : ℝ) := ∫ t in a..b, wave z t

theorem segment_boundary (z : ℂ) (a b : ℝ) :
    z * segment z a b = wave z b - wave z a := by
  rw [segment, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => wave_deriv z t)
    ((continuous_const.mul (wave_cont z)).intervalIntegrable a b)

private theorem segment_bounds (z : ℂ) {a b : ℝ} (ha : -b ≤ a) (hab : a ≤ b) :
    ‖segment z a b‖ ≤ Real.exp (b*|z.re|)*(b-a) ∧
    ‖z‖*‖segment z a b‖ ≤ 2 * Real.exp (b*|z.re|) := by
  have h (t : ℝ) (ht : t ∈ Icc a b) : ‖wave z t‖ ≤ Real.exp (b*|z.re|) := by
    simp only [wave, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |z.re * t| := le_abs_self _
      _ = |t| * |z.re| := by rw [abs_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ha.trans ht.1,ht.2⟩) (abs_nonneg _)
  constructor
  · unfold segment
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := wave z) (C := Real.exp (b * |z.re|))
      (by rw [uIoc_of_le hab]; exact fun t ht => h t ⟨ht.1.le,ht.2⟩)
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
  · rw [← norm_mul, segment_boundary]
    refine (norm_sub_le _ _).trans ?_
    linarith only [h a (left_mem_Icc.mpr hab), h b (right_mem_Icc.mpr hab)]

theorem double_segment_bound (z : ℂ) {V : ℝ} (hV : 1 ≤ V) :
    ‖segment z 0 1 * segment z (-1) V‖ ≤
      (V+2) * cauchyWeight z.im * Real.exp ((V+1)*|z.re|) := by
  obtain ⟨a,b⟩ := segment_bounds z (a:=0) (b:=1) (by norm_num) (by norm_num)
  obtain ⟨c,d⟩ := segment_bounds z (a:=-1) (b:=V) (by linarith) (by linarith)
  have h1 := mul_le_mul a c (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul b d (by positivity) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2)
    (mul_nonneg (norm_nonneg (segment z 0 1)) (norm_nonneg (segment z (-1) V)))
  rw [sq_abs] at h3
  rw [norm_mul, cauchyWeight, add_mul V 1, Real.exp_add]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 4 + z.im^2)).mp
  rw [mul_right_comm ((V+2)*_) _ (4+z.im^2), mul_assoc (V+2) (4 / _),
    div_mul_cancel₀ _ (by positivity : 4 + z.im ^ 2 ≠ 0)]
  linarith only [h1,h2,h3]

variable {ι : Type*}

def signal (s : Finset ι) (z c : ι → ℂ) (t : ℝ) :=
  ∑ i ∈ s, c i * wave (z i) t

theorem signal_cont (s : Finset ι) (z c : ι → ℂ) : Continuous (signal s z c) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (wave_cont (z i)))

private theorem gram_point (s : Finset ι) (z c : ι → ℂ) (x t : ℝ) :
    ((‖signal s z c (t+x)‖^2 : ℝ) : ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j) * wave (z i + conj (z j)) x) *
      wave (z i + conj (z j)) t := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [signal, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.exp_add, mul_assoc (c i * conj (c j)) _ _, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem translate_gram (s : Finset ι) (z c : ι → ℂ) (x V : ℝ) :
    ((∫ t in (-1:ℝ)..V, ‖signal s z c (t+x)‖^2 : ℝ) : ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * segment (z i + conj (z j)) (-1) V *
      wave (z i + conj (z j)) x := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [gram_point]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, segment]
      ring
    · exact fun j _ => (continuous_const.mul (wave_cont _)).intervalIntegrable _ _
  · exact fun i _ => (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (wave_cont _)).intervalIntegrable _ _

/-- Averaging is used only to majorize a nonnegative square. For each
translate the expansion in ordered pairs is an equality. -/
theorem averaged_gram (s : Finset ι) (z c : ι → ℂ) {V : ℝ} (hV : 1 ≤ V) :
    (∫ t in (0:ℝ)..V, ‖signal s z c t‖^2) ≤
    ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) *
      (segment (z i + conj (z j)) 0 1 * segment (z i + conj (z j)) (-1) V)‖ := by
  let f := fun t => ‖signal s z c t‖ ^ 2
  let g := fun x : ℝ => ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) *
    segment (z i + conj (z j)) (-1) V * wave (z i + conj (z j)) x
  have hf : Continuous f := (signal_cont s z c).norm.pow _
  have hg : Continuous g := by unfold g wave; fun_prop
  have hv (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (∫ t in (0:ℝ)..V, f t) ≤ (g x).re := by
    unfold g
    rw [← translate_gram, Complex.ofReal_re]
    change _ ≤ ∫ t in (-1:ℝ)..V, f (t+x)
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith [hx.2]) (by linarith)
      (by linarith [hx.1]) (Filter.Eventually.of_forall fun t => show 0 ≤ f t from sq_nonneg _)
      (hf.intervalIntegrable _ _)
  have ht := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 1)
    intervalIntegrable_const ((Complex.continuous_re.comp hg).intervalIntegrable _ _) hv
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at ht
  have he : (fun x => ((g x).re : ℂ)) = g := by
    funext x
    unfold g
    rw [← translate_gram, Complex.ofReal_re]
  have hh : (∫ x in (0:ℝ)..1, (g x).re) ≤ ‖∫ x in (0:ℝ)..1, g x‖ := by
    conv_rhs => rw [← he, intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  refine (ht.trans hh).trans_eq ?_
  unfold g
  rw [intervalIntegral.integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, segment, segment]
      ring
    · exact fun j _ => (continuous_const.mul (wave_cont _)).intervalIntegrable _ _
  · exact fun i _ => (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (wave_cont _)).intervalIntegrable _ _

theorem block_bessel (s : Finset ι) (z c : ι → ℂ) (d : ι → ℝ) {V R B : ℝ}
    (hV : 1 ≤ V)
    (hz : ∀ i ∈ s, |(z i).re| ≤ d i) (hc : ∀ i ∈ s, ‖c i‖ ≤ B)
    (hr : ∀ i ∈ s, (∑ j ∈ s, cauchyWeight ((z i).im - (z j).im)) ≤ R) :
    (∫ t in (0:ℝ)..V, ‖signal s z c t‖^2) ≤
      (V+2)*R*B^2*(∑ i ∈ s, Real.exp (2*(V+1)*d i)) := by
  let w := fun i => B * Real.exp ((V+1)*d i)
  let K := fun i j => cauchyWeight ((z i).im - (z j).im)
  have hs : (∑ i ∈ s, ∑ j ∈ s, K i j * w i * w j) ≤ R * ∑ i ∈ s, w i ^ 2 := by
    apply symmetric_kernel_quadratic_le_row_bound s w K R
      (fun _ _ _ _ => cauchyWeight_nonneg _) _ hr
    intro i _ j _
    unfold K
    rw [← neg_sub (z j).im (z i).im, cauchyWeight_neg]
  have hw (i : ι) : w i ^ 2 = B^2 * Real.exp (2*(V+1)*d i) := by
    unfold w
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  refine (averaged_gram s z c hV).trans ?_
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (V+2)*(K i j * w i * w j) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have ht := double_segment_bound (z i + conj (z j)) hV
      rw [Complex.add_im, Complex.conj_im, ← sub_eq_add_neg,
        Complex.add_re, Complex.conj_re] at ht
      have he := (abs_add_le (z i).re (z j).re).trans (add_le_add (hz i hi) (hz j hj))
      have hk := cauchyWeight_nonneg ((z i).im - (z j).im)
      have hb := (norm_nonneg _).trans (hc i hi)
      have hp : 0 ≤ V+1 := by linarith
      refine (mul_le_mul (mul_le_mul (hc i hi) (hc j hj) (norm_nonneg _) hb)
        (ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left he hp)) (by positivity)))
          (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_add (V+1), Real.exp_add]
      dsimp only [K,w]; ring
    _ = (V+2) * ∑ i ∈ s, ∑ j ∈ s, K i j * w i * w j := by simp_rw [Finset.mul_sum]
    _ ≤ (V+2) * (R * ∑ i ∈ s, w i ^ 2) := mul_le_mul_of_nonneg_left hs (by linarith)
    _ = _ := by simp_rw [hw]; rw [← Finset.mul_sum]; ring

end RiemannResearch.Analysis.HorizontalGram
