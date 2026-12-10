import RiemannResearch.Analysis.PrimeGramSharp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Curvature-scale approximation of the entire uniform Fourier profile

The estimates and proof strategy follow `PRIME_ORDINATE_GRAM_CURVATURE.md`, sections 2 and 4. -/
noncomputable section
open MeasureTheory Finset Set Filter
open scoped Topology
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

def primeEval (T : ℝ) (f : ℝ → ℝ) : ℝ := ∑ n ∈ rows T,weight T n*f (freq T n)

theorem cdf_test_identity {T : ℝ} (ht : 1 < T) (f d : ℝ → ℝ) (hc : Continuous d)
    (hf : ∀ t, HasDerivAt f (d t) t) :
    primeEval T f - (∫ t in (0:ℝ)..1,f t) = (moment T 0-1)*f 1 +
      ∫ v in (0:ℝ)..1,(v-cdf T v)*d v := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have hprim (t : ℝ) : HasDerivAt (fun v ↦ v*f v) (f t+t*d t) t := by
    apply ((hasDerivAt_id t).mul (hf t)).congr_deriv
    simp [id_eq, mul_comm]
  have hU := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _ ↦ hprim t)
    ((hcf.add (continuous_id.mul hc)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (f:=f) (g:=fun t ↦ t*d t) (hcf.intervalIntegrable _ _) ((continuous_id.mul hc).intervalIntegrable _ _)] at hU
  have hp := cdf_primitive ht f d hc hf
  simp_rw [mul_sub] at hp
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hp
  have hF := ((monotone_cdf ht).intervalIntegrable (μ:=volume) (a:=0) (b:=1)).mul_continuousOn hc.continuousOn
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (f:=fun t ↦ t*d t) (g:=fun t ↦ cdf T t*d t) ((continuous_id.mul hc).intervalIntegrable _ _) hF]
  simp only [moment,primeEval,pow_zero,mul_one]
  linarith

theorem cdf_test_error {T E : ℝ} (ht : 1 < T)
    (H : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ v-cdf T v ∧ v-cdf T v ≤ E)
    (f d : ℝ → ℝ) (hc : Continuous d) (hf : ∀ t, HasDerivAt f (d t) t) :
    |primeEval T f - (∫ t in (0:ℝ)..1,f t)| ≤ E*(|f 1|+(∫ v in (0:ℝ)..1,|d v|)) := by
  have hm := H 1 ⟨zero_le_one,le_rfl⟩
  rw [cdf_one ht] at hm
  have hF := ((monotone_cdf ht).intervalIntegrable (μ:=volume) (a:=0) (b:=1))
  have hD := (continuous_id.intervalIntegrable (μ:=volume) (0:ℝ) 1).sub hF
  have herr : |∫ v in (0:ℝ)..1,(v-cdf T v)*d v| ≤ E*(∫ v in (0:ℝ)..1,|d v|) := by
    rw [← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one (hD.mul_continuousOn hc.continuousOn).abs
      ((continuous_const.mul hc.abs).intervalIntegrable _ _)
    intro v hv
    change |(v-cdf T v)*d v| ≤ E*|d v|
    rw [abs_mul,abs_of_nonneg (H v hv).1]
    exact mul_le_mul_of_nonneg_right (H v hv).2 (abs_nonneg _)
  rw [cdf_test_identity ht f d hc hf]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonpos (by linarith : moment T 0-1≤0),mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) herr

def cosTest (a y x : ℝ) := 1-Real.cos (a*(x-y))
def edgePolynomial (y : ℝ) := y^2/2+(1-y)^2

private theorem abs_distance_integral {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    (∫ v in (0:ℝ)..1,|v-y|) = (y^2+(1-y)^2)/2 := by
  have hc : Continuous (fun v : ℝ ↦ |v-y|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 y) (hc.intervalIntegrable y 1)]
  have h₁ : (∫ v in (0:ℝ)..y,|v-y|) = ∫ v in (0:ℝ)..y,y-v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hy.1] at hv
    change |v-y| = y-v
    rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]
    ring
  have h₂ : (∫ v in y..1,|v-y|) = ∫ v in y..1,v-y := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hy.2] at hv
    exact abs_of_nonneg (sub_nonneg.mpr hv.1)
  rw [h₁,h₂,intervalIntegral.integral_sub (f:=fun _ : ℝ ↦ y) (g:=fun v : ℝ ↦ v) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_sub (f:=fun v : ℝ ↦ v) (g:=fun _ : ℝ ↦ y) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const]
  simp [integral_id,intervalIntegral.integral_const]
  <;> ring

theorem cosTest_error {T E y : ℝ} (ht : 1 < T) (hy : y ∈ Icc (0:ℝ) 1)
    (H : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ v-cdf T v ∧ v-cdf T v ≤ E) (a : ℝ) :
    |primeEval T (cosTest a y) - (∫ x in (0:ℝ)..1,cosTest a y x)| ≤ E*a^2*edgePolynomial y := by
  let d := fun x : ℝ ↦ a*Real.sin (a*(x-y))
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hf (t : ℝ) : HasDerivAt (cosTest a y) (d t) t := by
    unfold cosTest d
    apply ((hasDerivAt_const t (1:ℝ)).sub ((((hasDerivAt_id t).sub_const y).const_mul a).cos)).congr_deriv
    simp [id_eq, mul_comm]
  have h₁ : |cosTest a y 1| ≤ a^2*(1-y)^2/2 := by
    rw [cosTest,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x:=a*(1-y))]
  have h₂ : (∫ t in (0:ℝ)..1,|d t|) ≤ a^2*((y^2+(1-y)^2)/2) := by
    rw [← abs_distance_integral hy,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (hd.abs.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ ↦ a^2*|t-y|) by fun_prop).intervalIntegrable _ _)
    intro v hv
    have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=a*(v-y))) (abs_nonneg a)
    simpa [d,abs_mul,← mul_assoc,← sq,sq_abs] using h
  have hE := (H _ hy).1.trans (H _ hy).2
  exact (cdf_test_error ht H _ _ hd hf).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hE).trans_eq (by unfold edgePolynomial; ring))
private theorem cosTest_symm (a x y : ℝ) : cosTest a x y = cosTest a y x := by
  unfold cosTest
  rw [show a*(y-x)=-(a*(x-y)) by ring, Real.cos_neg]

def mixedCos (T S a : ℝ) := primeEval T (fun y ↦ primeEval S (cosTest a y))

private theorem mixedCos_symm (T S a : ℝ) : mixedCos T S a = mixedCos S T a := by
  unfold mixedCos primeEval
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [cosTest_symm a (freq T j) (freq S i)]
  ring

private theorem mixedCos_self (T g : ℝ) : mixedCos T T (2*Real.pi*g) = rawDet T g := by
  rw [rawDet_eq_cosPair]
  unfold mixedCos primeEval diffSum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [cosTest_symm]
  unfold cosTest; ring

private theorem edgePolynomial_cap {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : edgePolynomial y ≤ 1 := by
  unfold edgePolynomial
  nlinarith only [mul_nonneg hy.1 (sub_nonneg.mpr hy.2),hy.1]

private theorem edgePolynomial_eval (T : ℝ) : primeEval T edgePolynomial =
    3/2 * moment T 2 - 2*moment T 1 + moment T 0 := by
  unfold primeEval edgePolynomial moment
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _; ring

private theorem mixedCos_change {U T S : ℝ} (hu : 1 < U) (ht : 1 < T) (hs : 1 < S) (a : ℝ) :
    |mixedCos U T a-mixedCos U S a| ≤
      ((2/Real.log T+2/Real.log S)*a^2)*primeEval U edgePolynomial := by
  unfold mixedCos
  change |(∑ n ∈ rows U, _) - (∑ n ∈ rows U, _)| ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold primeEval
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  let y := freq U n
  have hy := row_frequency_bounds hu hn
  have hT := cosTest_error ht hy (prime_cdf_one_sided ht) a
  have hS := cosTest_error hs hy (prime_cdf_one_sided hs) a
  have HD := abs_sub_le (primeEval T (cosTest a y)) (∫ x in (0:ℝ)..1,cosTest a y x) (primeEval S (cosTest a y))
  rw [abs_sub_comm (∫ x in (0:ℝ)..1,cosTest a y x)] at HD
  have hh := HD.trans (add_le_add hT hS)
  rw [← mul_sub,abs_mul,abs_of_nonneg (row_weight_nonneg hu _)]
  exact (mul_le_mul_of_nonneg_left hh (row_weight_nonneg hu n)).trans_eq (by ring)

theorem finite_two_cutoff_profile {T S : ℝ} (ht : 1 < T) (hs : 1 < S) (g : ℝ) :
    |rawDet T g-rawDet S g| ≤ (2/Real.log T+2/Real.log S)*(2*Real.pi*g)^2 *
      (primeEval T edgePolynomial + primeEval S edgePolynomial) := by
  let a := 2*Real.pi*g
  rw [← mixedCos_self,← mixedCos_self]
  have H := abs_sub_le (mixedCos T T a) (mixedCos T S a) (mixedCos S S a)
  have h₁ := mixedCos_change ht ht hs a
  have h₂ := mixedCos_change hs ht hs a
  rw [mixedCos_symm S T a] at h₂
  exact H.trans ((add_le_add h₁ h₂).trans_eq (by ring))

open MontgomeryPrimeTrace in
theorem uniform_sine_profile_curvature {T : ℝ} (ht : 1 < T) (g : ℝ) :
    |rawDet T g-(1-Real.sinc (Real.pi*g)^2)| ≤ 12*Real.pi^2/Real.log T*g^2 := by
  have hD : Tendsto (fun S ↦ rawDet S g) atTop (𝓝 (1-Real.sinc (Real.pi*g)^2)) := by
    simpa [rawDet,diagSq,Real.norm_eq_abs,sq_abs] using
      ((primeOnlyKernel_tendsto 0).norm.pow 2).sub ((primeOnlyKernel_tendsto g).norm.pow 2)
  have hm (j : ℕ) : Tendsto (fun S ↦ moment S j) atTop (𝓝 (1/((j:ℝ)+1))) := by
    obtain ⟨B,_,H⟩ := all_moment_rates
    apply tendsto_sub_nhds_zero_iff.mp
    apply squeeze_zero_norm' _ (Real.tendsto_log_atTop.const_div_atTop (2*B))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with S hs
    exact H hs j
  have hE : Tendsto (fun S ↦ primeEval S edgePolynomial) atTop (𝓝 (1/2)) := by
    simp_rw [edgePolynomial_eval]
    convert (((hm 2).const_mul (3/2) |>.sub ((hm 1).const_mul 2)).add (hm 0)) using 1 <;> norm_num
  have he := (prime_cdf_one_sided ht 1 ⟨zero_le_one,le_rfl⟩).1
  rw [cdf_one ht] at he
  have hcap : primeEval T edgePolynomial ≤ 1 := by
    unfold primeEval
    apply le_trans (Finset.sum_le_sum (fun n hn ↦ mul_le_of_le_one_right (row_weight_nonneg ht n)
      (edgePolynomial_cap (row_frequency_bounds ht hn)))) _
    simpa [moment] using sub_nonneg.mp he
  have hR : Tendsto (fun S ↦ (2/Real.log T+2/Real.log S)*(2*Real.pi*g)^2 *
      (primeEval T edgePolynomial + primeEval S edgePolynomial)) atTop
      (𝓝 ((2/Real.log T)*(2*Real.pi*g)^2*(primeEval T edgePolynomial+1/2))) := by
    simpa using (((Real.tendsto_log_atTop.const_div_atTop 2).const_add (2/Real.log T)).mul_const
      ((2*Real.pi*g)^2)).mul (hE.const_add (primeEval T edgePolynomial))
  have hbound := le_of_tendsto_of_tendsto ((hD.const_sub (rawDet T g)).abs) hR
    (show ∀ᶠ S in atTop, _ by filter_upwards [eventually_gt_atTop (1:ℝ)] with S hs; exact finite_two_cutoff_profile ht hs g)
  have hpos : 0 ≤ 2/Real.log T*(2*Real.pi*g)^2 := mul_nonneg (div_nonneg (by norm_num) (Real.log_pos ht).le) (sq_nonneg _)
  exact hbound.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hcap (1/2:ℝ)) hpos).trans_eq (by ring))

end RiemannResearch.Analysis.PrimeGramCurvature
