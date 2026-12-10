import RiemannResearch.Analysis.PrimeGramSineProfile
import RiemannResearch.Analysis.PrimeGramSixthOrder

/-! # Two-term physical curvature with a uniform quartic moment estimate

The estimates and proof strategy follow `PRIME_ORDINATE_GRAM_CURVATURE.md`, sections 2 and 4. -/
noncomputable section
open Finset MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

private theorem fourth_test {T y E : ℝ} (ht : 1 < T) (hy : y ∈ Icc (0:ℝ) 1)
    (hb : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ v-cdf T v ∧ v-cdf T v ≤ E) :
    |primeEval T (fun x ↦ (x-y)^4)-(∫ v in (0:ℝ)..1,(v-y)^4)| ≤ E*(y^4+(1-y)^4) := by
  let f := fun v : ℝ ↦ (v-y)^4
  let d := fun v : ℝ ↦ 4*(v-y)^3
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hf (t : ℝ) : HasDerivAt f (d t) t := by
    dsimp only [f,d]
    apply ((hasDerivAt_pow 4 (t-y)).comp t ((hasDerivAt_id t).sub_const y)).congr_deriv
    norm_num
  let D := fun v : ℝ ↦ v-cdf T v
  have hI (a b : ℝ) : IntervalIntegrable (fun v ↦ D v*d v) volume a b :=
    ((continuous_id.intervalIntegrable a b).sub ((monotone_cdf ht).intervalIntegrable)).mul_continuousOn hd.continuousOn
  have hE := (hb _ hy).1.trans (hb _ hy).2
  have hfint (a b : ℝ) : (∫ v in a..b,d v) = f b-f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hf v) (hd.intervalIntegrable _ _)
  have hleft : ∀ v ∈ Icc (0:ℝ) y, d v ≤ 0 := by
    intro v hv; dsimp [d]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Odd.pow_nonpos (by decide:Odd 3) (sub_nonpos.mpr hv.2))
  have hright : ∀ v ∈ Icc y 1, 0 ≤ d v := by
    intro v hv; dsimp [d]; exact mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr hv.1) _)
  have h₁ : -E*y^4 ≤ ∫ v in (0:ℝ)..y,D v*d v := by
    calc
      _ = ∫ v in (0:ℝ)..y,E*d v := by rw [intervalIntegral.integral_const_mul,hfint]; dsimp only [f]; ring
      _ ≤ _ := intervalIntegral.integral_mono_on hy.1 ((continuous_const.mul hd).intervalIntegrable _ _) (hI _ _)
        (fun v hv ↦ mul_le_mul_of_nonpos_right (hb v ⟨hv.1,hv.2.trans hy.2⟩).2 (hleft v hv))
  have h₂ : (∫ v in (0:ℝ)..y,D v*d v) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hy.1]
    apply setIntegral_nonpos measurableSet_Ioc
    intro v hv
    exact mul_nonpos_of_nonneg_of_nonpos (hb v ⟨hv.1.le,hv.2.trans hy.2⟩).1 (hleft v ⟨hv.1.le,hv.2⟩)
  have h₃ : 0 ≤ ∫ v in y..1,D v*d v := intervalIntegral.integral_nonneg hy.2 (fun v hv ↦
    mul_nonneg (hb v ⟨hy.1.trans hv.1,hv.2⟩).1 (hright v hv))
  have h₄ : (∫ v in y..1,D v*d v) ≤ E*(1-y)^4 := by
    calc
      _ ≤ ∫ v in y..1,E*d v := intervalIntegral.integral_mono_on hy.2 (hI _ _) ((continuous_const.mul hd).intervalIntegrable _ _)
        (fun v hv ↦ mul_le_mul_of_nonneg_right (hb v ⟨hy.1.trans hv.1,hv.2⟩).2 (hright v hv))
      _ = _ := by rw [intervalIntegral.integral_const_mul,hfint]; simp [f]
  have hm := hb 1 ⟨zero_le_one,le_rfl⟩
  rw [cdf_one ht] at hm
  have hf₁ : 0 ≤ (1-y)^4 := by positivity
  have ha := mul_le_mul_of_nonneg_right hm.1 hf₁
  have hb' := mul_le_mul_of_nonneg_right hm.2 hf₁
  change |primeEval T f - (∫ v in (0:ℝ)..1,f v)| ≤ _
  rw [cdf_test_identity ht f d hd hf]
  change |(moment T 0-1)*(1-y)^4 + ∫ v in (0:ℝ)..1,D v*d v| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 y) (hI y 1)]
  exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg hE (by positivity : 0 ≤ y^4)]⟩

private theorem fourth_unif (y : ℝ) : (∫ x in (0:ℝ)..1,(x-y)^4) = ((1-y)^5+y^5)/5 := by
  have hf (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (x-y)^5/5) ((t-y)^4) t := by
    apply (((hasDerivAt_pow 5 (t-y)).comp t ((hasDerivAt_id t).sub_const y)).div_const 5).congr_deriv
    norm_num
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hf v) ((show Continuous (fun v : ℝ ↦ (v-y)^4) by fun_prop).intervalIntegrable _ _)]
  ring

private theorem fourth_edge_cap {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : y^4+(1-y)^4 ≤ 1 := by
  have H {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : v^4 ≤ v := by
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hv.1 hv.2 (n:=3)) hv.1
    simpa [pow_succ] using h
  linarith [H hy,H (v:=1-y) ⟨by linarith [hy.2],by linarith [hy.1]⟩]
theorem fourthDifference_error {T : ℝ} (ht : 1 < T) :
    |fourthDifference T - 1/15| ≤ (7/5:ℝ)*(2/Real.log T) := by
  let E := 2/Real.log T
  let F := fun y : ℝ ↦ primeEval T (fun x ↦ (x-y)^4)
  let U := fun y : ℝ ↦ ((1-y)^5+y^5)/5
  have hE : 0 ≤ E := div_nonneg (by norm_num) (Real.log_pos ht).le
  have HB (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : |F y-U y| ≤ E*(y^4+(1-y)^4) := by
    simpa [F,U,E,fourth_unif] using fourth_test ht hy (prime_cdf_one_sided ht)
  have hM := (prime_cdf_one_sided ht 1 ⟨zero_le_one,le_rfl⟩).1
  rw [cdf_one ht] at hM
  have hmix : |fourthDifference T-primeEval T U| ≤ E := by
    have he : fourthDifference T = primeEval T F := by
      unfold fourthDifference diffSum F
      simp only [primeEval]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro m _;ring
    rw [he]
    unfold primeEval
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ n ∈ rows T,weight T n*E := by
        apply Finset.sum_le_sum
        intro n hn
        rw [← mul_sub,abs_mul,abs_of_nonneg (row_weight_nonneg ht _)]
        exact mul_le_mul_of_nonneg_left ((HB _ (row_frequency_bounds ht hn)).trans
          ((mul_le_mul_of_nonneg_left (fourth_edge_cap (row_frequency_bounds ht hn)) hE).trans_eq (mul_one _))) (row_weight_nonneg ht _)
      _ ≤ _ := by rw [← Finset.sum_mul]; simpa [moment] using mul_le_mul_of_nonneg_right (sub_nonneg.mp hM) hE
  have hf : Continuous F := by unfold F primeEval; fun_prop
  have hu : Continuous U := by dsimp [U]; fun_prop
  have hder (k : ℕ) (x : ℝ) : HasDerivAt (fun t : ℝ ↦ -(1-t)^(k+1)/(k+1:ℕ)) ((1-x)^k) x := by
    apply ((((hasDerivAt_pow (k+1) (1-x)).comp x
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))).neg).div_const ((k+1:ℕ):ℝ)).congr_deriv
    simp only [Nat.add_one_sub_one, zero_sub, mul_neg, mul_one, neg_neg, Nat.cast_add, Nat.cast_one]
    have hpos : (k:ℝ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring
  have int_reflect (k : ℕ) : (∫ t in (0:ℝ)..1,(1-t)^k) = 1/(k+1:ℕ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hder k v)
      ((show Continuous (fun t : ℝ ↦ (1-t)^k) by fun_prop).intervalIntegrable _ _)]
    simp [div_eq_mul_inv]
  have hU : (∫ y in (0:ℝ)..1,U y)=1/15 := by
    unfold U
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      ((show Continuous (fun y:ℝ ↦ (1-y)^5) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun y:ℝ ↦ y^5) by fun_prop).intervalIntegrable _ _),int_reflect,integral_pow]
    norm_num
  have hF : (∫ y in (0:ℝ)..1,F y) = primeEval T U := by
    unfold F primeEval
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
      ((show Continuous (fun y:ℝ ↦ weight T n*(freq T n-y)^4) by fun_prop).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl
    intro n _
    rw [intervalIntegral.integral_const_mul]
    congr 1
    dsimp only [U]
    rw [← fourth_unif]
    apply intervalIntegral.integral_congr; intro _ _; dsimp; ring
  have h₂ : |primeEval T U-1/15| ≤ E*(2/5) := by
    rw [← hF,← hU,← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hu.intervalIntegrable _ _)]
    apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    calc
      _ ≤ ∫ y in (0:ℝ)..1,E*(y^4+(1-y)^4) := intervalIntegral.integral_mono_on zero_le_one
        ((hf.sub hu).abs.intervalIntegrable _ _) ((show Continuous (fun y:ℝ ↦ E*(y^4+(1-y)^4)) by fun_prop).intervalIntegrable _ _) HB
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
          ((show Continuous (fun y:ℝ ↦ y^4) by fun_prop).intervalIntegrable _ _)
          ((show Continuous (fun y:ℝ ↦ (1-y)^4) by fun_prop).intervalIntegrable _ _),int_reflect,integral_pow]
        norm_num <;> ring
  exact (abs_sub_le _ (primeEval T U) _).trans ((add_le_add hmix h₂).trans_eq (by ring))

theorem two_term_relative_curvature {T g : ℝ} (ht : 1 < T) (hg : g ≠ 0) :
    |rawDet T g/g^2-Real.pi^2/3+(2/45:ℝ)*Real.pi^4*g^2| ≤
      14*Real.pi^2/(3*Real.log T) + 28*Real.pi^4/(15*Real.log T)*g^2 + 2*Real.pi^6/45*g^4 := by
  have hv := variance_one_sided_cdf ht (prime_cdf_one_sided ht)
  have h₄ := abs_le.mp (fourthDifference_error ht)
  have h₆ := sixthCorrection_bounds ht g
  have hp : 0 < g^2 := sq_pos_of_ne_zero hg
  have v₁ := mul_le_mul_of_nonneg_left hv.1 (show 0 ≤ 4*Real.pi^2*g^2 by positivity)
  have v₂ := mul_le_mul_of_nonneg_left hv.2 (show 0 ≤ 4*Real.pi^2*g^2 by positivity)
  have f₁ := mul_le_mul_of_nonneg_left h₄.1 (show 0 ≤ (2/3:ℝ)*Real.pi^4*g^4 by positivity)
  have f₂ := mul_le_mul_of_nonneg_left h₄.2 (show 0 ≤ (2/3:ℝ)*Real.pi^4*g^4 by positivity)
  have hfix : rawDet T g/g^2-Real.pi^2/3+(2/45:ℝ)*Real.pi^4*g^2 =
      (rawDet T g-(Real.pi^2/3)*g^2+(2/45:ℝ)*Real.pi^4*g^4)/g^2 := by field_simp [hg] <;> ring
  rw [hfix,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  rw [rawDet_quartic_exact]
  have hL := Real.log_pos ht
  have hq : 0 ≤ 14*Real.pi^2/(3*Real.log T)*g^2 := by positivity
  have h6p : 0 ≤ 2*Real.pi^6/45*g^6 := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev] at v₁ v₂ f₁ f₂ ⊢
  apply abs_le.mpr
  constructor <;> nlinarith only [v₁,v₂,f₁,f₂,h₆.1,h₆.2,hq,h6p]

private theorem integral_even_polynomial (A B C q : ℝ) :
    (∫ u in (0 : ℝ)..q, A * u^2 + B * u^4 + C * u^6) =
      A * q^3 / 3 + B * q^5 / 5 + C * q^7 / 7 := by
  have h (a : ℝ) (k : ℕ) : IntervalIntegrable (fun u : ℝ ↦ a * u^k) volume 0 q :=
    (show Continuous (fun u : ℝ ↦ a * u^k) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((h A 2).add (h B 4)) (h C 6),
    intervalIntegral.integral_add (h A 2) (h B 4)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num <;> ring

/-- Integrating the quartic term gives the quintic correction to the raw pair mass. -/
theorem integrated_quartic_curvature {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) :
    |rawIntegral T q - Real.pi^2 / 9 * q^3 + 2 * Real.pi^4 / 225 * q^5| ≤
      14 * Real.pi^2 / (9 * Real.log T) * q^3 +
      28 * Real.pi^4 / (75 * Real.log T) * q^5 + 2 * Real.pi^6 / 315 * q^7 := by
  let P := fun u : ℝ ↦ Real.pi^2 / 3 * u^2 + (-(2/45:ℝ) * Real.pi^4) * u^4 + 0 * u^6
  let A := 14 * Real.pi^2 / (3 * Real.log T)
  let B := 28 * Real.pi^4 / (15 * Real.log T)
  let C := 2 * Real.pi^6 / 45
  have hd : Continuous (rawDet T) := by
    unfold rawDet MontgomeryPrimeTrace.primeOnlyKernel MontgomeryPrimeTrace.centeredLogPhase
    fun_prop
  have hp : Continuous P := by dsimp [P]; fun_prop
  have hbound (u : ℝ) : |rawDet T u - P u| ≤ A*u^2+B*u^4+C*u^6 := by
    by_cases hu : u = 0
    · subst u
      simp [rawDet, diagSq, P]
    have H := mul_le_mul_of_nonneg_right (two_term_relative_curvature ht hu) (sq_nonneg u)
    have hm (v : ℝ) : |v| * u^2 = |v * u^2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    rw [hm] at H
    have he : (rawDet T u/u^2-Real.pi^2/3+(2/45:ℝ)*Real.pi^4*u^2)*u^2 = rawDet T u-P u := by
      dsimp [P]
      field_simp [hu]
      <;> ring
    rw [he] at H
    exact H.trans_eq (by dsimp [A,B,C]; ring)
  have hI : (∫ u in (0 : ℝ)..q, rawDet T u-P u) =
      rawIntegral T q - Real.pi^2 / 9 * q^3 + 2 * Real.pi^4 / 225 * q^5 := by
    rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _) (hp.intervalIntegrable _ _)]
    dsimp only [P, rawIntegral]
    rw [integral_even_polynomial]
    ring
  rw [← hI]
  apply (intervalIntegral.abs_integral_le_integral_abs hq).trans
  calc
    _ ≤ ∫ u in (0 : ℝ)..q, A*u^2+B*u^4+C*u^6 :=
      intervalIntegral.integral_mono_on hq ((hd.sub hp).abs.intervalIntegrable _ _)
        ((show Continuous (fun u : ℝ ↦ A*u^2+B*u^4+C*u^6) by fun_prop).intervalIntegrable _ _)
        (fun u _ ↦ hbound u)
    _ = _ := by rw [integral_even_polynomial]; dsimp [A,B,C]; ring

end RiemannResearch.Analysis.PrimeGramCurvature
