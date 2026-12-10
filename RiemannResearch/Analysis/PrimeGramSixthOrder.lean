import RiemannResearch.Analysis.PrimeGramSharp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Signed sixth-order remainder for the finite prime pair determinant

The estimates and proof strategy follow `PRIME_ORDINATE_GRAM_CURVATURE.md`, sections 2 and 4. -/
noncomputable section
open MeasureTheory Finset
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

def cosSix (x : ℝ) := 1-Real.cos x-x^2/2+x^4/24
private def sinFive (x : ℝ) := Real.sin x-x+x^3/6

private theorem sinFive_deriv (x : ℝ) : HasDerivAt sinFive (cosLoss x) x := by
  unfold sinFive cosLoss
  apply (((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv
  norm_num
  <;> ring

private theorem cosSix_deriv (x : ℝ) : HasDerivAt cosSix (sinFive x) x := by
  unfold cosSix sinFive
  apply (((((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_cos x)).sub
    ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24))).congr_deriv
  norm_num
  <;> ring

private theorem primitive_power_bounds (F f : ℝ → ℝ) (hf : Continuous f)
    (hF : ∀ x, HasDerivAt F (f x) x) (h0 : F 0=0) (d : ℕ) (A : ℝ)
    (hb : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ A*x^d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ F t ∧ F t ≤ A*t^(d+1)/(d+1:ℕ) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun x _ ↦ hF x) (hf.intervalIntegrable _ _)
  rw [h0,sub_zero] at he
  rw [← he]
  constructor
  · exact intervalIntegral.integral_nonneg ht (fun x hx ↦ (hb x hx.1).1)
  · calc
      _ ≤ ∫ x in (0:ℝ)..t,A*x^d := intervalIntegral.integral_mono_on ht
        (hf.intervalIntegrable _ _) ((show Continuous (fun x : ℝ ↦ A*x^d) by fun_prop).intervalIntegrable _ _)
        (fun x hx ↦ (hb x hx.1).2)
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_pow]; simp; ring

theorem cosSix_bounds (x : ℝ) : 0 ≤ cosSix x ∧ cosSix x ≤ x^6/720 := by
  have hs (t : ℝ) (ht : 0 ≤ t) : 0 ≤ sinFive t ∧ sinFive t ≤ (1/120:ℝ)*t^5 := by
    have h := primitive_power_bounds sinFive cosLoss (by unfold cosLoss; fun_prop) sinFive_deriv
      (by simp [sinFive]) 4 (1/24) (fun y _ ↦ ⟨(cosLoss_bounds y).1,(cosLoss_bounds y).2.trans_eq (by ring)⟩) ht
    exact ⟨h.1,h.2.trans_eq (by norm_num; ring)⟩
  have h := primitive_power_bounds cosSix sinFive (by unfold sinFive; fun_prop) cosSix_deriv
    (by simp [cosSix]) 5 (1/120) hs (abs_nonneg x)
  have he : cosSix |x| = cosSix x := by rcases le_total 0 x with hx|hx <;> simp [cosSix,abs_of_nonneg,abs_of_nonpos,hx] <;> ring
  rw [he] at h
  exact ⟨h.1,h.2.trans_eq (by rw [show |x|^6 = (|x|^2)^3 by ring,sq_abs]; norm_num; ring)⟩

def fourthDifference (T : ℝ) := diffSum (rows T) (weight T) (freq T) (·^4)
def sixthCorrection (T g : ℝ) := diffSum (rows T) (weight T) (freq T) (fun z ↦ cosSix (2*Real.pi*g*z))

theorem rawDet_quartic_exact (T g : ℝ) :
    rawDet T g = 4*Real.pi^2*g^2*varianceMass (rows T) (weight T) (freq T) -
      (2/3:ℝ)*Real.pi^4*g^4*fourthDifference T + sixthCorrection T g := by
  rw [rawDet_eq_cosPair]
  unfold varianceMass fourthDifference sixthCorrection diffSum cosSix
  simp_rw [div_eq_mul_inv,Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem sixthCorrection_bounds {T : ℝ} (ht : 1 < T) (g : ℝ) :
    0 ≤ sixthCorrection T g ∧ sixthCorrection T g ≤ (2/45:ℝ)*Real.pi^6*g^6 := by
  let K := (2*Real.pi*g)^6/720
  have hn : 0 ≤ K := by dsimp [K]; positivity
  have hterm (i j : ℕ) := cosSix_bounds (2*Real.pi*g*(freq T i-freq T j))
  have hw (i : ℕ) (j : ℕ) := mul_nonneg (row_weight_nonneg ht i) (row_weight_nonneg ht j)
  have he : sixthCorrection T g ≤ K*(2*varianceMass (rows T) (weight T) (freq T)) := by
    unfold sixthCorrection varianceMass diffSum
    rw [show 2*((∑ i ∈ rows T, ∑ j ∈ rows T, weight T i*weight T j*(freq T i-freq T j)^2)/2) =
      ∑ i ∈ rows T, ∑ j ∈ rows T, weight T i*weight T j*(freq T i-freq T j)^2 by ring]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    let z := freq T i-freq T j
    have hz : |z| ≤ 1 := abs_le.mpr ⟨by dsimp [z]; linarith [(row_frequency_bounds ht hi).1,(row_frequency_bounds ht hj).2],
      by dsimp [z]; linarith [(row_frequency_bounds ht hi).2,(row_frequency_bounds ht hj).1]⟩
    have hpow : z^6 ≤ z^2 := by
      have hb := pow_le_one₀ (abs_nonneg z) hz (n:=4)
      have h4 : |z|^4 = z^4 := by rw [show |z|^4=(|z|^2)^2 by ring,sq_abs]; ring
      rw [h4] at hb
      nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hb)]
    have hh := mul_le_mul_of_nonneg_left hpow hn
    have hx : cosSix (2*Real.pi*g*z) ≤ K*z^2 := (hterm i j).2.trans ((by dsimp [K,z];ring : _ = K*z^6).le.trans hh)
    exact (mul_le_mul_of_nonneg_left hx (hw i j)).trans_eq (by dsimp [z]; ring)
  have hm := (prime_cdf_one_sided ht 1 ⟨zero_le_one,le_rfl⟩).1
  rw [cdf_one ht] at hm
  have hv := variance_cap (s:=rows T) (w:=weight T) (x:=freq T) (fun i _ ↦ row_weight_nonneg ht i)
    (fun _ hi ↦ row_frequency_bounds ht hi) (by simpa [moment] using sub_nonneg.mp hm)
  constructor
  · unfold sixthCorrection diffSum
    exact Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ mul_nonneg (hw i j) (hterm i j).1))
  exact he.trans ((mul_le_mul_of_nonneg_left (by linarith : 2*varianceMass (rows T) (weight T) (freq T) ≤ 1/2) hn).trans_eq
    (by dsimp [K];ring))
end RiemannResearch.Analysis.PrimeGramCurvature
