import RiemannResearch.Analysis.HeatDeterminantRate
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.HeatPrimeInversion
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.RunOddLimit
import RiemannResearch.Analysis.RunOddSummable
import RiemannResearch.Analysis.RunPrimeReading
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The only analytic comparison needed by the determinant rate test

Source: HeatPrimeTest.md, section 3 for the signed split. The growth
criterion permits a simpler square estimate. Tilt the full square series
by 1 + b, for any fixed b > 0. Absolute convergence suffices. The prime
tail and odd powers use the uniform bounds of RunPrimeReading and RunOddLimit.
No asymptotic formula for prime squares is required here.
-/

noncomputable section
open Filter
open scoped Topology ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open PrimeRuns

private def squareCost (b : ℝ) (r : ℕ) :=
  (Λ r : ℝ) * Real.exp (-((1+b) * Real.log r))

private theorem summable_squareCost {b : ℝ} (hb : 0 < b) : Summable (squareCost b) := by
  have hs : LSeriesSummable (fun r => (Λ r : ℂ)) ((1+b : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hb])
  refine hs.norm.congr ?_
  intro r
  by_cases hr : r = 0
  · simp [hr,squareCost]
  have hp : 0 < r := Nat.pos_of_ne_zero hr
  rw [squareCost,LSeries.term_of_ne_zero hr,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos hp,Complex.ofReal_re,
    Real.rpow_def_of_pos (by exact_mod_cast hp : 0 < (r:ℝ)),
    Real.exp_neg,div_eq_mul_inv,mul_comm (Real.log (r:ℝ))]

private theorem square_exponent {b n a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hw : (2+b) * a ≤ 8*n) (x : ℝ) :
    -((2*x - n)^2) / a ≤ -((1+b)*x) + (b*n + (n/2 + a/16)) := by
  rw [div_le_iff₀ ha]
  linarith only [sq_nonneg (2*x - n - (1+b)*a/4),
    mul_le_mul_of_nonneg_right hw (mul_nonneg hb.le ha.le)]

private theorem square_sum_bound {b n a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hw : (2+b) * a ≤ 8*n) :
    (∑' r : ℕ, (Λ r : ℝ) * heatWeight n a (2 * Real.log r)) / Real.exp (n/2 + a/16) ≤
      (∑' r : ℕ, squareCost b r) / Real.sqrt (Real.pi * a) * Real.exp (b*n) := by
  let d := (Real.sqrt (Real.pi * a))⁻¹ * (Real.exp (b*n) * Real.exp (n/2 + a/16))
  have he (r : ℕ) : (Λ r : ℝ) * heatWeight n a (2 * Real.log r) ≤ squareCost b r * d := by
    dsimp only [squareCost,d,heatWeight]
    rw [div_eq_mul_inv, mul_assoc (Λ r : ℝ), mul_comm (Real.sqrt _ : ℝ)⁻¹,
      ← mul_assoc (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (square_exponent hb ha hw _))
        (by positivity)) ArithmeticFunction.vonMangoldt_nonneg
  have hs := (summable_squareCost hb).mul_right d
  have ht := hs.of_nonneg_of_le
    (fun r => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (heatWeight_nonneg _ _ _)) he
  rw [div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, mul_assoc, mul_assoc, ← tsum_mul_right]
  exact ht.tsum_le_tsum he hs

/-- The normalized integral on the line 2 minus the pole enters with
a minus sign. This expression still includes the entire zero tail. -/
def contourResidual (k m : ℕ) : ℝ :=
  let n := (m:ℝ) * (k:ℝ)^4
  let a := (m:ℝ) * (k:ℝ)^2
  (Real.exp (n + a/4) - runRight n a) / Real.exp (n/2 + a/16) - 2 * trace k m

def normalizedOmitted (k m : ℕ) : ℝ :=
  let n := (m:ℝ) * (k:ℝ)^4
  let a := (m:ℝ) * (k:ℝ)^2
  heatOmitted n a / Real.exp (n/2 + a/16)

/-- Exact signed residual, including the prime cutoff and all higher powers. -/
theorem residual_split {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    residual k m = contourResidual k m + normalizedOmitted k m := by
  rw [residual,primeReading_heat_split hk hm]
  dsimp only [contourResidual,normalizedOmitted]
  rw [runRight_eq _ (by positivity : 0 < (m:ℝ)*(k:ℝ)^2)]
  ring

theorem omitted_split {k m : ℕ} (hk : 0 < k) :
    let n := (m:ℝ) * (k:ℝ)^4
    let a := (m:ℝ) * (k:ℝ)^2
    normalizedOmitted k m = runPowerError (k^2) n +
      runPrimeTail (k^2) n / runScale (k^2) n +
      (∑' r : ℕ, (Λ r : ℝ) * heatWeight n a (2 * Real.log r)) / Real.exp (n/2 + a/16) := by
  have hw : (m:ℝ)*(k:ℝ)^4 / ((k^2:ℕ):ℝ) = (m:ℝ)*(k:ℝ)^2 := by
    push_cast
    field_simp
  dsimp only [normalizedOmitted,runPowerError,runScale]
  rw [hw]
  ring

/-- The full complement is subexponential, uniformly even if the block
length is unrestricted. This bound does not identify the half correction. -/
theorem normalizedOmitted_bound {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m →
      0 ≤ normalizedOmitted k m ∧ normalizedOmitted k m ≤ 3 * heatScale b k m := by
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_sqrt_atTop.comp (hK.const_mul_atTop Real.pi_pos)
  filter_upwards [eventually_ge_atTop (2:ℕ),hK.eventually_ge_atTop (2+b),
    ht.eventually_ge_atTop (∑' r : ℕ, squareCost b r),
    ht.eventually_ge_atTop (∑' r : ℕ, oddCost r),
    ht.eventually_ge_atTop (∑' r : ℕ, runMajorant r)] with k hk hb' hs ho ht' m hm
  let n := (m:ℝ)*(k:ℝ)^4
  let a := (m:ℝ)*(k:ℝ)^2
  have hk' : 0 < k := by omega
  have hn : 0 < n := by unfold n; positivity
  have ha : 0 < a := by unfold a; positivity
  have hw : n / ((k^2:ℕ):ℝ) = a := by
    unfold n a
    push_cast
    field_simp
  have hd : Real.sqrt (Real.pi * (k:ℝ)^2) ≤ Real.sqrt (Real.pi * a) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hm : (1:ℝ) ≤ m)) Real.pi_pos.le
  have hd' : 0 < Real.sqrt (Real.pi * a) := by positivity
  have hj : 4 ≤ k^2 := by nlinarith
  have he : (2+b)*a ≤ 8*n := by
    linarith only [mul_le_mul_of_nonneg_right hb' ha.le,
      show (k:ℝ)^2 * a = n by unfold a n; ring, hn.le]
  have h₁ := (runPowerError_bound hj hn).2
  have h₂ := (runPrimeTail_bound hj hn).2
  rw [hw] at h₁ h₂
  have hp : runPowerError (k^2) n ≤ 1 :=
    h₁.trans ((div_le_one hd').mpr (ho.trans hd))
  have hp' : runPrimeTail (k^2) n / runScale (k^2) n ≤ 1 := by
    have hu : 1 ≤ runScale (k^2) n := by rw [runScale,hw,Real.one_le_exp_iff]; positivity
    exact (div_le_one (runScale_pos _ _)).mpr
      ((h₂.trans ((div_le_one hd').mpr (ht'.trans hd))).trans hu)
  have hq := (square_sum_bound hb ha he).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hd').mpr (hs.trans hd)))
  constructor
  · exact div_nonneg (tsum_nonneg (fun _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (heatWeight_nonneg _ _ _))) (Real.exp_pos _).le
  · rw [omitted_split hk']
    change runPowerError (k^2) n + runPrimeTail (k^2) n / runScale (k^2) n +
      (∑' r : ℕ, (Λ r : ℝ) * heatWeight n a (2 * Real.log r)) / Real.exp (n/2 + a/16)
      ≤ 3 * Real.exp (b*n)
    linarith only [hp,hp',hq,Real.one_le_exp (mul_nonneg hb.le hn.le)]

/-- One moving-height estimate for the full von Mangoldt integral.
A limit at each fixed slope would not by itself imply this assertion. -/
def ContourRate (M : ℕ → ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 2*M k →
    |contourResidual k m| ≤ heatScale b k m

theorem prime_rate_iff_contour (M : ℕ → ℕ) :
    RateComparison primeReading M ↔ ContourRate M := by
  constructor
  · intro h b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    filter_upwards [h a ha,normalizedOmitted_bound ha,eventually_absorb_scale hab 4,
      eventually_gt_atTop (0:ℕ)] with k ht ho hu hk m hm hM
    have hv : |residual k m| ≤ heatScale a k m := ht m hm hM
    rw [residual_split hk hm] at hv
    obtain ⟨h₁,h₂⟩ := abs_le.mp hv
    obtain ⟨h₃,h₄⟩ := ho m hm
    exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃,h₄,hu m hm])
  · intro h b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    filter_upwards [h a ha,normalizedOmitted_bound ha,eventually_absorb_scale hab 4,
      eventually_gt_atTop (0:ℕ)] with k ht ho hu hk m hm hM
    change |residual k m| ≤ _
    rw [residual_split hk hm]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (ht m hm hM)
    obtain ⟨h₃,h₄⟩ := ho m hm
    exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃,h₄,hu m hm])

/-- Conditional reduction on a schedule specified using k alone. -/
theorem rh_of_contour_rate_and_sign (hc : ContourRate (logHorizon 11))
    (hs : LogPrimeSign 11) : RiemannHypothesis :=
  rh_of_log_prime_sign logHorizon_eleven ((prime_rate_iff_contour _).mpr hc) hs

#print axioms normalizedOmitted_bound
#print axioms prime_rate_iff_contour
#print axioms rh_of_contour_rate_and_sign

end RiemannResearch.Analysis.GaussianPrimePowerTest
