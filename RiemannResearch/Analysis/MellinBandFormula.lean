import RiemannResearch.Analysis.MellinBandDefs
import RiemannResearch.Analysis.MontgomeryResolventGammaCentering
import RiemannResearch.Analysis.MontgomeryResolventPrimeMixture
import RiemannResearch.Analysis.MellinSampleFolding
import RiemannResearch.Analysis.MontgomeryPrimeCrossIntegral
import RiemannResearch.Analysis.MontgomeryResolventGamma
import RiemannResearch.Analysis.MontgomeryResolventGammaMixture
import RiemannResearch.Analysis.MontgomeryResolventHeatEvaluation
import RiemannResearch.Analysis.MontgomeryResolventHeatFamily
import RiemannResearch.Analysis.MontgomeryResolventPrimeTerms
import RiemannResearch.Analysis.MontgomeryResolventWeilTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual resolvent formula in a logarithmic frequency band

We integrate the shifted Gaussian explicit formula over heat time, preserving
both poles, the two von Mangoldt terms and the exact gamma variation.
The real projection uses RH only for the ordinate side of this identity.
-/

noncomputable section
open MeasureTheory Set Complex Zeta23
open scoped ArithmeticFunction
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open MontgomeryResolventHeatFamily MontgomeryResolventHeatEvaluation
open MontgomeryResolventWeilTest MontgomeryResolventPrimeMixture
open MontgomeryResolventGamma MontgomeryResolventGammaMixture
open MontgomeryResolventPrimeTerms MontgomeryResolventGammaCentering
open MontgomeryPrimeCrossIntegral

theorem integrated_cutoff_Weil {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    (∑' ρ : zetaZeroConfig.carrier, fullZeroTerm u t ρ) =
      EF.literatureRHS (cutoffTest u t) := by
  have hp : gammaOf (0:ℂ) = I/2 := by simp [gammaOf, Complex.div_I]; ring
  have hm : gammaOf (1:ℂ) = -I/2 := by simp [gammaOf, Complex.div_I]; ring
  have hp0 := heat_transform_time_integrable u t 0 (by norm_num)
  have hm0 := heat_transform_time_integrable u t 1 (by norm_num)
  have hp1 := integral_heat_transform u t 0 (by norm_num)
  have hm1 := integral_heat_transform u t 1 (by norm_num)
  rw [hp] at hp0 hp1
  rw [hm] at hm0 hm1
  rw [← integral_actual_zero_heat_mixture, setIntegral_congr_fun measurableSet_Ioi
    (fun v hv => heatGaussian_actual_Weil u t hv)]
  let g := fun (k : ℝ → ℂ) => ∫ r : ℝ, paperFT k (r:ℂ) * (EF.gammaBracket r:ℂ)
  let c := 1 / (2*(Real.pi:ℂ))
  let p := fun k => paperFT k (I/2) + paperFT k (-I/2)
  change (∫ v in Ioi (0:ℝ), p (heatGaussian u t v) -
    (∑' n, primeTerm (heatGaussian u t v) n) + c * g (heatGaussian u t v)) =
      p (cutoffTest u t) - (∑' n, primeTerm (cutoffTest u t) n) + c * g (cutoffTest u t)
  have hq := heat_prime_series_integrable hu t
  have hg := (heat_gamma_integrable u t).const_mul c
  have hpm : IntegrableOn (fun v => p (heatGaussian u t v)) (Ioi 0) := hp0.add hm0
  have hd : IntegrableOn (fun v => p (heatGaussian u t v) -
      ∑' n, primeTerm (heatGaussian u t v) n) (Ioi 0) := hpm.sub hq
  dsimp only [p,g] at hpm hd ⊢
  rw [integral_add hd hg, integral_sub hpm hq, integral_add hp0 hm0, hp1, hm1,
    integral_heat_prime_series hu, integral_const_mul, integral_heat_gamma]

def cutoffRotation (u t : ℝ) := Complex.exp (-(I*(u:ℂ)*t))

private theorem cutoffRotation_norm (u t : ℝ) : ‖cutoffRotation u t‖ = 1 := by
  rw [cutoffRotation,Complex.norm_exp]
  simp

private theorem cutoffTest_norm (u t y : ℝ) :
    ‖cutoffTest u t y‖ = Real.exp (-|y-u|) := by
  rw [cutoffTest, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_exp]
  simp

private theorem phase_cutoff_eq (u t y : ℝ) :
    (cutoffRotation u t * cutoffTest u t y).re = Real.exp (-|y-u|) * Real.cos (t*y) := by
  rw [cutoffRotation, cutoffTest, mul_left_comm, ← Complex.exp_add,
    show -(I*(u:ℂ)*t) + -(t:ℂ)*I*((y:ℂ)-u) = ((-(t*y):ℝ):ℂ)*I by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private theorem phase_prime_eq (u t : ℝ) (m : ℕ) :
    (cutoffRotation u t * primeTerm (cutoffTest u t) m).re = primeAt u t m := by
  rw [primeTerm, mul_left_comm, mul_add, Complex.re_ofReal_mul, Complex.add_re,
    phase_cutoff_eq, phase_cutoff_eq, mul_neg, Real.cos_neg,
    show -Real.log m-u = -(Real.log m+u) by ring, abs_neg, primeAt, ray]
  ring

theorem summable_cutoff_primes {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    Summable (primeTerm (cutoffTest u t)) := by
  apply (summable_mangoldtThreeHalves.mul_left (Real.exp u+(Real.exp u)⁻¹)).of_norm_bounded
  intro n
  let a := Λ n / Real.sqrt n
  have ha : 0 ≤ a := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have he : a*(Real.exp (-|Real.log n-u|)+Real.exp (-|-(Real.log n)-u|)) =
      primeWeight (Real.exp u) n + mangoldtThreeHalves n / Real.exp u := by
    apply Complex.ofReal_injective
    simpa only [a, cutoffTest, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero,
      neg_zero, zero_mul, Complex.exp_zero, mul_one, one_mul] using cutoffTest_prime_terms hu 0 n
  change ‖(a:ℂ) * (cutoffTest u t (Real.log n)+cutoffTest u t (-Real.log n))‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha).trans ?_
  rw [cutoffTest_norm, cutoffTest_norm, he]
  linarith only [primeWeight_le_mangoldtThreeHalves (Real.exp_pos u) n,
    show mangoldtThreeHalves n/Real.exp u = (Real.exp u)⁻¹*mangoldtThreeHalves n by ring]

theorem phase_prime_sum {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    HasSum (primeAt u t) (cutoffRotation u t * ∑' m, primeTerm (cutoffTest u t) m).re := by
  have h := ((summable_cutoff_primes hu t).hasSum.mul_left (cutoffRotation u t)).map
    Complex.reCLM Complex.reCLM.continuous
  change HasSum (fun m => (cutoffRotation u t * primeTerm (cutoffTest u t) m).re) _ at h
  simp_rw [phase_prime_eq] at h
  exact h

private theorem phase_zero_eq (rh : RiemannHypothesis) (u t : ℝ) (ρ : NontrivialZero) :
    (cutoffRotation u t * fullZeroTerm u t ρ).re =
      (zeroMult ρ.val : ℝ) * pulse u (ρ.val.im-t) := by
  have hρ : IsNontrivialZero ρ.val := ρ.property
  have hstrip : |(ρ.val-1/2 : ℂ).re| < 1 := by norm_num [RH_implies_on_line rh hρ]
  have hF : fullZeroTerm u t ρ = ((zeroMult ρ.val : ℝ):ℂ) *
      paperFT (cutoffTest u t) (gammaOf ρ.val) := by
    rw [paperFT_cutoffTest u t ρ.val hstrip]
    push_cast <;> rfl
  rw [hF, MellinSampleGaussian.gamma_real rh hρ, cutoff_transform_real, mul_left_comm,
    ← mul_assoc (cutoffRotation u t), cutoffRotation, ← Complex.exp_add,
    show -(I*(u:ℂ)*t) + (u:ℂ)*ρ.val.im*I = ((u*(ρ.val.im-t):ℝ):ℂ)*I by push_cast; ring,
    Complex.re_ofReal_mul, mul_comm (Complex.exp _), Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, pulse]
  ring

theorem phase_zero_sum (rh : RiemannHypothesis) (u t : ℝ) :
    HasSum (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) * pulse u (ρ.val.im-t))
      (cutoffRotation u t * ∑' ρ : zetaZeroConfig.carrier, fullZeroTerm u t ρ).re := by
  have h := ((summable_norm_fullZeroTerm u t).of_norm.hasSum.mul_left (cutoffRotation u t)).map
    Complex.reCLM Complex.reCLM.continuous
  change HasSum (fun ρ : NontrivialZero => (cutoffRotation u t * fullZeroTerm u t ρ).re) _ at h
  simp_rw [phase_zero_eq rh] at h
  exact h

/-- Exact real correction including both poles and the archimedean term. -/
def bandRemainder (u t : ℝ) :=
  (cutoffRotation u t * (paperFT (cutoffTest u t) (I/2) + paperFT (cutoffTest u t) (-I/2))).re +
    (cutoffRotation u t * (1/(2*(Real.pi:ℂ)) * gammaVariation u t)).re +
    Real.exp (-u) * (Real.log (|t|+2) - Real.log t)

theorem band_formula_exact (rh : RiemannHypothesis) {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    traceAt u t - (Real.exp (-u) * Real.log t - ∑' m, primeAt u t m) =
      bandRemainder u t := by
  have hz : traceAt u t =
      (cutoffRotation u t * ∑' ρ : zetaZeroConfig.carrier, fullZeroTerm u t ρ).re :=
    (phase_zero_sum rh u t).tsum_eq
  rw [integrated_cutoff_Weil hu] at hz
  change traceAt u t = (cutoffRotation u t *
    ((paperFT (cutoffTest u t) (I/2) + paperFT (cutoffTest u t) (-I/2)) -
     (∑' n, primeTerm (cutoffTest u t) n) + (1/(2*(Real.pi:ℂ))) *
     ∫ r : ℝ, paperFT (cutoffTest u t) (r:ℂ)*(EF.gammaBracket r:ℂ))).re at hz
  have hp : cutoffRotation u t * Complex.exp (I*(u:ℂ)*t) = 1 := by
    rw [cutoffRotation, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [gamma_term_eq_centered hu, mul_add, mul_sub, mul_add (cutoffRotation u t) (_*_),
      ← mul_assoc (cutoffRotation u t) (Complex.exp _), hp, one_mul,
      Complex.add_re, Complex.sub_re, Complex.add_re _ (_ * (_ * gammaVariation u t)),
      Complex.ofReal_re] at hz
  rw [hz, (phase_prime_sum hu t).tsum_eq, bandRemainder]
  ring

theorem band_remainder_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ u t : ℝ, 0 ≤ u → 1 ≤ t → Real.exp u ≤ t →
      |bandRemainder u t| ≤ C := by
  obtain ⟨J,hJ,hγ⟩ := gammaVariation_uniform_bound
  refine ⟨16 + ‖1/(2*(Real.pi:ℂ))‖ * J + 2, by positivity, ?_⟩
  intro u t hu ht hut
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp : ‖paperFT (cutoffTest u t) (I/2) + paperFT (cutoffTest u t) (-I/2)‖ ≤ 16 := by
    refine (norm_cutoffTest_pole_pair_le hu t).trans ?_
    apply (div_le_iff₀ (by positivity : 0 < 1+t^2)).mpr
    have h : Real.exp (u/2) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hl : |Real.exp (-u) * (Real.log (|t|+2) - Real.log t)| ≤ 2 := by
    rw [abs_of_pos ht0, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ht0 (by linarith)))]
    refine (mul_le_of_le_one_left
      (sub_nonneg.mpr (Real.log_le_log ht0 (by linarith : t ≤ t+2)))
      (Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0))).trans ?_
    rw [← Real.log_div (by positivity) ht0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity : 0 < (t+2)/t)).trans ?_
    have : (t+2)/t ≤ 3 := (div_le_iff₀ ht0).mpr (by linarith)
    linarith
  unfold bandRemainder
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((Complex.abs_re_le_norm _).trans ?_) ((Complex.abs_re_le_norm _).trans ?_))) hl)
  · rw [norm_mul, cutoffRotation_norm, one_mul]
    exact hp
  · rw [norm_mul, cutoffRotation_norm, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hγ u t) (norm_nonneg _)

theorem band_formula (rh : RiemannHypothesis) : BandFormula := by
  obtain ⟨C,hC,h⟩ := band_remainder_bound
  refine ⟨C,hC,fun u t hu ht hut => ⟨(phase_prime_sum hu t).summable, ?_⟩⟩
  rw [band_formula_exact rh hu]
  exact h u t hu ht hut

end RiemannResearch.Analysis.UnitProbe.MellinSampling
