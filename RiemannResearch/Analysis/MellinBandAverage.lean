import RiemannResearch.Analysis.MellinBandIntegrals
import RiemannResearch.Analysis.MellinBandPrimes
import RiemannResearch.Analysis.MellinBandTruncate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.MellinBandDefs
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Averaging the truncated formula on a frequency interval -/

noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight

open Real
def weightedTrace (h : ℝ → ℝ) (L t : ℝ) :=
  ∫ b in (0:ℝ)..1, h b * traceAt (b*L) t

private theorem computed_main (h : ℝ → ℝ) (hc : Continuous h) (L t : ℝ) :
    (∫ b in (0:ℝ)..1, h b * (exp (-(b*L)) * log t -
      ∑ m ∈ Finset.range (cutoff L + 1), primeAt (b*L) t m)) =
      frequencyMain h L * log t - realSum L (frequencyWeight h L) t := by
  let S := Finset.range (cutoff L + 1)
  let f := fun (m : ℕ) (b : ℝ) => h b * primeAt (b*L) t m
  have hf (m : ℕ) : Continuous (f m) := by unfold f primeAt ray; fun_prop
  have hs : Continuous (fun b => ∑ m ∈ S, f m b) :=
    continuous_finsetSum _ (fun m _ => hf m)
  simp only [mul_sub, Finset.mul_sum]
  rw [intervalIntegral.integral_sub (by
    apply Continuous.intervalIntegrable; fun_prop) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun m _ => (hf m).intervalIntegrable _ _)]
  congr 1
  · simp only [← mul_assoc, intervalIntegral.integral_mul_const, frequencyMain]
  · unfold realSum
    refine Finset.sum_congr rfl fun m hm => ?_
    change (∫ b in (0:ℝ)..1, h b * primeAt (b*L) t m) = _
    have he (b : ℝ) : h b * primeAt (b*L) t m =
        vmWeight m * (h b * ray (b*L) (log m)) * cos (t * log m) := by
      unfold primeAt vmWeight
      ring
    simp only [he, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      frequencyWeight]

theorem averaged_short {C : ℝ} (hp : 0 < C)
    (hs : ∀ L u t : ℝ, 1 ≤ L → 0 ≤ u → u ≤ L → exp L ≤ t →
      |traceAt u t - (exp (-u) * log t -
        ∑ m ∈ Finset.range (cutoff L + 1), primeAt u t m)| ≤ C)
    {h : ℝ → ℝ} {A L t : ℝ} (hc : Continuous h) (ha : 1 ≤ A)
    (hh : ∀ b ∈ Icc (0:ℝ) 1, |h b - 1| ≤ A*b)
    (hl : 1 ≤ L) (ht : exp L ≤ t)
    (hi : IntervalIntegrable (fun b => h b * traceAt (b*L) t) volume 0 1) :
    |weightedTrace h L t - log t / L + realSum L (frequencyWeight h L) t| ≤
      (A+1)*C + (A+1)*(log t/L^2) := by
  have hl' : 0 < L := by linarith
  have ht' := log_nonneg ((one_le_exp_iff.mpr hl'.le).trans ht)
  let f := fun b : ℝ => exp (-(b*L)) * log t -
    ∑ m ∈ Finset.range (cutoff L+1), primeAt (b*L) t m
  have hf : Continuous f := by unfold f primeAt ray; fun_prop
  have he : |weightedTrace h L t - (frequencyMain h L * log t -
      realSum L (frequencyWeight h L) t)| ≤ (A+1)*C := by
    have hj : IntervalIntegrable (fun b => h b * f b) volume 0 1 :=
      (hc.mul hf).intervalIntegrable _ _
    rw [← computed_main h hc, weightedTrace]
    change |(∫ b in (0:ℝ)..1, h b * traceAt (b*L) t) - ∫ b in (0:ℝ)..1, h b * f b| ≤ _
    rw [← intervalIntegral.integral_sub hi hj,
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine (intervalIntegral.integral_mono_on zero_le_one
      (hi.sub hj).norm
      (intervalIntegrable_const (c := (A+1)*C)) ?_).trans_eq ?_
    · intro b hb
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul (band_hat_bound ha hh hb)
        (hs L (b*L) t hl (mul_nonneg hb.1 hl'.le) (mul_le_of_le_one_left hl'.le hb.2) ht)
        (abs_nonneg _) (by linarith)
    · simp
  have hm := mul_le_mul_of_nonneg_right (main_bound hl' hc ha hh) ht'
  rw [← abs_of_nonneg ht', ← abs_mul, abs_of_nonneg ht',
    show (A+1)/L^2 * log t = (A+1)*(log t/L^2) by ring,
    show (frequencyMain h L - 1 / L) * log t = frequencyMain h L * log t - log t / L by ring] at hm
  rw [abs_le] at he hm ⊢
  constructor <;> linarith

end RiemannResearch.Analysis.UnitProbe.MellinSampling
