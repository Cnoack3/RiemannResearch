import RiemannResearch.Analysis.LogarithmicPrimePairParityMass
import RiemannResearch.Analysis.LogarithmicPrimePairWheelPeriod
import RiemannResearch.Analysis.PeriodicCenteringBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fixed-wheel preservation of unfolded prime spectral masses

A periodic zero-mean correction is uniformly bounded near additive frequency
zero, independently of the length of the annulus. The proof uses the exact
complete-block factorization, including the value at frequency zero.

Source: user-proposed periodic extension of parity centering. This file proves
an equivalence of arithmetic limits, without proving those limits themselves.
-/

noncomputable section
open Finset Filter MeasureTheory Set AddCircle
open scoped Topology BigOperators ArithmeticFunction

namespace RiemannResearch.Analysis.LogarithmicPrimePairs
open FractionalFejer PeriodicCenteringFactor

private theorem wheel_correction_mean {W : ℕ} (hW : 0 < W) :
    coefficientPrefix (fun n => ((1 - wheelCentering W n : ℝ) : ℂ)) W = 0 := by
  unfold coefficientPrefix
  rw [← Complex.ofReal_sum, sum_one_sub_wheelCentering hW, Complex.ofReal_zero]

private theorem wheel_correction_coefficient_bound (W n : ℕ) :
    ‖((1 - wheelCentering W n : ℝ) : ℂ)‖ ≤ (W : ℝ) + 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hb := abs_wheelCentering_le W n
  have hf := wheelFactor_le W
  have h := abs_sub (1 : ℝ) (wheelCentering W n)
  rw [abs_one] at h
  linarith

/-- Finite bound at every frequency where the period sum has a lower bound. -/
theorem wheel_correction_polynomial_bound {W : ℕ} (hW : 0 < W)
    (a b : ℕ) (x : ℝ)
    (hU : (W : ℝ) / 2 ≤ ‖geometricPolynomial W (fourier 1 (x : Circle₁))‖) :
    ‖polynomial (Finset.Ioc a b) (fun n => 1 - wheelCentering W n) (x : Circle₁)‖ ≤
      10 * (W : ℝ) * ((W : ℝ) + 1) := by
  by_cases hab : a ≤ b
  · let d (n : ℕ) : ℂ := (1 - wheelCentering W n : ℝ)
    let z := fourier 1 (x : Circle₁)
    have hz : ‖z‖ = 1 := Circle.norm_coe _
    have hi : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    have he : polynomial (Finset.Ioc a b) (fun n => 1 - wheelCentering W n)
        (x : Circle₁) =
        periodicCoefficientPolynomial d W (b + 1) z -
          periodicCoefficientPolynomial d W (a + 1) z := by
      unfold polynomial periodicCoefficientPolynomial
      rw [← Finset.sum_Ico_eq_sub (fun n => d (n % W) * z^n) (by omega : a+1 ≤ b+1), hi]
      apply Finset.sum_congr rfl
      intro n _
      change ((1 - wheelCentering W n : ℝ) : ℂ) * fourier (n : ℤ) (x : Circle₁) =
        ((1 - wheelCentering W (n % W) : ℝ) : ℂ) * z^n
      rw [wheelCentering_mod, fourier_nat_pow]
    rw [he]
    exact norm_periodicCoefficientPolynomial_sub_le d hW (a+1) (b+1)
      (by positivity) (fun n _ => wheel_correction_coefficient_bound W n)
      (wheel_correction_mean hW) z hz hU
  · simp only [Finset.Ioc_eq_empty_of_le (by omega : b ≤ a), polynomial,
      Finset.sum_empty, norm_zero]
    positivity

/-- Every fixed wheel has a neighborhood with an annulus-independent bound. -/
theorem wheel_correction_near_zero {W : ℕ} (hW : 0 < W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → ∀ a b : ℕ,
      ‖polynomial (Finset.Ioc a b) (fun n => 1 - wheelCentering W n) (x : Circle₁)‖ ≤
        10 * (W : ℝ) * ((W : ℝ) + 1) := by
  let f (x : ℝ) := ‖geometricPolynomial W (fourier 1 (x : Circle₁))‖
  have hc : Continuous f := by
    apply Continuous.norm
    unfold geometricPolynomial
    exact continuous_finsetSum _ fun j _ =>
      (((fourier (1 : ℤ)).continuous).comp (by fun_prop)).pow j
  have hz : f 0 = (W : ℝ) := by
    simp [f, geometricPolynomial, fourier_eval_zero]
  have hw : (0 : ℝ) < W := by exact_mod_cast hW
  have hmem : {x : ℝ | (W : ℝ) / 2 < f x} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const hc).mem_nhds (by change (W : ℝ)/2 < f 0; rw [hz]; linarith)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨δ, hδ, ?_⟩
  intro x hx a b
  apply wheel_correction_polynomial_bound hW a b x
  exact (hb (by simpa [Metric.mem_ball, Real.dist_eq] using hx)).le

/-- Every fixed positive modulus preserves each fixed unfolded interval mass. -/
theorem wheel_intervalMass_difference_tendsto {A B r : ℝ}
    (hA : 0 < A) (hAB : A < B) (hr : 0 ≤ r) {W : ℕ} (hW : 0 < W) :
    Tendsto (fun X : ℝ => spectralIntervalMassWith A B X r (wheelCentering W) -
      spectralIntervalMass A B X r) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hb⟩ := wheel_correction_near_zero hW
  have hrad : Tendsto (fun X : ℝ => r / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply bounded_centering_mass_difference_tendsto hA hAB hr
    (by positivity : 0 ≤ 10 * (W : ℝ) * ((W : ℝ) + 1)) (fun _ => wheelCentering W)
  filter_upwards [hrad.eventually_lt_const hδ] with X hX
  intro x hx
  exact hb x ((abs_le.mpr hx).trans_lt hX) _ _

theorem wheel_intervalMass_limit_iff {A B r y : ℝ}
    (hA : 0 < A) (hAB : A < B) (hr : 0 ≤ r) {W : ℕ} (hW : 0 < W) :
    Tendsto (fun X => spectralIntervalMassWith A B X r (wheelCentering W)) atTop (𝓝 y) ↔
      Tendsto (fun X => spectralIntervalMass A B X r) atTop (𝓝 y) := by
  have hd := wheel_intervalMass_difference_tendsto hA hAB hr hW
  constructor
  · intro h
    have ht := h.sub hd
    rw [sub_zero] at ht
    convert ht using 1
    ext X
    ring
  · intro h
    have ht := hd.add h
    simpa only [sub_add_cancel, zero_add] using ht

end RiemannResearch.Analysis.LogarithmicPrimePairs
