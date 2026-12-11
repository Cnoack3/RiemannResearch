import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.EmpiricalPrimeWordFMZ

/-! # Unconditional fixed-rational FMZ laws and their probability normalization -/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

theorem tendsto_rational_ordinate_div {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    Tendsto (fun T : ℝ => ordinateSum T (Real.log ((n:ℝ)/m)) / (T:ℂ)) atTop
      (𝓝 (-(rationalLandauMain n m : ℂ))) := by
  simpa only [centeredRationalOrdinate,rationalFMZMain,if_pos hmn,
    if_neg (ne_of_gt hmn),sub_zero] using
    tendsto_centeredRationalOrdinate_div (n:=n) (m:=m) (by omega) hm

theorem tendsto_rational_ordinate_div_vonMangoldt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    Tendsto (fun T : ℝ => ordinateSum T (Real.log ((n:ℝ)/m)) / (T:ℂ)) atTop
      (𝓝 (-((if m ∣ n then (ArithmeticFunction.vonMangoldt (n/m):ℝ) /
        (2*Real.pi * Real.sqrt ((n:ℝ)/m)) else 0 : ℝ):ℂ))) := by
  simpa only [rationalLandauMain_eq_vonMangoldt_div_sqrt hm hmn] using
    tendsto_rational_ordinate_div hm hmn

/-- Finite rational Fourier synthesis with the complete exact centering and
the complete signed arithmetic main term. This is immediately applicable
to any finite prime-torus trigonometric polynomial after the exact prime
numerator/denominator character identity. -/
theorem tendsto_finite_rational_ordinate_synthesis
    {ι : Type*} (s : Finset ι) (a : ι → ℂ) (n m : ι → ℕ)
    (hn : ∀ i ∈ s, 1 ≤ n i) (hm : ∀ i ∈ s, 1 ≤ m i) :
    Tendsto (fun T : ℝ =>
      (∑ i ∈ s, a i * centeredRationalOrdinate T (n i) (m i)) / (T : ℂ))
      atTop (𝓝 (∑ i ∈ s, a i * rationalFMZMain (n i) (m i))) := by
  have h := tendsto_finsetSum s (fun i hi =>
    (tendsto_centeredRationalOrdinate_div (hn i hi) (hm i hi)).const_mul (a i))
  convert h using 1
  funext T
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- First logarithmic correction for an arbitrary finite rational Fourier polynomial,
with repeated rational ratios and constant terms permitted. -/
theorem log_scaled_finite_rational_synthesis {ι : Type*} (f : Finset ι)
    (a : ι → ℂ) (n m : ι → ℕ) (hn : ∀ i ∈ f, 1 ≤ n i) (hm : ∀ i ∈ f, 1 ≤ m i) :
    Tendsto (fun T : ℝ => (Real.log T:ℂ) *
      ((∑ i ∈ f, a i * centeredRationalOrdinate T (n i) (m i)) / (Ncount 0 T:ℂ))) atTop
      (𝓝 (((2*Real.pi:ℝ):ℂ) * ∑ i ∈ f, a i * rationalFMZMain (n i) (m i))) := by
  have hc := (Complex.continuous_ofReal.tendsto (2*Real.pi)).comp
    Z07EmpiricalFMZ.height_log_div_count
  apply (hc.mul (tendsto_finite_rational_ordinate_synthesis f a n m hn hm)).congr'
  filter_upwards [eventually_count_pos,eventually_gt_atTop (0:ℝ)] with T hN hT
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hn' : (Ncount 0 T:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp only [Function.comp_def]
  push_cast
  field_simp

end RiemannResearch.Analysis.ActualZeroOrdinate
