/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualPrimeTorusFMZInterpolation
import RiemannResearch.Analysis.FourierWeakTail

/-! # Weak Fourier tails for the signed prime-torus FMZ law

The rational Landau band controls arithmetic height and signed frequency at
different scales. Keeping both cutoffs gives a weaker unconditional fixed-test
criterion. The one-weight specialization is the cutoff proposed on Compact Orbit.
-/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Absolute signed log-frequency. Mixed prime exponents can cancel here. -/
def modeFrequency (n m : ℕ) : ℝ := |Real.log n - Real.log m|

theorem modeFrequency_le_height {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    modeFrequency n m ≤ rationalModeWeight n m := by
  have hn' := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hm' := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  rw [modeFrequency, rationalModeWeight, abs_of_nonneg (add_nonneg hn' hm')]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem centered_band {T B : ℝ} (hB : 0 ≤ B) (hL : 0 < Real.log T)
    (hb : ∀ n m : ℕ, 1 ≤ m → m < n → Real.log n ≤ Real.log T / 8 →
      Real.log ((n:ℝ)/m) ≤ horizontalTailDecay T / 2 →
      ‖ordinateSum T (Real.log ((n:ℝ)/m)) / (T:ℂ) + (rationalLandauMain n m:ℂ)‖ ≤
        B*(1/Real.log T + Real.log ((n:ℝ)/m)^2 * horizontalLogRate T))
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hW : rationalModeWeight n m ≤ Real.log T / 8)
    (hU : modeFrequency n m ≤ horizontalTailDecay T / 2) :
    ‖centeredRationalOrdinate T n m / (T:ℂ) - rationalFMZMain n m‖ ≤
      B*(1/Real.log T + (modeFrequency n m)^2 * horizontalLogRate T) := by
  have hn' : (0:ℝ) < n := by positivity
  have hm' : (0:ℝ) < m := by positivity
  have hln := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hlm := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  rw [rationalModeWeight, abs_of_nonneg (add_nonneg hln hlm)] at hW
  rcases lt_trichotomy m n with h | h | h
  · have hf : modeFrequency n m = Real.log ((n:ℝ)/m) := by
      rw [modeFrequency, Real.log_div hn'.ne' hm'.ne', abs_of_nonneg]
      exact sub_nonneg.mpr (Real.log_le_log hm' (by exact_mod_cast h.le))
    rw [hf] at hU ⊢
    simpa [centeredRationalOrdinate, rationalFMZMain, h, Ne.symm h.ne] using
      hb n m hm h (by linarith) hU
  · subst n
    simp [centeredRationalOrdinate, rationalFMZMain, modeFrequency, hm'.ne']
    exact mul_nonneg hB (inv_nonneg.mpr hL.le)
  · have hf : modeFrequency n m = Real.log ((m:ℝ)/n) := by
      rw [modeFrequency, abs_sub_comm, Real.log_div hm'.ne' hn'.ne', abs_of_nonneg]
      exact sub_nonneg.mpr (Real.log_le_log hn' (by exact_mod_cast h.le))
    have hlog : Real.log ((n:ℝ)/m) = -Real.log ((m:ℝ)/n) := by
      rw [Real.log_div hn'.ne' hm'.ne', Real.log_div hm'.ne' hn'.ne']; ring
    have he : centeredRationalOrdinate T n m / (T:ℂ) - rationalFMZMain n m =
        star (ordinateSum T (Real.log ((m:ℝ)/n)) / (T:ℂ) + (rationalLandauMain m n:ℂ)) := by
      simp [centeredRationalOrdinate, rationalFMZMain, not_lt_of_gt h, h, h.ne, hlog, ordinateSum_neg]
    rw [he, norm_star, hf]
    exact hb m n hn h (by linarith) (hf ▸ hU)

theorem eventually_centeredRationalOrdinate_split_weight :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      let L := Real.log T
      let J := L/(16*Real.log L)
      ‖centeredRationalOrdinate T n m / (T:ℂ) - rationalFMZMain n m‖ ≤
        K * (1/L + (if L/8 < rationalModeWeight n m then L else 0) +
          (Real.log L)^2/L * (min (modeFrequency n m) J)^2) := by
  obtain ⟨B,hB,hband⟩ := eventually_rational_ordinate_loglog_band
  obtain ⟨A,hA,hraw⟩ := eventually_centeredRationalOrdinate_fractional
  let K := max B (256*A)
  have hBK : B ≤ K := le_max_left B (256*A)
  have hAK : 256*A ≤ K := le_max_right B (256*A)
  have hK : 0 < K := hB.trans_le hBK
  refine ⟨K,hK,?_⟩
  filter_upwards [hband,hraw,Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hb ha hL1
  intro n m hn hm
  dsimp only
  let L := Real.log T
  let J := L/(16*Real.log L)
  let u := modeFrequency n m
  let z := centeredRationalOrdinate T n m / (T:ℂ) - rationalFMZMain n m
  change ‖z‖ ≤ K*(1/L + (if L/8 < rationalModeWeight n m then L else 0) +
    (Real.log L)^2/L * (min u J)^2)
  have hl : 0 < Real.log L := Real.log_pos hL1
  have hL : 0 < L := zero_lt_one.trans hL1
  have hr : ‖z‖ ≤ A*L := by
    simpa [z, L, fmzWienerRate, Real.rpow_neg_one] using ha 0 (by norm_num) (by norm_num) n m hn hm
  have hq := div_nonneg (sq_nonneg (Real.log L)) hL.le
  have hbase := one_div_nonneg.mpr hL.le
  by_cases hh : L/8 < rationalModeWeight n m
  · rw [if_pos hh]
    apply hr.trans
    nlinarith only [mul_nonneg hK.le hbase,
      mul_nonneg hK.le (mul_nonneg hq (sq_nonneg (min u J))),
      mul_le_mul_of_nonneg_right hAK hL.le, mul_nonneg hA.le hL.le]
  rw [if_neg hh, add_zero]
  by_cases hu : u ≤ J
  · rw [min_eq_left hu]
    have hu' : modeFrequency n m ≤ horizontalTailDecay T / 2 := by
      have he : horizontalTailDecay T / 2 = J := by dsimp [horizontalTailDecay, J, L]; ring
      rw [he]
      exact hu
    have hv := centered_band hB.le hL hb hn hm (le_of_not_gt hh) hu'
    change ‖z‖ ≤ B*(1/L + u^2*((Real.log L)^2/L)) at hv
    rw [mul_comm (u^2)] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hBK (add_nonneg hbase (mul_nonneg hq (sq_nonneg u))))
  · rw [min_eq_right (le_of_not_ge hu)]
    have he : (Real.log L)^2/L * J^2 = L/256 := by dsimp [J]; field_simp <;> ring
    rw [he]
    exact hr.trans (by nlinarith only [mul_nonneg hK.le hbase, mul_le_mul_of_nonneg_right hAK hL.le])

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.ActualPrimeTorusFMZ
open ActualZeroOrdinate PrimePhaseTorus PrimeTorusHaar RiemannResearch.Fourier

/-- The height tail needs one power. The extra logarithm is paid only on the
absolute signed log-frequency, where different prime coordinates can cancel. -/
theorem tendsto_centered_fourierSeries_div_poisson_of_split_tail {ι : Type*}
    (P : Finset ℕ) (a : ι → ℂ) (k : ι → ℕ → ℤ) (hP : ∀ p ∈ P, p.Prime)
    (ha : Summable (fun i => ‖a i‖))
    (hh : Tendsto (fun x : ℝ => x * modeTail a (fun i => primeModeWeight P (k i)) x) atTop (𝓝 0))
    (hu : Tendsto (fun x : ℝ => x * Real.log (2*x) * modeTail a
      (fun i => modeFrequency (primeNumerator P (k i)) (primeDenominator P (k i))) x) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ =>
      (sampleFunctional P T (fourierSeries a (fun i => fun p : P => k i p)) -
        (Ncount 0 T : ℂ) * haarIntegral (fourierSeries a (fun i => fun p : P => k i p))) / (T:ℂ))
      atTop (𝓝 (haarIntegral (fourierSeries a (fun i => fun p : P => k i p) * primeDensity P))) := by
  let n := fun i => primeNumerator P (k i)
  let m := fun i => primeDenominator P (k i)
  let w := fun i => primeModeWeight P (k i)
  let u := fun i => modeFrequency (n i) (m i)
  let M := ∑' i, ‖a i‖
  have hn (i : ι) : 1 ≤ n i := primeProduct_pos _ _ hP
  have hm (i : ι) : 1 ≤ m i := primeProduct_pos _ _ hP
  have hu0 (i : ι) : 0 ≤ u i := abs_nonneg _
  have hc := (capped_second_log_tail_tendsto a u ha hu0 hu).comp Real.tendsto_log_atTop
  have h8 := hh.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<8))
  have hhi : Tendsto (fun T : ℝ => Real.log T * modeTail a w (Real.log T/8)) atTop (𝓝 0) := by
    convert h8.const_mul 8 using 1 <;> first | ext T; dsimp [Function.comp_def]; ring | ring
  have hlow : Tendsto (fun T : ℝ => (1/Real.log T)*M) atTop (𝓝 0) := by
    simpa [one_div] using ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const M)
  obtain ⟨K,hK,hmode⟩ := eventually_centeredRationalOrdinate_split_weight
  have hhlim := ((hlow.add hhi).add hc).const_mul K
  simp only [add_zero,mul_zero] at hhlim
  apply tendsto_sub_nhds_zero_iff.1
  apply squeeze_zero_norm' _ hhlim
  filter_upwards [hmode,Real.tendsto_log_atTop.eventually_gt_atTop 1] with T ht hL1
  let L := Real.log T
  let J := L/(16*Real.log L)
  let q := (Real.log L)^2/L
  let b := fun i => rationalFMZMain (n i) (m i)
  let z := fun i => centeredRationalOrdinate T (n i) (m i)/(T:ℂ)
  let weight := fun i => 1/L + (if L/8 < w i then L else 0) + q*(min (u i) J)^2
  have hL : 0 < L := zero_lt_one.trans hL1
  have hJ : 0 ≤ J := div_nonneg hL.le (mul_nonneg (by norm_num) (Real.log_nonneg hL1.le))
  have hb : Summable (fun i => a i * b i) := by
    apply (ha.mul_right (1/(Real.pi*Real.exp 1))).of_norm_bounded
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (rationalFMZMain_norm_le_exp_constant (hn i) (hm i)) (norm_nonneg _)
  let tail := fun i => if L/8 < w i then ‖a i‖ else 0
  have hs₀ := ha.mul_left (1/L)
  have hs₁ := (modeTail_summable ha w (L/8)).mul_left L
  have hs₂ := (capped_second_summable ha hu0 hJ).mul_left q
  have he (i : ι) : ‖a i‖ * weight i = 1/L*‖a i‖ + L*tail i + q*(‖a i‖*(min (u i) J)^2) := by
    dsimp [weight,tail]; split_ifs <;> ring
  have hw : Summable (fun i => ‖a i‖ * weight i) := by
    exact ((hs₀.add hs₁).add hs₂).congr fun i => (he i).symm
  have hsum : weightedFourierMass a weight =
      (1/L)*M + L*modeTail a w (L/8) + q*(∑' i, ‖a i‖*(min (u i) J)^2) := by
    simp only [weightedFourierMass, he]
    rw [Summable.tsum_add (hs₀.add hs₁) hs₂, Summable.tsum_add hs₀ hs₁]
    simp only [tsum_mul_left, M, modeTail]
  rw [fourierSeries_remainder_eq_rationalPairing P a k hP ha]
  have hmode_i (i : ι) : ‖z i - b i‖ ≤ K * weight i := by
    exact ht (n i) (m i) (hn i) (hm i)
  have h := (weightedFourierPairing_remainder_bound_of_limit_summable a z b weight K 1 hb hw
    (fun i => by simpa only [div_one] using hmode_i i)).2
  rw [div_one,hsum] at h
  exact h

/-- The stated Compact Orbit criterion, with an absolutely summable Fourier
series and no logarithmic Wiener-moment assumption. -/
theorem tendsto_centered_fourierSeries_div_poisson_of_log_tail {ι : Type*}
    (P : Finset ℕ) (a : ι → ℂ) (k : ι → ℕ → ℤ) (hP : ∀ p ∈ P, p.Prime)
    (ha : Summable (fun i => ‖a i‖))
    (ht : Tendsto (fun x : ℝ => x * Real.log (2*x) *
      modeTail a (fun i => primeModeWeight P (k i)) x) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ =>
      (sampleFunctional P T (fourierSeries a (fun i => fun p : P => k i p)) -
        (Ncount 0 T : ℂ) * haarIntegral (fourierSeries a (fun i => fun p : P => k i p))) / (T:ℂ))
      atTop (𝓝 (haarIntegral (fourierSeries a (fun i => fun p : P => k i p) * primeDensity P))) := by
  apply tendsto_centered_fourierSeries_div_poisson_of_split_tail P a k hP ha
  · apply squeeze_zero' _ _ ht
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      exact mul_nonneg hx (modeTail_nonneg _ _ _)
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx0 := (Real.exp_pos 1).trans_le hx
      have hl : 1 ≤ Real.log (2*x) := by
        rw [← Real.log_exp 1]; apply Real.log_le_log (Real.exp_pos _) (by linarith)
      exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hx0.le (sub_nonneg.mpr hl)] :
        x ≤ x*Real.log (2*x)) (modeTail_nonneg _ _ _)
  · apply squeeze_zero' _ _ ht
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact mul_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (modeTail_nonneg _ _ _)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact mul_le_mul_of_nonneg_left (modeTail_mono_weight ha (fun i =>
        modeFrequency_le_height (primeProduct_pos _ _ hP) (primeProduct_pos _ _ hP)) x)
        (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))

end RiemannResearch.Analysis.ActualPrimeTorusFMZ
