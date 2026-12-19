import RiemannResearch.Analysis.FMZBandReconstruction
import RiemannResearch.Analysis.FMZBalancedBands
import RiemannResearch.Analysis.SievedPrimeLandau
import RiemannResearch.Analysis.FMZMovingEdgeRemainder
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Sieved improvement for disjoint height bands
Source for the question: FMZ · Haar · Primes, fmz-20261218-15.
Compare S. M. Gonek, A Formula of Landau and Mean Values of ζ(s),
Theorem 1 (integer specialization). Here the proved sieved_landau_band
supplies the log-log gain without assuming a new explicit formula.
-/
noncomputable section
open Zeta23 Filter Finset MeasureTheory
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.FMZBands
open PrimeWordSampling ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate

/-- Sharp-cutoff error, simultaneous in the integer and the cutoff. -/
theorem sieved_spectral_score (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, (H = 0 ∨ 9 ≤ H) →
    Real.log (H+3) ≤ 4 * Real.log X → ∀ n : ℕ, X ≤ n → (n : ℝ) ≤ 3 * X →
    |H * spectralScore H n - H * score n| ≤ C * X * (1 + Real.log (Real.log (3 * X))) := by
  obtain ⟨C,hC,he⟩ := sieved_landau_band
  obtain ⟨U,hU⟩ := eventually_atTop.1 he
  refine ⟨2 * Real.pi * C * 3, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max U 1))] with X hX hL
  intro H hH hT n hn hu
  have h0 : 0 < X := by linarith
  have hn' : 1 < (n:ℝ) := hX.trans_le hn
  have hm : 1 < n := by exact_mod_cast hn'
  have hn0 : 0 < (n:ℝ) := by linarith
  have hlog := Real.log_le_log h0 hn
  have hg : max U 1 ≤ Real.log n := hL.trans hlog
  have hv := Real.log_pos hn'
  have hv1 := (le_max_right U 1).trans hg
  have hv2 := Real.log_le_log hn0 hu
  have hu1 := Real.log_nonneg hv1
  have hu2 := Real.log_nonneg (hv1.trans hv2)
  rcases hH with rfl|hH
  · simp only [zero_mul, sub_self, abs_zero]
    positivity
  have hT0 : 0 < H := by linarith
  have h := hU _ ((le_max_left U 1).trans hg) n (by omega) rfl H hH (by linarith)
  rw [classicalKernel, sub_self, Real.exp_log hn0] at h
  simp only [finitePhaseKernel, if_true, sub_zero] at h
  have hr := (Complex.abs_re_le_norm _).trans h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero] at hr
  have hline : ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 :=
    fun ρ hρ => RH_implies_on_line rh (mem_cutoff.mp hρ).1
  rw [← mul_sub, abs_mul, abs_of_pos hT0, mul_comm H, marked_identity H hline n, score]
  have hpi := Real.pi_pos
  have hh (a b : ℝ) :
      |-(2 * Real.pi) * a / (H * Real.log n) - b / Real.log n| * H =
        2 * Real.pi * |a + b / (2 * Real.pi) * H| / Real.log n := by
    rw [show -(2 * Real.pi) * a / (H * Real.log n) - b / Real.log n =
      -(2 * Real.pi) * (a + b / (2 * Real.pi) * H) / (H * Real.log n) by field_simp; ring,
      abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos (mul_pos hT0 hv)]
    field_simp
  rw [mul_assoc (-(2 * Real.pi)), hh, div_le_iff₀ hv]
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * Real.pi)).trans ?_
  have hnlog := Real.log_le_log hv hv2
  have hc := mul_le_mul hu (add_le_add (le_refl (1:ℝ)) hnlog) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * Real.pi * C * Real.log n by positivity)]

/-- Sharp-cutoff error, simultaneous in the integer and the cutoff. -/
theorem sieved_reading (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, (H = 0 ∨ 9 ≤ H) →
    Real.log (H+3) ≤ 4 * Real.log X → ∀ n : ℕ, X ≤ n → (n : ℝ) ≤ 3 * X →
    |H * reading H n - H * primeBit n| ≤ C * X * (1 + Real.log (Real.log (3 * X))) := by
  obtain ⟨C,hC,h⟩ := sieved_spectral_score rh
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with X hs hx
  intro H hh ht n hn hu
  have hm : 1 < n := by exact_mod_cast hx.trans_le hn
  refine le_trans ?_ (hs H hh ht n hn hu)
  rw [reading, ← mask_bit hm, mask]
  split
  · simp
  · simp

/-- Uniform control of individual centered bands. No averaging in j and
no exclusion of edge bands. The reference polynomial is the full reading. -/
theorem sieved_fluctuation (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : ℝ) (K j : ℕ), 9 ≤ D → j < K →
    Real.log (K * D + 3) ≤ 4 * Real.log X →
    ∀ s : Finset ℕ, (∀ n ∈ s, X ≤ n ∧ (n:ℝ) ≤ 3 * X) →
    (∫ x, ‖wave s (bandRead (fun i => i * D) D j) x -
      wave s (reading (K * D)) x‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      s.card * (C * X * (1 + Real.log (Real.log (3 * X))) / D)^2 := by
  obtain ⟨C,hC,h⟩ := sieved_reading rh
  refine ⟨3 * C,by positivity,?_⟩
  filter_upwards [h] with X hX
  intro D K j hd hj ht s hs
  have h0 : 0 < D := by linarith
  have hK : D ≤ K * D := le_mul_of_one_le_left h0.le
    (by exact_mod_cast (show 1 ≤ K by omega))
  have hKD := h0.trans_le hK
  simp_rw [wave_sub]
  rw [parseval]
  conv_rhs => rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn => ?_

  have he (i : ℕ) (hi : i ≤ K) := hX (i*D) (by
    by_cases hzero : i = 0
    · exact .inl (by simp [hzero])
    · exact .inr (hd.trans (le_mul_of_one_le_left h0.le
        (by exact_mod_cast (show 1 ≤ i by omega))))) ((Real.log_le_log (by positivity)
        (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) h0.le) 3)).trans ht)
        n (hs n hn).1 (hs n hn).2
  let E := C * X * (1 + Real.log (Real.log (3 * X)))
  have hfull : |D * (reading (K*D) n - primeBit n)| ≤ E := by
    have huv := he K le_rfl
    rw [← mul_sub, abs_mul, abs_of_pos hKD] at huv
    rw [abs_mul, abs_of_pos h0]
    exact (mul_le_mul_of_nonneg_right hK (abs_nonneg _)).trans huv
  have hu := he (j+1) hj
  have hl := he j hj.le
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  unfold bandRead
  rw [show ∀ u v : ℝ, u / D - v = (u - v * D) / D by intro u v; field_simp,
    abs_div, abs_of_pos h0]
  apply div_le_div_of_nonneg_right _ h0.le
  push_cast at hu ⊢
  unfold E at hfull
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1,(abs_le.mp hl).2,(abs_le.mp hfull).2],
    by linarith [(abs_le.mp hu).2,(abs_le.mp hl).1,(abs_le.mp hfull).1]⟩
end RiemannResearch.Analysis.FMZBands
