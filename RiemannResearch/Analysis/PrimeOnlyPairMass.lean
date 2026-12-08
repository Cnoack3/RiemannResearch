import RiemannResearch.Analysis.PrimeOnlySineKernel
import RiemannResearch.Analysis.MontgomeryPrimeProbeSincExpansion
import RiemannResearch.RH.PrimeSquarePartialSummation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The integrated two-point determinant of the prime-only kernel

The unit-diagonal determinant has mass `s - primeOnlyHole T s` when the prime
mass is positive. Its finite Fourier expansion retains all ordered prime pairs.
The limiting integral is the sine two-point prediction in Arias de Reyna and
Rodgers, Theorem 2(i), https://arxiv.org/abs/2311.13441. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open RiemannResearch.RH MontgomeryFormFactor MontgomeryPositiveGap ZeroOrdinate

/-- Diagonal-normalized squared prime kernel integrated up to the unfolded width. -/
def primeOnlyHole (T s : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..s, ‖primeOnlyKernel T u‖^2) / ‖primeOnlyKernel T 0‖^2

private theorem primeOnlyKernel_continuous (T : ℝ) : Continuous (primeOnlyKernel T) := by
  unfold primeOnlyKernel centeredLogPhase
  fun_prop

private theorem primeOnlyKernel_norm_le_diagonal {T : ℝ} (hT : 1 < T) (u : ℝ) :
    ‖primeOnlyKernel T u‖ ≤ ‖primeOnlyKernel T 0‖ := by
  have hw (n : ℕ) : 0 ≤ primeSquareWeight n / Real.log T := by
    apply div_nonneg _ (Real.log_pos hT).le
    by_cases hp : n.Prime
    · rw [primeSquareWeight, if_pos hp]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)
    · simp [primeSquareWeight,hp]
  have hzero : primeOnlyKernel T 0 =
      ((∑ n ∈ Finset.range (⌊T⌋₊ + 1), primeSquareWeight n / Real.log T : ℝ) : ℂ) := by
    simp [primeOnlyKernel, centeredLogPhase]
  rw [hzero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun n _ => hw n)]
  unfold primeOnlyKernel
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul, centeredLogPhase, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw n)]

/-- On every fixed width the prime-pair deficit has the integrated sine limit. -/
theorem primeOnlyHole_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => primeOnlyHole T s) atTop (𝓝 (s - sineGapMass s)) := by
  obtain ⟨C,hC,hK⟩ := exists_primeOnlyKernel_sine_bound
  have hm : Tendsto (fun T : ℝ => ‖primeOnlyKernel T 0‖) atTop (𝓝 1) := by
    simpa using (primeOnlyKernel_tendsto 0).norm
  have hlim : Tendsto (fun T : ℝ => ∫ u in (0:ℝ)..s, ‖primeOnlyKernel T u‖^2)
      atTop (𝓝 (s - sineGapMass s)) := by
    apply tendsto_sub_nhds_zero_iff.mp
    apply squeeze_zero_norm' _ ((Real.tendsto_log_atTop.const_div_atTop (s*(C*(1+s)*3))))
    filter_upwards [eventually_gt_atTop (1:ℝ), hm.eventually_lt_const (show (1:ℝ)<2 by norm_num)]
      with T hT hmass
    have hlog := Real.log_pos hT
    have hc : Continuous (fun u : ℝ => Real.sinc (Real.pi*u)^2) := by fun_prop
    have hk : Continuous (fun u : ℝ => ‖primeOnlyKernel T u‖^2) := by
      exact (primeOnlyKernel_continuous T).norm.pow 2
    rw [Real.norm_eq_abs, ← primeSineHoleMass_eq,
      ← intervalIntegral.integral_sub (hk.intervalIntegrable 0 s) (hc.intervalIntegrable 0 s)]
    let E := (C * (1+s) / Real.log T) * 3
    have bound (u : ℝ) (hu : u ∈ Icc 0 s) :
        |‖primeOnlyKernel T u‖^2 - Real.sinc (Real.pi*u)^2| ≤ E := by
      let z : ℂ := (Real.sinc (Real.pi*u) : ℂ)
      have hz : ‖z‖ = |Real.sinc (Real.pi*u)| := by simp [z, Real.norm_eq_abs]
      have hz2 : ‖z‖^2 = Real.sinc (Real.pi*u)^2 := by rw [hz,sq_abs]
      have hsum : ‖primeOnlyKernel T u‖ + ‖z‖ ≤ 3 := by
        rw [hz]
        linarith [primeOnlyKernel_norm_le_diagonal hT u,Real.abs_sinc_le_one (Real.pi*u)]
      have hd : ‖primeOnlyKernel T u-z‖ ≤ C * (1+s)/Real.log T := by
        calc
          _ ≤ _ := hK T hT u
          _ ≤ _ := by rw [abs_of_nonneg hu.1]; gcongr; exact hu.2
      rw [← hz2]
      exact (abs_norm_sq_sub_le _ _).trans (mul_le_mul hd hsum (by positivity) (by positivity))
    calc
      _ ≤ _ := intervalIntegral.abs_integral_le_integral_abs hs
      _ ≤ ∫ _u in (0:ℝ)..s, E :=
        intervalIntegral.integral_mono_on hs ((hk.sub hc).abs.intervalIntegrable 0 s)
          intervalIntegrable_const bound
      _ = _ := by simp [E,smul_eq_mul]; ring
  have hd := hlim.div (hm.pow 2) (by norm_num : (1:ℝ)^2 ≠ 0)
  change Tendsto (fun T : ℝ => (∫ u in (0:ℝ)..s, ‖primeOnlyKernel T u‖^2) /
    ‖primeOnlyKernel T 0‖^2) atTop (𝓝 ((s - sineGapMass s)/(1:ℝ)^2)) at hd
  unfold primeOnlyHole
  rw [one_pow, div_one] at hd
  exact hd

/-- Exact signed mass of all pure-prime pairs. Zero weights omit composite indices.
The term with equal frequencies uses the continuous value of sinc. -/
theorem primeOnlyHole_eq_prime_pairs (T s : ℝ) :
    let I := Finset.range (⌊T⌋₊+1)
    let w := fun n : I => primeSquareWeight n.val / Real.log T
    let f := fun n : I => 2*Real.pi*(Real.log n.val / Real.log T-1/2)
    primeOnlyHole T s =
      (∑ i : I, ∑ j : I, w i * w j * (s * Real.sinc (s*(f i-f j)))) /
        ‖primeOnlyKernel T 0‖^2 := by
  intro I w f
  have hk (u : ℝ) : primeOnlyKernel T u = probeKernel f w u := by
    rw [probeKernel, Finset.sum_coe_sort I (fun n : ℕ =>
      ((primeSquareWeight n / Real.log T : ℝ) : ℂ) *
      phase (2*Real.pi*(Real.log n / Real.log T-1/2)) u)]
    unfold primeOnlyKernel
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    unfold centeredLogPhase phase
    congr 1
    push_cast
    ring
  unfold primeOnlyHole
  congr 1
  simp_rw [hk]
  exact probeKernel_energy_sinc f w s

/-- The centered contribution required at each positive width is strictly negative. -/
theorem sineGapMass_lt_width {s : ℝ} (hs : 0 < s) : sineGapMass s < s := by
  have hp : 0 < ∫ u in (0:ℝ)..s, Real.sinc (Real.pi*u)^2 :=
    intervalIntegral.integral_pos hs (by fun_prop) (fun _ _ => sq_nonneg _)
      ⟨0,⟨le_rfl,hs.le⟩,by simp⟩
  rw [primeSineHoleMass_eq] at hp
  linarith

end RiemannResearch.Analysis.MontgomeryPrimeTrace
