import RiemannResearch.Analysis.SelbergFourthProvider

/-!
# The actual Selberg fourth residual with logarithmic loss

Backlund's bound for the right-continuous zero-count discrepancy, integrated
over the same interval as Goldston's Theorem 8 (10.5), supplies the logarithmic
fourth moment. The finite-band Dirichlet mean value separately controls the
prime polynomial. This proves a bound for the signed residual itself without
a published moment or zero-density premise. The logarithmic loss remains.

Reference for the sharp comparison target: Goldston, *Notes on pair correlation
of zeros and prime numbers*, Theorem 8 (10.5), https://arxiv.org/pdf/math/0412313 .
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap

open ActualZeroDiscrepancy MicroscopicSelbergPrimeTrace
open RiemannResearch.HighMomentTransfer

/-- The exact signed remainder of the square-root-cutoff prime polynomial
has fourth moment O(T (log T)^4) with no external analytic premise. -/
theorem unshiftedSelbergFourthMoment_logLoss :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ T : ℝ in atTop,
      evenMoment (fun t => discrepancy t - polynomial (primeCutoff (Real.sqrt (2*T))) t)
        2 0 (2*T) ≤ V * T * (Real.log T)^4 := by
  obtain ⟨C,hC,hD⟩ := exists_abs_discrepancy_le_log
  let k := Real.log 4 + 4
  let b := (1 + k) / Real.log (3/2)
  have hk : 0 ≤ k := by
    dsimp [k]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have ha : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hb : 0 ≤ b := div_nonneg (by linarith only [hk]) ha.le
  refine ⟨8 * (2*(3*C)^4 + 212*b^2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL
  let L := Real.log T
  let X := 2*T
  let y := Real.sqrt X
  let P := polynomial (primeCutoff y)
  have hT0 : 0 < T := by linarith only [hT]
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hxy : (3/2 : ℝ) ≤ y := (Real.le_sqrt (by norm_num) hX).mpr (by dsimp [X]; linarith)
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/2) hxy
  have hyT : y ≤ T := (Real.sqrt_le_iff).mpr ⟨hT0.le, by
    dsimp [X]
    nlinarith only [mul_nonneg hT0.le (show 0 ≤ T-2 by linarith only [hT])]⟩
  have hp0 : primeCutoff (3/2) = ∅ := by
    classical
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hmem
    have hprime := (Finset.mem_filter.mp hmem).2
    have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).2
    have hfloor : ⌊(3/2:ℝ)⌋₊ = 1 := by norm_num
    rw [hfloor] at hle
    exact (not_lt_of_ge hprime.two_le) (Nat.lt_succ_of_le hle)
  have hempty (t : ℝ) : polynomial ∅ t = 0 := by simp [polynomial]
  have hband := selberg_prime_band_fourth (X := X) (x := 3/2) (y := y)
    hX (by norm_num) hxy (Real.sq_sqrt hX).le
  have hratio : (Real.log y+k)/Real.log (3/2) ≤ b*L := by
    dsimp only [b]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ ha.le
    have hylog := Real.log_le_log hy0 hyT
    nlinarith only [hylog, mul_nonneg hk (sub_nonneg.mpr hL1)]
  have hratio0 : 0 ≤ (Real.log y+k)/Real.log (3/2) :=
    div_nonneg (add_nonneg (Real.log_nonneg (le_trans (by norm_num) hxy)) hk) ha.le
  have hratio2 := pow_le_pow_left₀ hratio0 hratio 2
  have hLpow : L^2 ≤ L^4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hPmoment : evenMoment P 2 0 X ≤ 212*b^2*T*L^4 := calc
    _ ≤ 106*X*((Real.log y+k)/Real.log (3/2))^2 := by
      simpa only [hp0, hempty, sub_zero, P, k] using hband
    _ ≤ 106*X*(b*L)^2 := mul_le_mul_of_nonneg_left hratio2 (by positivity)
    _ = 212*b^2*T*L^2 := by dsimp [X]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLpow (by positivity)
  have hiD : IntervalIntegrable (fun t => ‖discrepancy t‖^4) volume 0 X := by
    simpa only [add_zero, sub_zero] using
      discrepancy_sub_continuous_shift_pow_intervalIntegrable
        (fun _ : ℝ => (0:ℝ)) continuous_const 0 0 X 4
  have hDmoment : evenMoment discrepancy 2 0 X ≤ (2*(3*C)^4)*T*L^4 := calc
    _ ≤ ∫ t in (0 : ℝ)..X, (3*C*L)^4 := by
      change (∫ t in (0:ℝ)..X, ‖discrepancy t‖^4) ≤ _
      apply intervalIntegral.integral_mono_on hX hiD intervalIntegrable_const
      intro t ht
      have hs : (0:ℝ) < t+4 := by linarith only [ht.1]
      have htx : t+4 ≤ T*T := by
        have htX : t ≤ 2*T := ht.2
        nlinarith only [htX, hT, mul_nonneg hT0.le (sub_nonneg.mpr hT)]
      have hlg := Real.log_le_log hs htx
      rw [Real.log_mul hT0.ne' hT0.ne'] at hlg
      rw [Real.norm_eq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      calc
        _ ≤ C*(1+Real.log (t+4)) := hD t ht.1
        _ ≤ C*(3*L) := mul_le_mul_of_nonneg_left (by
          change 1+Real.log (t+4) ≤ 3*Real.log T
          linarith only [hlg,hL]) hC.le
        _ = _ := by ring
    _ = _ := by rw [intervalIntegral.integral_const]; dsimp [X]; ring
  have hp : Continuous P := by
    change Continuous (polynomial (primeCutoff y))
    unfold polynomial
    fun_prop
  have hpi : IntervalIntegrable (fun t => ‖P t‖^4) volume 0 X :=
    (hp.norm.pow 4).intervalIntegrable _ _
  have hri : IntervalIntegrable (fun t => ‖discrepancy t-P t‖^4) volume 0 X := by
    simpa only [add_zero] using
      discrepancy_sub_continuous_shift_pow_intervalIntegrable P hp 0 0 X 4
  have splitMoment : evenMoment (fun t => discrepancy t-P t) 2 0 X ≤
      8*(evenMoment discrepancy 2 0 X + evenMoment P 2 0 X) := by
    unfold evenMoment
    simp only [Nat.reduceMul]
    calc
      _ ≤ ∫ t in (0:ℝ)..X, 8*(‖discrepancy t‖^4+‖P t‖^4) := by
        apply intervalIntegral.integral_mono_on hX hri ((hiD.add hpi).const_mul _)
        intro t _
        have H := RiemannResearch.ZeroSampling.add_pow_le_two_pow_pred
          (norm_nonneg (discrepancy t)) (norm_nonneg (P t)) 4 (by decide)
        apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4).trans
        simpa only [Nat.reduceSub, Nat.reducePow, show (2:ℝ)^3 = 8 by norm_num] using H
      _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiD hpi]
  change evenMoment (fun t => discrepancy t-P t) 2 0 X ≤ _ * T * L^4
  linarith only [splitMoment,hDmoment,hPmoment]

/--
info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.unshiftedSelbergFourthMoment_logLoss' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unshiftedSelbergFourthMoment_logLoss

end RiemannResearch.Analysis.MontgomeryPositiveGap
