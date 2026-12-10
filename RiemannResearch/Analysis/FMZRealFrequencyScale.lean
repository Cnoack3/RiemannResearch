import RiemannResearch.Analysis.ActualLandauOperatorResidual
import RiemannResearch.Analysis.FMZRealAxisTail
import RiemannResearch.Analysis.FMZRealBandContour

/-!
# An unconditional growing window for real-frequency FMZ synthesis

A lattice radius of order (log T)^(4/5) lies in both the contour and
horizontal comparison windows. On a coordinate line the punctured near-zero
exception is eventually absent.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

def fifthRadius (L : ℝ) : ℕ := ⌊(L ^ (1 / 5 : ℝ)) ^ 4⌋₊ + 1

theorem fifthRadius_bounds {L : ℝ} (hL : 1 ≤ L) :
    1 ≤ fifthRadius L ∧ (L ^ (1 / 5 : ℝ)) ^ 4 ≤ (fifthRadius L : ℝ) ∧
      (fifthRadius L : ℝ) ≤ 2 * (L ^ (1 / 5 : ℝ)) ^ 4 := by
  let x := L ^ (1 / 5 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow hL (by norm_num)
  refine ⟨Nat.le_add_left 1 _, ?_, ?_⟩
  · dsimp only [fifthRadius]; push_cast; exact (Nat.lt_floor_add_one _).le
  · change ((⌊x ^ 4⌋₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ x ^ 4), one_le_pow₀ hx (n:=4)]

theorem eventually_fifthRadius_band (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ T : ℝ in atTop, 4 * M * (fifthRadius (Real.log T) : ℝ) ≤ Real.log T / 8 ∧
      4 * M * (fifthRadius (Real.log T) : ℝ) ≤ horizontalTailDecay T / 2 := by
  have hh := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ)<1 / 5)).tendsto_div_nhds_zero
  have ht : Tendsto (fun T : ℝ => 128 * M * (Real.log (Real.log T) /
      (Real.log T) ^ (1 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, mul_zero] using (hh.comp Real.tendsto_log_atTop).const_mul (128 * M)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ)<1), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with T hratio hL hl
  let L := Real.log T
  let x := L ^ (1 / 5 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hx5 : x ^ 5 = L := by
    dsimp only [x]; rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (zero_le_one.trans hL)]; norm_num <;> rfl
  change 1 ≤ Real.log L at hl
  change 128 * M * (Real.log L / x) < 1 at hratio
  rw [← mul_div_assoc, div_lt_one hx] at hratio
  have hrad := (fifthRadius_bounds hL).2.2
  change (fifthRadius L : ℝ) ≤ 2 * x ^ 4 at hrad
  have hh' := mul_le_mul_of_nonneg_right hratio.le (pow_nonneg hx.le 4)
  have hM' := (le_mul_of_one_le_right (by positivity : 0 ≤ 128 * M) hl).trans hratio.le
  have hh'' := mul_le_mul_of_nonneg_right hM' (pow_nonneg hx.le 4)
  have hrad' := mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ 4 * M)
  have hrad'' := mul_le_mul_of_nonneg_right hrad' (zero_le_one.trans hl)
  constructor
  · change 4 * M * (fifthRadius L : ℝ) ≤ L / 8
    calc
      _ ≤ x ^ 5 / 8 := by nlinarith only [hrad', hh'', mul_nonneg hM (pow_nonneg hx.le 4)]
      _ = _ := by rw [hx5]
  · change _ ≤ (L / (8 * Real.log L)) / 2
    rw [div_div, le_div_iff₀ (by positivity : 0 < 8 * Real.log L * 2)]
    refine le_trans ?_ hx5.le
    nlinarith only [hrad'', hh']

/-- Scalar real frequencies in the moderate band, in either orientation. -/
theorem eventually_real_raw_window :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      Real.exp (-(Real.log T) / 4) ≤ |u| → |u| ≤ Real.log T / 8 → |u| ≤ horizontalTailDecay T / 2 →
      ‖rawMode T u‖ ≤ C + K * u ^ 2 * horizontalLogRate T := by
  obtain ⟨C, hC, hc⟩ := realLandauBand_unconditional
  obtain ⟨K, hK, hk⟩ := eventually_ordinate_landau_loglog_band
  refine ⟨C, K, hC, hK, ?_⟩
  filter_upwards [hc, hk] with T hl he u hu hU hDec
  have hpos := hl |u| hu hU
  have hland : ‖landauSum T u / (T : ℂ)‖ ≤ C := by
    by_cases hz : 0 ≤ u
    · simpa only [abs_of_nonneg hz] using hpos
    · rw [abs_of_neg (lt_of_not_ge hz), landauSum_neg, norm_div, norm_star] at hpos
      simpa only [norm_div] using hpos
  calc
    _ = ‖(ordinateSum T u - landauSum T u) / (T : ℂ) + landauSum T u / (T : ℂ)‖ := by
      unfold rawMode; congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (he u hDec) hland).trans_eq (by ring))

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
