import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualRationalFMZLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The single harmonic on the square-root-log band
The two inputs below are the norm envelope from Ford–Zaharescu, Lemma 1,
equation (3.1), and their ordinate comparison (3.8) on its prescribed range.
https://www.ford126.web.illinois.edu/wwwpapers/fz.pdf
For the first envelope use the nearest prime power ≤ 2 exp(v), the bound T
for the oscillatory quotient, and 1 ≤ v ≤ log T.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The absolute Landau envelope on a real log-frequency band. -/
def movingLandauEnvelope : Prop := ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
  ∀ v : ℝ, 1 ≤ v → v ≤ Real.log T →
    ‖landauSum T v‖ ≤ A * (T * (1 + v) * Real.exp (-v / 2) +
      Real.exp (v / 2) * (1 + v + Real.log T) ^ 2 + (1 + Real.log T) / v)

/-- Ford–Zaharescu (3.8), with the moving upper restriction on v. -/
def movingHorizontalComparison : Prop := ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
  ∀ v : ℝ, 0 < 50 * (Real.log (Real.log T) / Real.log T) * v →
    50 * (Real.log (Real.log T) / Real.log T) * v < 1 →
    ‖ordinateSum T v - landauSum T v‖ ≤ A * (T * v ^ 2 / Real.log T)

/-- Uniform in both signs and all frequencies between 1 and B sqrt(log T). -/
theorem sqrtLog_single_harmonic_bound (h31 : movingLandauEnvelope)
    (h38 : movingHorizontalComparison) {B : ℝ} (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      1 ≤ |u| → |u| ≤ B * Real.sqrt (Real.log T) →
      ‖ordinateSum T u‖ / (Ncount 0 T : ℝ) ≤ K / Real.log T := by
  obtain ⟨A, hA, ha⟩ := h31
  obtain ⟨D, hD, hd⟩ := h38
  obtain ⟨c, hc, hn⟩ := exists_count_normalization
  let K := 13 * A + D * B ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hlog : Tendsto (fun t : ℝ => Real.log t / Real.sqrt t) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using Real.tendsto_pow_log_div_pow_atTop ((1 : ℝ) / 2) 1 (by norm_num)
  have hband := ((hlog.comp Real.tendsto_log_atTop).const_mul (50 * B)).eventually_lt_const
    (show (50 * B) * 0 < 1 by simp)
  have hsq : Tendsto (fun T : ℝ => (Real.log T) ^ 2 / Real.sqrt T) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using Real.tendsto_pow_log_div_pow_atTop ((1 : ℝ) / 2) 2 (by norm_num)
  refine ⟨K / c, div_pos hK hc, ?_⟩
  filter_upwards [ha, hd, hn, hband, hsq.eventually_lt_const zero_lt_one,
    eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop (max 1 (B ^ 2))]
    with T hland hhor hN hband hsq hT hL u huv hub
  let L := Real.log T
  let v := |u|
  have hL1 : 1 < L := (le_max_left _ _).trans_lt hL
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hs := Real.sq_sqrt hL0.le
  have hs0 := Real.sqrt_pos.mpr hL0
  have hBs : B ≤ Real.sqrt L := by nlinarith [(le_max_right 1 (B ^ 2)).trans_lt hL]
  have hvL : v ≤ L := hub.trans (by nlinarith [mul_le_mul_of_nonneg_right hBs hs0.le])
  have hll := Real.log_pos hL1
  have hv0 : 0 < v := by dsimp [v]; linarith
  have hsmall : 50 * (Real.log L / L) * v < 1 := by
    apply (mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ 50 * (Real.log L / L))).trans_lt
    change (50 * B) * (Real.log L / Real.sqrt L) < 1 at hband
    calc
      50 * (Real.log L / L) * (B * Real.sqrt L) = (50 * B) * (Real.log L / Real.sqrt L) := by
        field_simp; nlinarith [congrArg (fun z : ℝ => (50 * B * Real.log L) * z) hs]
      _ < 1 := hband
  have hdiff := hhor v (by positivity) hsmall
  have hv2 : v ^ 2 ≤ B ^ 2 * L := (pow_le_pow_left₀ hv0.le hub 2).trans_eq (by rw [mul_pow, hs])
  have he : (1 + v) * Real.exp (-v / 2) ≤ 2 := by
    rw [show - v / 2 = -(v / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (v / 2)])
  have hhalf : Real.exp (v / 2) ≤ Real.sqrt T := calc
    _ ≤ Real.exp (Real.log T / 2) := Real.exp_le_exp.mpr (by dsimp [L] at hvL; linarith)
    _ = Real.sqrt T := by rw [← Real.log_sqrt hT0.le, Real.exp_log (Real.sqrt_pos.mpr hT0)]
  have hsize : L ^ 2 ≤ Real.sqrt T := by
    have h := (div_lt_iff₀ (Real.sqrt_pos.mpr hT0)).mp hsq
    dsimp [L]; linarith
  have hpoly : (1 + v + L) ^ 2 ≤ 9 * L ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + v + L) (by linarith : 1 + v + L ≤ 3 * L) 2
    linarith only [h]
  have hprod : Real.exp (v / 2) * (1 + v + L) ^ 2 ≤ 9 * T := calc
    _ ≤ Real.sqrt T * (9 * Real.sqrt T) :=
      mul_le_mul hhalf (hpoly.trans (by linarith)) (sq_nonneg _) (Real.sqrt_nonneg _)
    _ = 9 * T := by nlinarith [Real.sq_sqrt hT0.le]
  have hextra : (1 + L) / v ≤ 2 * T := by
    apply (div_le_div_of_nonneg_left (by linarith) zero_lt_one huv).trans
    rw [div_one]
    linarith [Real.log_le_sub_one_of_pos hT0]
  have hbound : ‖landauSum T v‖ ≤ 13 * A * T := (hland v huv hvL).trans (by
    change A * (T * (1 + v) * Real.exp (-v / 2) + Real.exp (v / 2) * (1 + v + L) ^ 2 + (1 + L) / v) ≤ _
    have hsum : T * (1 + v) * Real.exp (-v / 2) + Real.exp (v / 2) * (1 + v + L) ^ 2 + (1 + L) / v ≤ 13 * T := by
      nlinarith only [mul_le_mul_of_nonneg_left he hT0.le, hprod, hextra]
    nlinarith only [mul_le_mul_of_nonneg_left hsum hA.le])
  have hdiff' : ‖ordinateSum T v - landauSum T v‖ ≤ D * (T * B ^ 2) := hdiff.trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hL0).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hv2 hT0.le])) hD.le)
  have hnorm : ‖ordinateSum T u‖ = ‖ordinateSum T v‖ := by
    rcases le_total 0 u with h|h
    · simp [v, abs_of_nonneg h]
    · simp [v, abs_of_nonpos h, ordinateSum_neg]
  have htotal : ‖ordinateSum T u‖ ≤ K * T := by
    rw [hnorm]
    have h := norm_add_le (ordinateSum T v - landauSum T v) (landauSum T v)
    rw [sub_add_cancel] at h
    dsimp [K]; linarith
  have hcT : 0 < c * T * L := by positivity
  apply (div_le_div_of_nonneg_right htotal (Nat.cast_nonneg _)).trans
  apply (div_le_div_of_nonneg_left (mul_nonneg hK.le hT0.le) hcT hN).trans_eq
  change K * T / (c * T * L) = K / c / L
  field_simp
end RiemannResearch.Analysis.ActualZeroOrdinate
