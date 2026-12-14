import RiemannResearch.Analysis.SharpMovingLandau
import RiemannResearch.Analysis.LogPrimeEdgeLayers
import RiemannResearch.Analysis.MangoldtLogWindows
import RiemannResearch.Analysis.ActualLandauOperatorResidual
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Signed transfer for the whole sharp-height band
The unsigned one-log density hypothesis is used at any single positive
slope, not necessarily two. LogPrimeWindows concerns the right Euler
series only, and is unnecessary below the last 2 log log T.
-/
noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.GeneralFrequencyFMZ ZeroOrdinate

theorem signed_transfer_window {a C : ℝ} (ha : 0 < a)
    (hD : UniformSelbergDensity a) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ 2 * Real.log T →
      EdgeWindowsAt C T |u| →
      ‖ordinateSum T u - landauSum T u‖ / T ≤ K * u^2 / Real.log T := by
  obtain ⟨D,H,hDp,hH,hd⟩ := hD
  obtain ⟨A,hA,hN⟩ := exists_count_le_height_log
  obtain ⟨B,hB,hZ⟩ := signed_landau_through_two_log hC
  let d := a/2
  have hd0 : 0 < d := half_pos ha
  let K := 2*D/(a^2*(1-(1/2:ℝ)^2))
  refine ⟨max K ((A+B) / d^2),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (9:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1/d)] with T ht hT hL
  intro u hu hw
  have h1 := hH.trans_le ht
  have hp := zero_lt_one.trans h1
  have hl := Real.log_pos h1
  by_cases hsmall : |u| ≤ d * Real.log T
  · have h := normalized_ordinate_landau_error_of_selbergDensity_band T u D a (1/2)
      h1 hDp ha (by norm_num) (by norm_num) (by dsimp [d] at hsmall; linarith) (hd T ht)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,abs_of_pos hp] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K _) (sq_nonneg _)) hl.le)
  have hb : d * Real.log T ≤ |u| := le_of_not_ge hsmall
  have hu1 : 1 ≤ |u| := (by rw [mul_comm]; exact (div_le_iff₀ hd0).mp hL :
    1 ≤ d * Real.log T).trans hb
  have he : ‖landauSum T u‖ = ‖landauSum T |u|‖ := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, landauSum_neg, norm_star]
  have hland := he.le.trans (hZ T _ hT hu1 hu hw)
  have hraw : ‖ordinateSum T u - landauSum T u‖ / T ≤ (A+B) * Real.log T := by
    apply (div_le_iff₀ hp).mpr
    exact ((norm_sub_le _ _).trans (add_le_add
      ((norm_ordinateSum_le_count T u).trans (hN T hT)) hland)).trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (by positivity) hb 2
  rw [sq_abs] at hsq
  apply hraw.trans
  apply (le_div_iff₀ hl).mpr
  calc
    _ = ((A+B)/d^2)*(d * Real.log T)^2 := by field_simp
    _ ≤ _ := mul_le_mul (le_max_right _ _) hsq (sq_nonneg _) (by positivity)

/-- With two log-log units removed the moving kernel estimate suffices. -/
theorem interior_edge_windows {T u C : ℝ} (hT : 1 < T)
    (hu : u ≤ 2 * Real.log T - 2 * Real.log (Real.log T)) : EdgeWindowsAt C T u := by
  intro h
  have hp := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  exfalso
  apply h.not_ge
  calc
    _ = Real.exp (u/2 + Real.log (Real.log T)) := by rw [Real.exp_add,Real.exp_log hl]
    _ ≤ _ := (Real.exp_le_exp.mpr (by linarith : u/2 + Real.log (Real.log T) ≤ Real.log T)).trans_eq
      (Real.exp_log hp)

/-- No density or short-interval premise for this interior Landau estimate. -/
theorem signed_landau_interior :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 1 ≤ |u| →
      |u| ≤ 2 * Real.log T - 2 * Real.log (Real.log T) →
      ‖landauSum T u‖ ≤ K*T*Real.log T := by
  obtain ⟨K,hK,hh⟩ := signed_landau_through_two_log zero_lt_one
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (9:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T ht hl
  intro u hu hv
  have h := hh T |u| ht hu (by linarith [Real.log_nonneg hl])
    (interior_edge_windows (by linarith) hv)
  rcases le_total 0 u with h₁ | h₁
  · rwa [abs_of_nonneg h₁] at h
  · rwa [abs_of_nonpos h₁,landauSum_neg,norm_star] at h

/-- The finite sieve extends the unconditional Landau estimate to the
inclusive sharp endpoint. No density hypothesis is used. -/
theorem signed_landau_two_log :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 1 ≤ |u| →
      |u| ≤ 2 * Real.log T → ‖landauSum T u‖ ≤ K*T*Real.log T := by
  obtain ⟨C,hC,hw⟩ := logPrimeWindows_of_mangoldt
  obtain ⟨K,hK,hh⟩ := signed_landau_through_two_log hC
  refine ⟨K,hK,?_⟩
  filter_upwards [hw,eventually_ge_atTop (9:ℝ)] with T ht hT
  intro u hu hv
  have h := hh T |u| hT hu hv (ht _ hu hv)
  rcases le_total 0 u with h₁ | h₁
  · rwa [abs_of_nonneg h₁] at h
  · rwa [abs_of_nonpos h₁,landauSum_neg,norm_star] at h

#print axioms signed_landau_two_log

theorem signed_transfer_interior {a : ℝ} (ha : 0 < a) (hD : UniformSelbergDensity a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      |u| ≤ 2 * Real.log T - 2 * Real.log (Real.log T) →
      ‖ordinateSum T u - landauSum T u‖ / T ≤ K * u^2 / Real.log T := by
  obtain ⟨K,hK,hh⟩ := signed_transfer_window ha hD zero_lt_one
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T ht hT hl
  intro u hv
  exact ht u (by linarith [Real.log_nonneg hl]) (interior_edge_windows hT hv)

theorem signed_transfer_of_log_windows {a : ℝ} (ha : 0 < a) (hD : UniformSelbergDensity a)
    (hw : LogPrimeWindows) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ 2 * Real.log T →
      ‖ordinateSum T u - landauSum T u‖ / T ≤ K * u^2 / Real.log T := by
  obtain ⟨C,hC,hh⟩ := hw
  obtain ⟨K,hK,h⟩ := signed_transfer_window ha hD hC
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,h,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with T ht hZ hT hl
  intro u hu
  apply hZ u hu
  by_cases h1 : 1 ≤ |u|
  · exact ht |u| h1 hu
  apply interior_edge_windows hT
  linarith [Real.log_le_sub_one_of_pos (Real.log_pos hT)]

/-- Sharp inclusive cutoff, positive and negative frequencies together. -/
theorem signed_transfer_two_log {a : ℝ} (ha : 0 < a) (hD : UniformSelbergDensity a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ 2 * Real.log T →
      ‖ordinateSum T u - landauSum T u‖ / T ≤ K * u ^ 2 / Real.log T :=
  signed_transfer_of_log_windows ha hD logPrimeWindows_of_mangoldt

/-- Uniform convergence on every o(√log T) window. This uses no
short-interval input and includes the zero frequency. -/
theorem signed_transfer_uniform_zero {a : ℝ} (ha : 0 < a) (hD : UniformSelbergDensity a)
    {w : ℝ → ℝ} (hw : Tendsto (fun T => w T / Real.sqrt (Real.log T)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ w T →
      ‖ordinateSum T u - landauSum T u‖ / T < ε := by
  obtain ⟨C,H,hC,hH,hd⟩ := hD
  let K := 2*C/(a^2*(1-(1/2:ℝ)^2))
  have hK : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (by norm_num))
  have he := (hw.pow 2).const_mul K
  rw [show (0 : ℝ)^2 = 0 by norm_num, mul_zero] at he
  filter_upwards [eventually_ge_atTop H,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hw.eventually_lt_const (half_pos ha), he.eventually_lt_const hε] with T ht hl hb hsmall
  have h1 := hH.trans_le ht
  have hp := zero_lt_one.trans h1
  have hL := Real.log_pos h1
  have hs := Real.sqrt_pos.mpr hL
  have hroot : Real.sqrt (Real.log T) ≤ Real.log T := by
    have heq := Real.sq_sqrt hL.le
    nlinarith only [heq,hl,Real.sqrt_nonneg (Real.log T)]
  have hband := ((div_lt_iff₀ hs).mp hb).le.trans
    (mul_le_mul_of_nonneg_left hroot (half_pos ha).le)
  intro u hu
  have h := normalized_ordinate_landau_error_of_selbergDensity_band T u C a (1/2) h1 hC ha
    (by norm_num) (by norm_num) (by linarith only [hu,hband]) (hd T ht)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at h
  rw [div_pow, Real.sq_sqrt hL.le, ← mul_div_assoc] at hsmall
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hh
  exact h.trans_lt ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh hK) hL.le).trans_lt hsmall)

#print axioms signed_transfer_uniform_zero
#print axioms signed_transfer_two_log

#print axioms signed_landau_interior
#print axioms signed_transfer_of_log_windows

end RiemannResearch.Analysis.ActualZeroOrdinate
