import RiemannResearch.Analysis.FZAnnularEquivalence
import RiemannResearch.Analysis.FZPhaseWindow
import Mathlib.Tactic

/-!
# Uniform unconditional estimates for annular rows and the clipped excess
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric MeromorphicOn

theorem windowLoss_shift {T c : ℝ} (ht : 2 ≤ T) (hl : 2 ≤ Real.log T)
    (hll : 1 ≤ Real.log (Real.log T)) (hc : 0 ≤ c) (hc' : c < 1) :
    1 ≤ windowLoss c T ∧ windowLoss c (T + 2) ≤ 2 * windowLoss c T := by
  have h0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by linarith
  have hu : Real.log (T + 2) ≤ 2 * Real.log T := by
    have h := Real.log_le_log (by linarith : 0 < T + 2) (by nlinarith : T + 2 ≤ T^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hv : Real.log (Real.log (T + 2)) ≤ 2 * Real.log (Real.log T) := by
    have h := Real.log_le_log (Real.log_pos (by linarith : 1 < T + 2))
      (by nlinarith : Real.log (T + 2) ≤ (Real.log T)^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hL' := hL.trans (Real.log_le_log h0 (by linarith : T ≤ T + 2))
  have hx := zero_le_one.trans hL
  have hy := zero_le_one.trans hll
  have hd := (sub_pos.mpr hc').le
  unfold windowLoss
  refine ⟨one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL hc)
    (Real.one_le_rpow hll hd), ?_⟩
  refine (mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans hL') hu hc)
    (Real.rpow_le_rpow (Real.log_nonneg hL') hv hd)
    (Real.rpow_nonneg (Real.log_nonneg hL') _) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hx, Real.mul_rpow (by norm_num) hy, mul_mul_mul_comm,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel, Real.rpow_one]

theorem fullAnnuli_uniform {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
      fullAnnuli α c T z ≤ C * T * windowLoss c T := by
  have hK := outerScale_pos ha
  have hF := annularFactor_nonneg hK.le c
  have hb := lowerCost_nonneg α
  obtain ⟨B, hB, he⟩ := phaseWindow_weighted ha
    (by positivity : 0 ≤ 2 * α * outerScale α) hc hc'
  refine ⟨annularFactor (outerScale α) c * (4 * B + lowerCost α), by positivity, ?_⟩
  filter_upwards [fullAnnuli_le_window ha hc, eventually_ge_atTop (2 : ℝ),
    (tendsto_atTop_add_const_right atTop 2 tendsto_id).eventually he,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))] with T h ht h' hl hll
  obtain ⟨hw, hu⟩ := windowLoss_shift ht hl hll hc hc'
  intro z hz
  refine (h z hz).trans ?_
  have h₁ := (h' z).trans (mul_le_mul_of_nonneg_left hu
    (mul_nonneg hB.le (by change 0 ≤ T + 2; linarith)))
  have h₂ : 1 ≤ T * windowLoss c T := one_le_mul_of_one_le_of_one_le (by linarith) hw
  rw [mul_assoc (annularFactor _ _), mul_assoc (annularFactor _ _), add_mul, add_mul]
  apply mul_le_mul_of_nonneg_left _ hF
  refine add_le_add ?_ (by rw [mul_assoc]; exact le_mul_of_one_le_right hb h₂)
  simp only [id_eq] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right ht
    (mul_nonneg hB.le (zero_le_one.trans hw))]

theorem annularExcess_uniform {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ m : ℕ,
      ∑ j ∈ nodes α T z, annularExcess α c T z m j ≤ C * T * windowLoss c T := by
  obtain ⟨C, hC, he⟩ := fullAnnuli_uniform ha hc hc'
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, excess_le_clipped ha hc] with T ht h
  intro z hz m
  exact (Finset.sum_le_sum fun j _ => (h z m j).trans (min_le_left _ _)).trans (ht z hz)

#print axioms annularExcess_uniform

end RiemannResearch.Analysis.FZInterval
