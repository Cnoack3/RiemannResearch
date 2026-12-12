import RiemannResearch.Analysis.ModFourSignedVariance
import RiemannResearch.Analysis.ModFourVarianceGRH
import RiemannResearch.NumberTheory.ChiFourPrimeTwo
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sparse powers of two and the conductor-four variance schedule

Count contributing shifts by pairs of exponents rather than by all
possible lags. The window estimate for GRH is a separate hypothesis.
-/

noncomputable section
open Finset Filter
open scoped ArithmeticFunction Topology
open RiemannResearch.NumberTheory.ChiFourCorrelation
open RiemannResearch.ImprimitiveEuler.ModFourTrial
namespace RiemannResearch.Analysis.ModFourPrimeVariance

/-- For an active lag both powers lie in [2, 2H], independently of N. -/
private theorem active_pair {N H i : ℕ} (hi : i ∈ range H)
    (hne : value (i + 1 + 1) * evenCorrection (overlap N (i + 1)) (i + 1) ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ 2 ^ b ≤ 2 * H ∧ 2 ^ b - 2 ^ a - 1 = i := by
  have hev : (i + 1)%2 = 0 := by
    by_contra h
    have ho : (i + 1 + 1)%2 = 0 := by omega
    exact hne (by simp [value_eq, ho])
  have hnz : evenCorrection (overlap N (i + 1)) (i + 1) ≠ 0 :=
    fun he => hne (by rw [he, mul_zero])
  unfold evenCorrection at hnz
  obtain ⟨n, hn, hprod⟩ := exists_ne_zero_of_sum_ne_zero hnz
  have he := (mem_filter.mp hn).2
  obtain ⟨a,ha,hna⟩ := even_mangoldt_support he (left_ne_zero_of_mul hprod)
  obtain ⟨b,_,hnb⟩ := even_mangoldt_support
    (show (n+(i + 1))%2=0 by omega) (right_ne_zero_of_mul hprod)
  have hab : a < b := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show a + 1 ≤ b from hab)
  rw [pow_succ] at hh
  have hiH := mem_range.mp hi
  exact ⟨a,b,ha,hab,by omega,by omega⟩

theorem primeTwo_log_bound (N H : ℕ) :
    |primeTwo N H| ≤ (H:ℝ) * (Real.log (2 * H))^2 := by
  classical
  by_cases hh : H = 0
  · simp [hh, primeTwo]
  let k := Nat.log 2 (2 * H)
  let A := Finset.Icc 1 k
  let S := (range H).filter (fun i =>
    value (i + 1 + 1) * evenCorrection (overlap N (i + 1)) (i + 1) ≠ 0)
  have hsub : S ⊆ (A ×ˢ A).image (fun p : ℕ × ℕ => 2 ^ p.2 - 2 ^ p.1 - 1) := by
    intro i hi
    obtain ⟨a,b,ha,hab,hb,he⟩ := active_pair (mem_filter.mp hi).1 (mem_filter.mp hi).2
    have hk : b ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hb
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha,hab.le.trans hk⟩,Finset.mem_Icc.mpr ⟨ha.trans hab,hk⟩⟩,he⟩
  have hcard : S.card ≤ k * k := by
    apply (card_le_card hsub).trans
    apply card_image_le.trans
    simp [A,card_product]
  have hlog : (k:ℝ)*Real.log 2 ≤ Real.log (2 * H) := by
    have hp : (2:ℝ)^k ≤ 2 * H := by
      exact_mod_cast Nat.pow_log_le_self 2 (show 2 * H ≠ 0 by omega)
    have := Real.log_le_log (by positivity) hp
    rwa [Real.log_pow] at this
  unfold primeTwo
  rw [← sum_subset (show S ⊆ range H from filter_subset _ _) (by
    intro i hi hout
    have hz : value (i + 1 + 1) * evenCorrection (overlap N (i + 1)) (i + 1) = 0 := by
      by_contra h
      exact hout (mem_filter.mpr ⟨hi,h⟩)
    rw [hz, mul_zero])]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ S, (H : ℝ) * (Real.log 2)^2 := by
      apply sum_le_sum
      intro i hiS
      have hi : i ∈ range H := (mem_filter.mp hiS).1
      have hle : ((i + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast (mem_range.mp hi : i + 1 ≤ H)
      have hv : |value (i + 1 + 1) * evenCorrection (overlap N (i + 1)) (i + 1)| ≤
          (Real.log 2)^2 := by
        by_cases hi2 : (i + 1) % 2 = 0
        · have hc := evenCorrection_bounds (overlap N (i + 1)) (Nat.succ_pos i) hi2
          rw [abs_mul, abs_of_nonneg hc.1, value_eq]
          rw [if_neg (show ¬ (i + 1 + 1) % 2 = 0 by omega)]
          split_ifs <;> simpa only [abs_neg, abs_one, one_mul] using hc.2
        · have ho : (i + 1 + 1) % 2 = 0 := by omega
          simpa [value_eq, ho] using sq_nonneg (Real.log 2)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact mul_le_mul (sub_le_self _ (by positivity)) hv (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (S.card : ℝ) * (H * (Real.log 2)^2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((k:ℝ)*k) * (H * (Real.log 2)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = H * ((k:ℝ) * Real.log 2)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 2)
      (Nat.cast_nonneg _)

/-- The length may depend on both the exponent and the cutoff.
There is no positive lower bound on H/N. -/
def NormalizedVarianceBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∃ H : ℕ, 0 < H ∧ H ≤ N ∧
      variance N H / (H:ℝ)^2 ≤ C * (N:ℝ)^ε

theorem varianceBudget_of_normalized (h : NormalizedVarianceBudget) : VarianceBudget := by
  intro a ha
  obtain ⟨C,hC,hV⟩ := h (2 * a - 1) (by linarith)
  refine ⟨Real.sqrt (2*C), by positivity, ?_⟩
  filter_upwards [hV] with N hN
  obtain ⟨H,hH,hHN,hb⟩ := hN
  refine ⟨H,hH,?_⟩
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (hH.trans_le hHN)
  have hm : (N:ℝ) ^ (2 * a - 1) = ((N:ℝ)^a)^2 / N := by
    rw [two_mul, Real.rpow_sub hp, Real.rpow_add hp, Real.rpow_one, sq]
  have hv := (div_le_iff₀ (by positivity : (0:ℝ) < (H:ℝ)^2)).mp hb
  calc
    _ ≤ ((N + H - 1 : ℕ) : ℝ) * (C * (N:ℝ) ^ (2 * a - 1) * (H:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ (2*N : ℝ) * (C * (N:ℝ) ^ (2 * a - 1) * (H:ℝ)^2) :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show N + H - 1 ≤ 2*N by omega)) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), hm]
      field_simp

theorem beta_grh_of_normalized (h : NormalizedVarianceBudget) {s : ℂ}
    (hz : chiFour.LFunction s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    s.re = 1 / 2 :=
  beta_grh_of_variance (varianceBudget_of_normalized h) hz h0 h1

end RiemannResearch.Analysis.ModFourPrimeVariance
