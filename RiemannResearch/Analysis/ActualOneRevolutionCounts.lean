/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-!
# Empirical counts on a shrinking revolution

The monotone mesh bound transfers the fixed-fraction means and variances of
Maples--Rodgers (arXiv:1404.3080, Theorem 1.2 for indicators) to uniform
convergence in probability. The hypotheses use the random starting height
on one common probability space, so intervals from different fractions need
no independence assumption.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.OneRevolutionCLT

/-- Normalized occurrence count up to fraction x of the turn (t,t+H].
The cutoff can be any height covering the whole observation window. -/
def turnCDF (cutoff H m t x : ℝ) : ℝ :=
  ActualZeroOrdinate.realSum cutoff (fun ρ =>
    if t < ρ.im ∧ ρ.im ≤ t + H * x then 1 else 0) / m

theorem turnCDF_monotone {cutoff H m t : ℝ} (hH : 0 ≤ H) (hm : 0 ≤ m) :
    Monotone (turnCDF cutoff H m t) := by
  intro x y hxy
  apply div_le_div_of_nonneg_right _ hm
  apply ActualZeroOrdinate.realSum_mono
  intro ρ _
  have h : t + H * x ≤ t + H * y := by
    linarith [mul_le_mul_of_nonneg_left hxy hH]
  by_cases hx : t < ρ.im ∧ ρ.im ≤ t + H * x
  · rw [if_pos hx, if_pos ⟨hx.1, hx.2.trans h⟩]
  · rw [if_neg hx]
    split_ifs <;> norm_num

/-- A monotone normalized count on a regular mesh controls every arc prefix. -/
theorem turnCDF_mesh {F : ℝ → ℝ} (hF : Monotone F) {K : ℕ} (hK : 0 < K)
    {e : ℝ} (hgrid : ∀ j : Fin (K + 1), |F ((j : ℝ) / K) - (j : ℝ) / K| ≤ e)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |F x - x| ≤ e + 1 / K := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  by_cases h1 : x = 1
  · subst x
    have h := hgrid ⟨K, by omega⟩
    simp [hk.ne'] at h
    linarith [one_div_pos.mpr hk]
  let j := ⌊x * K⌋₊
  have hj : (j : ℝ) ≤ x * K := Nat.floor_le (mul_nonneg hx.1 hk.le)
  have hj' : x * K < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have jK : j < K := by
    exact_mod_cast (hj.trans_lt (by nlinarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne hx.2 h1) hk] :
      x * (K : ℝ) < K))
  have lo := abs_le.mp (hgrid ⟨j, by omega⟩)
  have hi := abs_le.mp (hgrid ⟨j + 1, by omega⟩)
  change - e ≤ F ((j : ℝ) / K) - (j : ℝ) / K ∧ _ at lo
  change - e ≤ F (((j + 1 : ℕ) : ℝ) / K) - ((j + 1 : ℕ) : ℝ) / K ∧ _ at hi
  push_cast at hi
  have hlo := hF ((div_le_iff₀ hk).mpr hj)
  have hhi := hF ((le_div_iff₀ hk).mpr hj'.le)
  have step : ((j : ℝ) + 1) / K = (j : ℝ) / K + 1 / K := add_div _ _ _
  rw [step] at hi hhi
  exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hk).mpr hj'.le, step],
    by linarith [(div_le_iff₀ hk).mpr hj]⟩

/-- Maples--Rodgers's fixed-fraction count concentration suffices for the
uniform one-turn law. The bad event retains every prefix, including the
endpoint. All probabilities use the same random-start space. -/
theorem turnCDF_uniform_in_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {cutoff H m : ℕ → ℝ} {start : ℕ → Ω → ℝ}
    (hH : ∀ n, 0 ≤ H n) (hm : ∀ n, 0 ≤ m n)
    (hfixed : ∀ x ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => μ {ω | δ ≤ |turnCDF (cutoff n) (H n) (m n) (start n ω) x - x|})
        atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ∃ x ∈ Icc (0 : ℝ) 1,
      ε ≤ |turnCDF (cutoff n) (H n) (m n) (start n ω) x - x|}) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hk : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hstep : 1 / (K : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hk).mpr
    have := (div_lt_iff₀ hε).mp hK
    linarith
  let g (j : Fin (K + 1)) := (j : ℝ) / K
  have hg (j : Fin (K + 1)) : g j ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity) hk.le, (div_le_iff₀ hk).mpr (by
      simpa using (show (j : ℝ) ≤ K by exact_mod_cast (show j.val ≤ K by omega)))⟩
  let bad (n : ℕ) (j : Fin (K + 1)) : Set Ω :=
    {ω | ε / 2 ≤ |turnCDF (cutoff n) (H n) (m n) (start n ω) (g j) - g j|}
  have hsum : Tendsto (fun n => ∑ j, μ (bad n j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hfixed (g j) (hg j) (ε / 2) (by positivity))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ENNReal))) hsum (fun _ => zero_le)
  intro n
  apply (measure_mono (t := ⋃ j, bad n j) _).trans
  · simpa only [tsum_fintype] using measure_iUnion_le (bad n) (μ := μ)
  · rintro ω ⟨x, hx, he⟩
    by_contra h
    have hmesh (j : Fin (K + 1)) : |turnCDF (cutoff n) (H n) (m n) (start n ω) (g j) - g j| ≤ ε / 2 :=
      le_of_lt (lt_of_not_ge (fun hj => h (mem_iUnion.mpr ⟨j, hj⟩)))
    have hb := turnCDF_mesh (turnCDF_monotone (hH n) (hm n))
      (show 0 < K by exact_mod_cast hk) hmesh hx
    linarith


/-- The fixed-fraction mean and variance supplied by the mesoscopic count
theorem imply uniform convergence in probability for the actual counts. -/
theorem turnCDF_uniform_of_mean_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {cutoff H m : ℕ → ℝ} {start : ℕ → Ω → ℝ}
    (hH : ∀ n, 0 ≤ H n) (hm : ∀ n, 0 ≤ m n)
    (hLp : ∀ x ∈ Icc (0 : ℝ) 1, ∀ n,
      MemLp (fun ω => turnCDF (cutoff n) (H n) (m n) (start n ω) x) 2 μ)
    (hmean : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto
      (fun n => ∫ ω, turnCDF (cutoff n) (H n) (m n) (start n ω) x ∂μ) atTop (𝓝 x))
    (hvar : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => ProbabilityTheory.variance
      (fun ω => turnCDF (cutoff n) (H n) (m n) (start n ω) x) μ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ∃ x ∈ Icc (0 : ℝ) 1,
      ε ≤ |turnCDF (cutoff n) (H n) (m n) (start n ω) x - x|}) atTop (𝓝 0) := by
  apply turnCDF_uniform_in_probability μ hH hm _ hε
  intro x hx δ hδ
  let X (n : ℕ) (ω : Ω) := turnCDF (cutoff n) (H n) (m n) (start n ω) x
  have hdev : ∀ᶠ n in atTop, |(∫ ω, X n ω ∂μ) - x| < δ / 2 := by
    have ht := ((hmean x hx).sub (tendsto_const_nhds (x := x))).abs
    apply ht.eventually_lt_const
    simp [hδ]
  have hbound : ∀ᶠ n in atTop, μ {ω | δ ≤ |X n ω-x|} ≤
      ENNReal.ofReal (ProbabilityTheory.variance (X n) μ / (δ / 2) ^ 2) := by
    filter_upwards [hdev] with n hn
    apply (measure_mono _).trans (ProbabilityTheory.meas_ge_le_variance_div_sq
      (hLp x hx n) (show 0 < δ / 2 by positivity))
    intro ω hω
    change δ ≤ |X n ω-x| at hω
    change δ / 2 ≤ |X n ω-(∫ t, X n t ∂μ)|
    linarith [abs_sub_le (X n ω) (∫ t, X n t ∂μ) x]
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hvar x hx).div_const ((δ / 2) ^ 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [X, Function.comp_def] using ht)
    (Filter.Eventually.of_forall fun _ => zero_le) hbound


/-- Maples--Rodgers, Theorem 1.2 for indicators, gives the two moment limits
in this statement. The random start can for example be T times a uniform
variable on [1,2], with H=2π/u and m=log(T)/u. -/
theorem turnCDF_uniform_of_indicator_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {cutoff H m : ℕ → ℝ} {start : ℕ → Ω → ℝ}
    (hH : ∀ n, 0 ≤ H n) (hm : ∀ n, 0 < m n) (hmTop : Tendsto m atTop atTop)
    (hLp : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ n,
      MemLp (fun ω => turnCDF (cutoff n) (H n) 1 (start n ω) x) 2 μ)
    (hmean : ∀ x ∈ Ioc (0 : ℝ) 1, Tendsto (fun n =>
      (∫ ω, turnCDF (cutoff n) (H n) 1 (start n ω) x ∂μ) / m n) atTop (𝓝 x))
    (hvar : ∀ x ∈ Ioc (0 : ℝ) 1, Tendsto (fun n => ProbabilityTheory.variance
      (fun ω => turnCDF (cutoff n) (H n) 1 (start n ω) x) μ / Real.log (m n))
      atTop (𝓝 (1 / Real.pi ^ 2)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ∃ x ∈ Icc (0 : ℝ) 1,
      ε ≤ |turnCDF (cutoff n) (H n) (m n) (start n ω) x - x|}) atTop (𝓝 0) := by
  let X (n : ℕ) (x : ℝ) (ω : Ω) := turnCDF (cutoff n) (H n) 1 (start n ω) x
  have he (n : ℕ) (x : ℝ) : (fun ω => turnCDF (cutoff n) (H n) (m n) (start n ω) x) =
      fun ω => X n x ω * (m n)⁻¹ := by
    funext ω
    simp [turnCDF, X, div_eq_mul_inv]
  have hz (n : ℕ) : (fun ω => turnCDF (cutoff n) (H n) (m n) (start n ω) 0) = 0 := by
    funext ω
    have disjoint (a b : ℝ) : ¬ (a < b ∧ b ≤ a) := fun h => (not_lt_of_ge h.2) h.1
    simp [turnCDF, ActualZeroOrdinate.realSum, disjoint]
  apply turnCDF_uniform_of_mean_variance μ hH (fun n => (hm n).le) _ _ _ hε
  · intro x hx n
    rcases eq_or_lt_of_le hx.1 with h|h
    · subst x
      rw [hz]
      exact MemLp.zero
    · rw [he]
      exact (hLp x ⟨h, hx.2⟩ n).mul_const _
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with h|h
    · subst x
      simpa only [hz, integral_zero'] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
    · simp_rw [he, integral_mul_const, ← div_eq_mul_inv]
      exact hmean x ⟨h, hx.2⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with h|h
    · subst x
      simp [hz, ProbabilityTheory.variance]
    · have hlog : Tendsto (fun n => Real.log (m n) / (m n) ^ 2) atTop (𝓝 0) := by
        have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero
        simpa [Function.comp_def] using ht.comp hmTop
      have ht := (hvar x ⟨h, hx.2⟩).mul hlog
      simp only [mul_zero] at ht
      apply ht.congr'
      filter_upwards [hmTop.eventually_gt_atTop 1] with n hn
      rw [he, ProbabilityTheory.variance_mul_const]
      dsimp [X]
      field_simp [(Real.log_pos hn).ne',(hm n).ne']

end RiemannResearch.Analysis.OneRevolutionCLT
