/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-!
# A regularized inverse-square statistic for consecutive gaps

For fixed k the test k/(1+k x²) is bounded and continuous. A cubic bound on
the limiting lower tail controls its integral uniformly in k. In an empirical
mean of n gaps at k=n each zero gap contributes exactly one. Fixed-test
convergence recovers the limiting bulk after deletion of these gaps.

The labeling and weak convergence conventions in the zeta application follow
Arias de Reyna and Rodgers, Theorem 2(iv), https://arxiv.org/abs/2311.13441.
The regularized empirical comparison is derived here.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators BoundedContinuousFunction
namespace RiemannResearch.Analysis.GapResolvent

def kernel (k : ℕ) (x : ℝ) : ℝ := k / (1 + (k : ℝ) * x ^ 2)

@[simp] theorem kernel_zero (k : ℕ) : kernel k 0 = k := by simp [kernel]

theorem kernel_nonneg (k : ℕ) (x : ℝ) : 0 ≤ kernel k x := by unfold kernel; positivity

theorem kernel_le (k : ℕ) (x : ℝ) : kernel k x ≤ k := by
  apply div_le_self (Nat.cast_nonneg _) (le_add_of_nonneg_right (by positivity))

theorem kernel_mono {k n : ℕ} (h : k ≤ n) (x : ℝ) : kernel k x ≤ kernel n x := by
  have he : (k : ℝ) ≤ n := Nat.cast_le.mpr h
  unfold kernel
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [he]

def test (k : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (kernel k)
    (by unfold kernel; exact continuous_const.div (by fun_prop) (fun x => by positivity)) k
    (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg k x)]; exact kernel_le k x)

def model (μ : ProbabilityMeasure ℝ) (k : ℕ) : ℝ := ∫ x, kernel k x ∂μ

theorem model_mono (μ : ProbabilityMeasure ℝ) : Monotone (model μ) := by
  intro k n h
  exact integral_mono ((test k).integrable _) ((test n).integrable _) (kernel_mono h)

private def cap (q x : ℝ) := 1 / max (q ^ 2) (x ^ 2)

private theorem cap_nonneg (q x : ℝ) : 0 ≤ cap q x :=
  div_nonneg zero_le_one ((sq_nonneg _).trans (le_max_left _ _))

private theorem cap_le {q : ℝ} (hq : 0 < q) (x : ℝ) : cap q x ≤ 1 / q ^ 2 :=
  one_div_le_one_div_of_le (sq_pos_of_pos hq) (le_max_left _ _)

private theorem cap_integrable (μ : ProbabilityMeasure ℝ) {q : ℝ} (hq : 0 < q) :
    Integrable (cap q) (μ : Measure ℝ) := by
  have hc : Continuous (cap q) := continuous_const.div (by fun_prop)
    (fun x => ((sq_pos_of_pos hq).trans_le (le_max_left _ _)).ne')
  apply (integrable_const (1 / q ^ 2)).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cap_nonneg q x)]
    exact cap_le hq x

private theorem cap_step (μ : ProbabilityMeasure ℝ) {q C : ℝ} (hq : 0 < q)
    (h : (μ : Measure ℝ).real (Iic q) ≤ C * q ^ 3) :
    (∫ x, cap (q / 2) x ∂μ) ≤ (∫ x, cap q x ∂μ) + 4 * C * q := by
  let v := fun _ : ℝ => 4 / q ^ 2
  have hv : Integrable ((Iic q).indicator v) (μ : Measure ℝ) :=
    (integrable_const _).indicator measurableSet_Iic
  calc
    _ ≤ ∫ x, cap q x + (Iic q).indicator v x ∂μ := by
      refine integral_mono (cap_integrable μ (half_pos hq)) ((cap_integrable μ hq).add hv) ?_
      intro x
      change cap (q / 2) x ≤ cap q x + (Iic q).indicator v x
      by_cases hx : x ∈ Iic q
      · rw [indicator_of_mem hx]
        have hb : cap (q / 2) x ≤ v x := (cap_le (half_pos hq) x).trans_eq (by
          dsimp [v]; field_simp; ring)
        exact hb.trans (le_add_of_nonneg_left (cap_nonneg q x))
      · rw [indicator_of_notMem hx, add_zero]
        have hl : q < x := lt_of_not_ge hx
        have hs : q ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hq.le hl.le _
        simp only [cap, max_eq_right hs, max_eq_right (show (q / 2) ^ 2 ≤ x ^ 2 by nlinarith)]
        exact le_rfl
    _ = (∫ x, cap q x ∂μ) + (μ : Measure ℝ).real (Iic q) * (4 / q ^ 2) := by
      rw [integral_add (cap_integrable μ hq) hv, integral_indicator measurableSet_Iic,
        setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
      have he : (C * q ^ 3) * (4 / q ^ 2) = 4 * C * q := by field_simp
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq he)

private theorem small_radius (k : ℕ) : (k : ℝ) * (((1 / 2 : ℝ) ^ k) ^ 2) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    rw [Nat.cast_succ, pow_succ (1 / 2 : ℝ) k]
    nlinarith only [ih, h]

private theorem kernel_le_cap (k : ℕ) (x : ℝ) :
    kernel k x ≤ cap ((1 / 2 : ℝ) ^ k) x := by
  have hq : 0 < ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
  unfold kernel cap
  rw [div_le_div_iff₀ (by positivity) (hq.trans_le (le_max_left _ _))]
  rcases le_total (x ^ 2) (((1 / 2 : ℝ) ^ k) ^ 2) with h | h
  · rw [max_eq_left h, one_mul]
    exact (small_radius k).trans (le_add_of_nonneg_right (by positivity))
  · rw [max_eq_right h, one_mul]; linarith

theorem model_le_of_cubic (μ : ProbabilityMeasure ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ q : ℝ, 0 < q → q ≤ 1 → (μ : Measure ℝ).real (Iic q) ≤ C * q ^ 3) (k : ℕ) :
    model μ k ≤ 1 + 8 * C := by
  have hi (i : ℕ) : (∫ x, cap ((1 / 2 : ℝ) ^ i) x ∂μ) ≤ 1 + 8 * C * (1 - (1 / 2 : ℝ) ^ i) := by
    induction i with
    | zero =>
      simp only [pow_zero, sub_self, mul_zero, add_zero]
      have hu := integral_mono (cap_integrable μ zero_lt_one)
        (integrable_const (μ := (μ : Measure ℝ)) 1)
        (show cap 1 ≤ fun _ => 1 from fun x => by simpa using cap_le zero_lt_one x)
      simpa using hu
    | succ i ih =>
      have hp : 0 < (1 / 2 : ℝ) ^ i := by positivity
      have hs := cap_step μ hp (h _ hp (pow_le_one₀ (by norm_num) (by norm_num)))
      rw [pow_succ, mul_one_div]
      linarith only [ih, hs]
  calc
    _ ≤ ∫ x, cap ((1 / 2 : ℝ) ^ k) x ∂μ :=
      integral_mono ((test k).integrable _) (cap_integrable μ (by positivity)) (kernel_le_cap k)
    _ ≤ _ := (hi k).trans (by
      have hp : 0 ≤ C * (1 / 2 : ℝ) ^ k := by positivity
      linarith only [hp])

def mean (g : ℕ → ℝ) (k n : ℕ) : ℝ := (∑ j ∈ Finset.range n, kernel k (g j)) / n

/-- At resolution n^(-1/2) the empirical mean counts a physical tie with unit weight. -/
def energy (g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 1 / (1 + (n : ℝ) * g j ^ 2)

theorem energy_eq_mean (g : ℕ → ℝ) (n : ℕ) : energy g n = mean g n n := by
  by_cases hn : n = 0
  · simp [hn, energy, mean]
  have hp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [energy, mean, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by unfold kernel; field_simp

def ties (p : ℕ → Prop) (n : ℕ) : ℕ := by
  classical exact ((Finset.range n).filter p).card

def otherMean (p : ℕ → Prop) (g : ℕ → ℝ) (k n : ℕ) : ℝ := by
  classical exact (∑ j ∈ (Finset.range n).filter fun j => ¬ p j, kernel k (g j)) / n

variable {p : ℕ → Prop} {g m : ℕ → ℝ}

theorem mean_split (hz : ∀ j, p j → g j = 0) (k n : ℕ) :
    mean g k n = otherMean p g k n + k * ((ties p n : ℝ) / n) := by
  classical
  have hs : (∑ j ∈ (Finset.range n).filter p, kernel k (g j)) = k * (ties p n : ℝ) := by
    calc
      _ = ∑ j ∈ (Finset.range n).filter p, (k : ℝ) := Finset.sum_congr rfl fun j hj => by
        rw [hz j (Finset.mem_filter.mp hj).2, kernel_zero]
      _ = _ := by simp [ties, mul_comm]
  unfold mean otherMean
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) p, hs, add_div,
    mul_div_assoc, add_comm]

theorem energy_split (hz : ∀ j, p j → g j = 0) (n : ℕ) :
    energy g n = otherMean p g n n + ties p n := by
  rw [energy_eq_mean, mean_split hz]
  by_cases hn : n = 0
  · simp [hn, ties]
  have hp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

theorem tie_density (hz : ∀ j, p j → g j = 0) (hb : BddAbove (range m))
    (h : ∀ k, Tendsto (mean g k) atTop (𝓝 (m k))) :
    Tendsto (fun n => (ties p n : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hb
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact .of_forall fun n => hb.trans_le (by positivity)
  intro ε he
  obtain ⟨k, hk⟩ := exists_nat_gt ((max M 0 + 1) / ε)
  have hp : 0 < (k : ℝ) := (div_pos (by positivity) he).trans hk
  have hu : m k < (k : ℝ)*ε := (hM (mem_range_self k)).trans_lt
    ((lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)).trans ((div_lt_iff₀ he).mp hk))
  filter_upwards [(h k).eventually_lt_const hu] with n hn
  rw [mean_split hz] at hn
  have ho : 0 ≤ otherMean p g k n :=
    div_nonneg (Finset.sum_nonneg (fun j _ => kernel_nonneg _ _)) (Nat.cast_nonneg _)
  exact (mul_lt_mul_iff_right₀ hp).mp (lt_of_le_of_lt (le_add_of_nonneg_left ho) hn)

/-- The non-tied part alone supplies the entire model bulk as a lower limit.
There is no convergence-rate assumption on the fixed tests. -/
theorem eventually_otherMean_gt (hz : ∀ j, p j → g j = 0) (hb : BddAbove (range m))
    (h : ∀ k, Tendsto (mean g k) atTop (𝓝 (m k))) {b : ℝ} (hl : b < ⨆ k, m k) :
    ∀ᶠ n in atTop, b < otherMean p g n n := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, b < m k := by
    by_contra! ha
    exact hl.not_ge (ciSup_le ha)
  have ht := (h k).sub ((tie_density hz hb h).const_mul (k : ℝ))
  simp only [mul_zero, sub_zero] at ht
  filter_upwards [ht.eventually_const_lt hk, eventually_ge_atTop k] with n hn hkn
  rw [mean_split hz, add_sub_cancel_right] at hn
  refine hn.trans_le (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun j _ => kernel_mono hkn _

theorem eventually_model_add_ties_sub_lt (hz : ∀ j, p j → g j = 0) (hb : BddAbove (range m))
    (h : ∀ k, Tendsto (mean g k) atTop (𝓝 (m k))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, m n + ties p n - ε < energy g n := by
  filter_upwards [eventually_otherMean_gt hz hb h (sub_lt_self _ he)] with n hn
  have hu := le_ciSup hb n
  rw [energy_split hz]
  linarith only [hu, hn]

end RiemannResearch.Analysis.GapResolvent
