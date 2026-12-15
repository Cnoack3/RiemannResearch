import RiemannResearch.Analysis.FZCoshSteps
import Mathlib.Tactic

/-!
# Joint bound for the horizontal terms of the zero primitive

We first retain the signed increment expansion, and only then apply the
Gram bound. The horizontal displacement and ordinate in each sum come
from the same occurrence of an actual nontrivial zero.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


def stepSignal (α T : ℝ) (j : ℕ) (k : ℤ) :=
  ∑ i : Copies T, phaseRow α T k i * (stepMarks (2 * Real.pi * α) T j i : ℂ)

theorem horizontal_steps {α : ℝ} (ha : 0 < α) (T : ℝ) (k : ℤ) :
    landauSum T (omega α k) - ordinateSum T (omega α k) =
      ∑ j ∈ Finset.range k.natAbs, (((j : ℝ) + 1 : ℝ) : ℂ) * stepSignal α T j k := by
  rw [landauSum_eq_cosh, ordinateSum, sum_eq_copies, sum_eq_copies, ← Finset.sum_sub_distrib]
  unfold stepSignal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range k.natAbs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Real.cosh (omega α k * (i.1.1.re - 1 / 2)) =
      Real.cosh ((k.natAbs : ℝ) * (2 * Real.pi * α * copyDisplacement T i)) := by
    rw [← Real.cosh_abs (omega α k * _), abs_mul, omega_abs ha]
    congr 1
    unfold copyDisplacement
    rw [show (k.natAbs : ℝ) = |(k : ℝ)| by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]]
    ring
  rw [he]
  let b := phaseRow α T k i
  let δ := copyDisplacement T i
  change b * (Real.cosh ((k.natAbs : ℝ) * (2 * Real.pi * α * δ)) : ℂ) - b =
    ∑ j ∈ Finset.range k.natAbs, _ * (b * _)
  have hf := congrArg Complex.ofReal (cosh_step_sum (2 * Real.pi * α) δ k.natAbs)
  rw [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_one] at hf
  rw [show b * (Real.cosh ((k.natAbs : ℝ) * (2 * Real.pi * α * δ)) : ℂ) - b =
      b * ((Real.cosh ((k.natAbs : ℝ) * (2 * Real.pi * α * δ)) : ℂ) - 1) by ring,
    ← hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, mul_left_comm]
  rfl

theorem horizontal_steps_bound {α T : ℝ} (ha : 0 < α) (ht : 0 < T)
    {K : ℕ} {k : ℤ} (hk : k ∈ frequencyBlock K) :
    ‖horizontalMode α T k‖ * T ≤ ∑ j ∈ Finset.range K, ‖stepSignal α T j k‖ := by
  have hr := norm_pos_iff.mpr (rate_ne (block_index hk).1)
  have hkn : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  have hle : k.natAbs ≤ K := by exact_mod_cast hkn.le.trans (block_index hk).2
  rw [horizontalMode, norm_div, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, norm_sub_rev, horizontal_steps ha]
  rw [div_right_comm, div_mul_cancel₀ _ ht.ne', div_le_iff₀ hr]
  refine (_root_.norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ j ∈ Finset.range k.natAbs, ‖stepSignal α T j k‖ * ‖rate k‖)
    (Finset.sum_le_sum fun j hj => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) (fun _ _ _ => by positivity))
  have hj' : (j : ℝ) + 1 ≤ (k.natAbs : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (j : ℝ) + 1),
    mul_comm]
  exact mul_le_mul_of_nonneg_left (hj'.trans (hkn.le.trans (rate_lower k))) (norm_nonneg _)

/-- The squared total cost is O((K+1)^3 / log² T) up to the indicated edge. -/
theorem horizontal_joint_bound {α : ℝ} (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ K : ℕ, ((K : ℝ) + 1) ^ 3 ≤ (Real.log T) ^ 2 →
      2 * Real.pi * α * ((K : ℝ) + 1) ≤ Real.log T / 32 →
      (∑ k ∈ frequencyBlock K, ‖horizontalMode α T k‖) ^ 2 ≤
        C * (((K : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) := by
  have hp : 0 < 2 * Real.pi * α := by positivity
  obtain ⟨A, hA, hg⟩ := gram_uniform ha
  obtain ⟨D, hD, hs⟩ := step_square hp
  refine ⟨2 * A * D, by positivity, ?_⟩
  filter_upwards [hg, hs, eventually_gt_atTop (1 : ℝ)] with T ht hw hT
  intro K hK hb
  have hl := Real.log_pos hT
  have ht0 : 0 < T := by linarith
  let U := (K : ℝ) + 1
  let Y := D * T / (Real.log T) ^ 3 * (2 * U * (A * T * Real.log T))
  have hY : 0 ≤ Y := by unfold Y U; positivity
  have hj (j : ℕ) (h : j ∈ Finset.range K) :
      (∑ k ∈ frequencyBlock K, ‖stepSignal α T j k‖) ≤ Real.sqrt Y := by
    have he : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp h).le
    have h1 := hw j ((mul_le_mul_of_nonneg_left (add_le_add_left he 1) hp.le).trans hb)
    have h2 : ((frequencyBlock K).card : ℝ) ≤ 2 * U :=
      (block_size K).trans (by unfold U; linarith)
    apply Real.le_sqrt_of_sq_le
    exact (gram_l1 (ht K hK hb) (stepMarks (2 * Real.pi * α) T j)).trans
      (mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
        (by positivity) (by positivity))
  have he : (∑ k ∈ frequencyBlock K, ‖horizontalMode α T k‖) ≤ U * Real.sqrt Y / T := by
    rw [le_div_iff₀ ht0, Finset.sum_mul]
    refine (Finset.sum_le_sum (fun _ hk => horizontal_steps_bound ha ht0 hk)).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hj).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by unfold U; linarith) (Real.sqrt_nonneg _)
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) he 2).trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hY]
  unfold Y U
  field_simp

theorem legal_band {α : ℝ} (ha : 0 < α) {K : ℝ → ℕ}
    (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) atTop (𝓝 0)) :
    ∀ᶠ T in atTop, ((K T : ℝ) + 1) ^ 3 ≤ (Real.log T) ^ 2 ∧
      2 * Real.pi * α * ((K T : ℝ) + 1) ≤ Real.log T / 32 := by
  have hp : 0 < 2 * Real.pi * α := by positivity
  let Q := 32 * (2 * Real.pi * α)
  have hq : 0 < Q := by unfold Q; positivity
  filter_upwards [hK.eventually_lt_const zero_lt_one, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Q ^ 3))] with T hk ht' hl
  have hl0 := Real.log_pos ht'
  rw [div_lt_one (by positivity : 0 < (Real.log T) ^ 2)] at hk
  refine ⟨hk.le, ?_⟩
  have hx : (Q * ((K T : ℝ) + 1)) ^ 3 ≤ (Real.log T) ^ 3 := by
    rw [mul_pow]
    exact (mul_le_mul hl hk.le (by positivity) hl0.le).trans_eq (by ring)
  have he : Q * ((K T : ℝ) + 1) ≤ Real.log T := by
    by_contra! hh
    exact (not_lt.mpr hx) (pow_lt_pow_left₀ hh hl0.le (by norm_num))
  unfold Q at he
  linarith

theorem joint_spectrum_zero {α : ℝ} (ha : 0 < α) {K : ℝ → ℕ}
    (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ k ∈ frequencyBlock (K T), ‖horizontalMode α T k‖) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := horizontal_joint_bound ha
  have ht := (hK.const_mul C).sqrt
  rw [mul_zero, Real.sqrt_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    ?_ ht
  filter_upwards [h, legal_band ha hK] with T hT ht'
  exact Real.le_sqrt_of_sq_le (hT _ ht'.1 ht'.2)

end RiemannResearch.Analysis.FZInterval
