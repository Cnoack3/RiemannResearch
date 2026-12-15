import RiemannResearch.Analysis.FZHorizontalSieve
import Mathlib.Tactic

/-!
# Mean cancellation on a single logarithmic lattice

Ford, Soundararajan and Zaharescu, https://arxiv.org/pdf/0805.2745#page=4,
discuss the pointwise range log x = o(√log T) after Theorem 2.
Here the average of absolute values on any fixed lattice has the larger
two-thirds range. See RH/FZVerticalAssembly.md for the distinction.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


theorem horizontal_norm_identity {T : ℝ} (ht : 0 < T) (α : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ‖ordinateSum T (omega α k) - landauSum T (omega α k)‖ =
      T * (2 * Real.pi * |(k : ℝ)|) * ‖horizontalMode α T k‖ := by
  have hn : 0 < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  rw [horizontalMode, norm_div, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht]
  simp only [rate, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
  field_simp

theorem lattice_mean_bound {α : ℝ} (ha : 0 < α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 1 < T → ∀ K : ℕ,
      2 * Real.pi * α * ((K : ℝ) + 1) ≤ Real.log T / 32 →
      (∑ k ∈ frequencyBlock K, ‖ordinateSum T (omega α k)‖) / (T * ((K : ℝ) + 1)) ≤
        A / ((K : ℝ) + 1) + 2 * Real.pi * ∑ k ∈ frequencyBlock K, ‖horizontalMode α T k‖ := by
  have hp : 0 < 2 * Real.pi * α := by positivity
  obtain ⟨C, hC, hs⟩ := landau_exp_band hp
  let g (k : ℤ) := Real.exp (-(2 * Real.pi * α / 4) * |(k : ℝ)|)
  have hg : Summable g := mode_tail_summable (by positivity)
  have hg0 (k : ℤ) : 0 ≤ g k := Real.exp_nonneg _
  refine ⟨C * ∑' k, g k, mul_nonneg hC.le (tsum_nonneg hg0), ?_⟩
  intro T ht K hb
  have ht0 : 0 < T := by linarith
  let U := (K : ℝ) + 1
  have hu : 0 < U := by unfold U; positivity
  have hk (k : ℤ) (h : k ∈ frequencyBlock K) :
      ‖ordinateSum T (omega α k)‖ ≤
        C * T * g k + T * (2 * Real.pi * U) * ‖horizontalMode α T k‖ := by
    obtain ⟨hn, hle⟩ := block_index h
    have hu' : |(k : ℝ)| ≤ U := hle.trans (by unfold U; linarith)
    have hlo : 2 * Real.pi * α ≤ |omega α k| := by
      rw [omega_abs ha]
      exact le_mul_of_one_le_right hp.le (by exact_mod_cast Int.one_le_abs hn)
    have hhi : |omega α k| ≤ Real.log T / 4 := by
      rw [omega_abs ha]
      exact (mul_le_mul_of_nonneg_left hu' hp.le).trans (by
        unfold U; linarith [Real.log_pos ht])
    have h1 : ‖landauSum T (omega α k)‖ ≤ C * T * g k := by
      refine (hs T _ ht hlo hhi).trans_eq ?_
      rw [omega_abs ha]
      unfold g
      ring_nf
    have h2 : ‖ordinateSum T (omega α k) - landauSum T (omega α k)‖ ≤
        T * (2 * Real.pi * U) * ‖horizontalMode α T k‖ := by
      rw [horizontal_norm_identity ht0 α hn]
      gcongr
    linarith [norm_sub_norm_le (ordinateSum T (omega α k)) (landauSum T (omega α k))]
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum hk).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun _ _ => hg0 _))
    (show 0 ≤ C * T by positivity)) le_rfl).trans_eq ?_
  change C * T * (∑' k, g k) + T * (2 * Real.pi * U) *
    (∑ k ∈ frequencyBlock K, ‖horizontalMode α T k‖) =
    (C * (∑' k, g k) / U + 2 * Real.pi * (∑ k ∈ frequencyBlock K, ‖horizontalMode α T k‖)) * (T * U)
  field_simp
  <;> ring

theorem lattice_mean_zero {α : ℝ} (ha : 0 < α) {K : ℝ → ℕ}
    (htop : Tendsto K atTop atTop)
    (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => (∑ k ∈ frequencyBlock (K T), ‖ordinateSum T (omega α k)‖) /
      (T * ((K T : ℝ) + 1))) atTop (𝓝 0) := by
  obtain ⟨A, _, h⟩ := lattice_mean_bound ha
  have ht : Tendsto (fun T => (K T : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun T => show (K T : ℝ) ≤ (K T : ℝ) + 1 by linarith)
      (tendsto_natCast_atTop_atTop.comp htop)
  have hf : Tendsto (fun T => A / ((K T : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hh := hf.add ((joint_spectrum_zero ha hK).const_mul (2 * Real.pi))
  rw [mul_zero, add_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht'
    exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), legal_band ha hK] with T ht' hb
  exact h T ht' _ hb.2

theorem prime_power_mean {p : ℕ} (hp : p.Prime) {K : ℝ → ℕ}
    (htop : Tendsto K atTop atTop)
    (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 3 / (Real.log T) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => (∑ k ∈ frequencyBlock (K T), ‖ordinateSum T (Real.log p * k)‖) /
      (T * ((K T : ℝ) + 1))) atTop (𝓝 0) := by
  have he (k : ℤ) : omega (scale p 1 1) k = Real.log p * k := by
    unfold omega scale
    push_cast
    field_simp
  simpa only [he] using lattice_mean_zero (scale_pos (a := 1) (q := 1) hp
    (by decide) (by decide)) htop hK

end RiemannResearch.Analysis.FZInterval
