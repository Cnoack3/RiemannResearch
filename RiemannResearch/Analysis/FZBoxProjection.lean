import RiemannResearch.Analysis.FZPrimeBoxSpectrum
import Mathlib.Tactic

/-!
# Uniform bounds for projected sliding averages

The projection has arbitrary bounded Fourier multipliers. All locations
and positive widths are simultaneous, including widths depending on T.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


def frequencyBlock (K : ℕ) := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0

theorem block_index {K : ℕ} {k : ℤ} (hk : k ∈ frequencyBlock K) :
    k ≠ 0 ∧ |(k : ℝ)| ≤ (K : ℝ) := by
  obtain ⟨hn, hk⟩ := Finset.mem_erase.mp hk
  exact ⟨hn, by exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hk))⟩

theorem block_size (K : ℕ) : ((frequencyBlock K).card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
  refine (Nat.cast_le.mpr Finset.card_erase_le).trans ?_
  rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith

def projection (J : Finset ℤ) (b : ℤ → ℂ) (x : ℝ) :=
  (∑ k ∈ J, b k * wave (-k) x).re

theorem project_le (J : Finset ℤ) (b : ℤ → ℂ) (x : ℝ) :
    |projection J b x| ≤ ∑ k ∈ J, ‖b k‖ := by
  unfold projection
  refine (Complex.abs_re_le_norm _).trans ((_root_.norm_sum_le _ _).trans ?_)
  simp [wave_norm]

theorem slide_project_le (J : Finset ℤ) (b : ℤ → ℂ) (x : ℝ) {d : ℝ} (hd : 0 < d) :
    |slide (projection J b) d x| ≤ ∑ k ∈ J, ‖b k‖ := by
  rw [slide, abs_div, abs_of_pos hd, div_le_iff₀ hd, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ∑ k ∈ J, ‖b k‖)
    (fun t _ => by rw [Real.norm_eq_abs]; exact project_le J b t)).trans_eq ?_
  rw [add_sub_cancel_left, abs_of_pos hd]

def lowCoefficient (α : ℝ) (G : ℝ → ℝ) (T : ℝ) (k : ℤ) :=
  pair (centered α G T) (wave k)

theorem split_coefficient (α : ℝ) (G : ℝ → ℝ) (T : ℝ) (k : ℤ) :
    lowCoefficient α G T k = weightedError α G T k + horizontalMode α T k :=
  (sub_add_cancel _ _).symm

theorem block_horizontal {α : ℝ} (ha : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ K : ℕ,
      2 * Real.pi * α * K ≤ Real.log T / 8 →
      (∑ k ∈ frequencyBlock K, ‖horizontalMode α T k‖) ≤
        C * (((K : ℝ) + 1) ^ 2 / Real.log T) := by
  obtain ⟨C, hC, hs⟩ := horizontal_band ha
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hs, eventually_gt_atTop (1 : ℝ)] with T ht hT
  intro K hK
  have hl := Real.log_pos hT
  refine le_trans (b := ∑ _ ∈ frequencyBlock K, C * (K : ℝ) / Real.log T)
    (Finset.sum_le_sum fun k hk => ?_) ?_
  · have hi := (block_index hk).2
    refine (ht k ?_).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi hC) hl.le)
    rw [omega_abs ha]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans hK
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (block_size K) (by positivity)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith [mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) K)]

theorem projected_band_zero {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hg : Profile α G)
    {K : ℝ → ℕ} (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 2 / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ k ∈ frequencyBlock (K T), ‖lowCoefficient α G T k‖) atTop (𝓝 0) := by
  have hp : 0 < 2 * Real.pi * α := by positivity
  have hb : ∀ᶠ T : ℝ in atTop, 2 * Real.pi * α * (K T : ℝ) ≤ Real.log T / 8 := by
    filter_upwards [hK.eventually_lt_const (by positivity : 0 < 1 / (8 * (2 * Real.pi * α))),
      eventually_gt_atTop (1 : ℝ)] with T hk ht
    rw [div_lt_div_iff₀ (Real.log_pos ht) (by positivity)] at hk
    linarith [mul_le_mul_of_nonneg_right
      (show (K T : ℝ) ≤ ((K T : ℝ) + 1) ^ 2 by nlinarith [Nat.cast_nonneg (α:=ℝ) (K T)]) hp.le]
  have hw := weighted_band_zero ha hg (J := fun T => frequencyBlock (K T)) (by
    filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with T ht hT
    intro k hk
    refine ⟨(block_index hk).1, ?_⟩
    rw [omega_abs ha]
    exact (mul_le_mul_of_nonneg_left (block_index hk).2 hp.le).trans
      (by linarith [Real.log_pos hT]))
  obtain ⟨C, _, hs⟩ := block_horizontal ha
  have hl := hw.add (hK.const_mul C)
  simp only [mul_zero, add_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun T => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    ?_ hl
  filter_upwards [hb, hs] with T ht hT
  simp_rw [split_coefficient]
  refine (Finset.sum_le_sum (fun k _ =>
    norm_add_le (weightedError α G T k) (horizontalMode α T k))).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl (hT _ ht)

theorem prime_low_boxes {p a q : ℕ} (hp : p.Prime) (ha : 0 < a) (hq : 0 < q)
    (hc : a.Coprime q) {K : ℝ → ℕ}
    (hK : Tendsto (fun T => ((K T : ℝ) + 1) ^ 2 / Real.log T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, 0 < d → ∀ x : ℝ,
      |slide (projection (frequencyBlock (K T))
        (lowCoefficient (scale p a q) (resonant p a q) T)) d x| < ε := by
  filter_upwards [(projected_band_zero (scale_pos hp ha hq) (prime_profile hp ha hq hc)
    hK).eventually_lt_const hε] with T ht
  exact fun _ hd x => (slide_project_le _ _ x hd).trans_lt ht

end RiemannResearch.Analysis.FZInterval
