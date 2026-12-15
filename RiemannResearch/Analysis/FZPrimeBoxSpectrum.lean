import RiemannResearch.Analysis.FZTwoWidths
import RiemannResearch.Analysis.FZMovingHaar
import RiemannResearch.Analysis.FZKernelSum
import Mathlib.Tactic

/-!
# Separating the Landau contribution from the two box tests

We retain every prime-power contribution. Reflection with Selberg density
controls the horizontal remainder. See Ford–Meng–Zaharescu, Lemmas 1 and 2
(https://arxiv.org/abs/1511.06814) and Ford–Soundararajan–Zaharescu,
Conjecture 1 (https://arxiv.org/abs/0805.2745).
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open GeneralFrequencyFMZ

def horizontalMode (α T : ℝ) (k : ℤ) :=
  -((ordinateSum T (omega α k) - landauSum T (omega α k)) / (T : ℂ)) / rate k

def weightedMode (α T : ℝ) (k : ℤ) :=
  -(landauSum T (omega α k) / (T : ℂ)) / rate k

theorem mode_exact {α : ℝ} (ha : 0 < α) (T : ℝ) {k : ℤ} (hk : k ≠ 0) :
    pair (M α T) (wave k) = weightedMode α T k + horizontalMode α T k := by
  have he := primitive_wave α T k
  rw [reading_wave ha, ordinateMode_eq, if_neg (show omega α k ≠ 0 by
    simp [omega, Real.pi_ne_zero, ha.ne', hk])] at he
  apply mul_left_cancel₀ (rate_ne hk)
  rw [he, weightedMode, horizontalMode, mul_add, mul_div_cancel₀ _ (rate_ne hk),
    mul_div_cancel₀ _ (rate_ne hk)]
  ring

theorem rate_lower (k : ℤ) : |(k : ℝ)| ≤ ‖rate k‖ := by
  simp only [rate, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

theorem omega_abs {α : ℝ} (ha : 0 < α) (k : ℤ) :
    |omega α k| = 2 * Real.pi * α * |(k : ℝ)| := by
  rw [omega, mul_right_comm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * α)]

theorem horizontal_band {α : ℝ} (ha : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℤ, |omega α k| ≤ Real.log T / 8 →
      ‖horizontalMode α T k‖ ≤ C * |(k : ℝ)| / Real.log T := by
  obtain ⟨B, H, hB, hH, hD⟩ := uniformSelbergDensity_quarter
  let C := 128 * B / 3 * (2 * Real.pi * α) ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop H] with T ht
  intro k hku
  have ht1 := hH.trans_le ht
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos ht1
  by_cases hk : k = 0
  · simp [hk, horizontalMode, rate]
  have hd := rightStrictTail_of_selbergDensity _ _ _ ht0 (hD T ht)
  rw [show 1 / 4 * Real.log T = Real.log T / 4 by ring] at hd
  have he := normalized_ordinate_landau_error_of_selberg_band T _ B ht0 hl hB hku hd
  rw [horizontalMode, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.mpr (rate_ne hk))]
  refine he.trans (le_trans (b := C * |(k : ℝ)| / Real.log T * |(k : ℝ)|) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (rate_lower k) (by positivity)))
  rw [← sq_abs (omega α k), omega_abs ha]
  unfold C
  ring

theorem horizontal_vanish {α : ℝ} (ha : 0 < α) (k : ℤ) :
    Tendsto (fun T => horizontalMode α T k) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := horizontal_band ha
  refine squeeze_zero_norm' ?_ (show Tendsto (fun T => C * |(k : ℝ)| / Real.log T) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_ge_atTop
    (8 * |omega α k|))] with T ht hu
  exact ht k (by linarith)

/-- The signed Landau discrepancy with the prescribed profile removed. -/
def weightedError (α : ℝ) (G : ℝ → ℝ) (T : ℝ) (k : ℤ) :=
  pair (centered α G T) (wave k) - horizontalMode α T k

theorem weighted_exact {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hg : Continuous G)
    (T : ℝ) {k : ℤ} (hk : k ≠ 0) :
    weightedError α G T k = weightedMode α T k - pair G (wave k) := by
  rw [weightedError, pair_centered α T hg (wave_cont k), int_wave, if_neg hk, mul_zero,
    sub_zero, mode_exact ha T hk]
  ring

theorem weighted_limit {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hg : Profile α G) (k : ℤ) :
    Tendsto (fun T => weightedError α G T k) atTop (𝓝 0) := by
  simpa only [weightedError, sub_zero] using (wave_test ha hg k).sub (horizontal_vanish ha k)

theorem weighted_majorant {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hg : Profile α G) :
    ∃ g : ℤ → ℝ, Summable g ∧ (∀ k, 0 ≤ g k) ∧ ∀ T : ℝ, 1 < T →
      ∀ k : ℤ, k ≠ 0 → |omega α k| ≤ Real.log T / 4 → ‖weightedError α G T k‖ ≤ g k := by
  have hp : 0 < 2 * Real.pi * α := by positivity
  obtain ⟨A, hA, hs⟩ := landau_exp_band hp
  let g := fun k : ℤ => A * Real.exp (-(2 * Real.pi * α / 4) * |(k : ℝ)|)
  have hsum : Summable g :=
    (mode_tail_summable (by positivity : 0 < 2 * Real.pi * α / 4)).mul_left A
  refine ⟨fun k => g k + g k, hsum.add hsum, fun k => by unfold g; positivity, ?_⟩
  intro T ht k hk hb
  have hk' : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hl : 2 * Real.pi * α ≤ |omega α k| := by
    rw [omega_abs ha]
    exact le_mul_of_one_le_right hp.le hk'
  have hw (t : ℝ) (ht' : 1 < t) (hb' : |omega α k| ≤ Real.log t / 4) :
      ‖weightedMode α t k‖ ≤ g k := by
    have ht0 : 0 < t := by linarith
    rw [weightedMode, norm_div, norm_neg, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht0]
    refine (div_le_self (by positivity) (hk'.trans (rate_lower k))).trans
      ((div_le_iff₀ ht0).mpr ((hs t _ ht' hl hb').trans_eq ?_))
    rw [omega_abs ha,
      show -(2 * Real.pi * α * |(k : ℝ)|) / 4 = -(2 * Real.pi * α / 4) * |(k : ℝ)| by ring]
    unfold g
    ring
  have hlim : Tendsto (fun t => weightedMode α t k) atTop (𝓝 (pair G (wave k))) := by
    have he := (weighted_limit ha hg k).add_const (pair G (wave k))
    simp only [weighted_exact ha hg.cont _ hk, sub_add_cancel, zero_add] at he
    exact he
  have hp' : ‖pair G (wave k)‖ ≤ g k := by
    apply le_of_tendsto hlim.norm
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 * |omega α k|))] with t h1 h2
    exact hw t h1 (by linarith)
  rw [weighted_exact ha hg.cont _ hk]
  exact (norm_sub_le _ _).trans (add_le_add (hw T ht hb) hp')

/-- Any moving finite family of nonzero integer harmonics is allowed. -/
theorem weighted_band_zero {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hg : Profile α G)
    {J : ℝ → Finset ℤ} (hb : ∀ᶠ T in atTop, ∀ k ∈ J T, k ≠ 0 ∧ |omega α k| ≤ Real.log T / 4) :
    Tendsto (fun T => ∑ k ∈ J T, ‖weightedError α G T k‖) atTop (𝓝 0) := by
  obtain ⟨g, hs, hg0, hm⟩ := weighted_majorant ha hg
  let f (T : ℝ) (k : ℤ) := if k ∈ J T then ‖weightedError α G T k‖ else 0
  have hf (k : ℤ) : Tendsto (fun T => f T k) atTop (𝓝 0) := by
    refine squeeze_zero (fun T => by unfold f; split <;> simp)
      (fun T => show f T k ≤ ‖weightedError α G T k‖ by unfold f; split <;> simp) ?_
    simpa using (weighted_limit ha hg k).norm
  have hbound : ∀ᶠ T in atTop, ∀ k : ℤ, ‖f T k‖ ≤ g k := by
    filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with T hT ht
    intro k
    unfold f
    split
    · rename_i hk
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hm T ht k (hT k hk).1 (hT k hk).2
    simpa using hg0 k
  have hts := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hs hf hbound
  have he (T : ℝ) : ∑' k, f T k = ∑ k ∈ J T, ‖weightedError α G T k‖ := by
    rw [tsum_eq_sum (s := J T) (fun k hk => by simp [f, hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [f, hk]
  simpa only [he, tsum_zero] using hts

end RiemannResearch.Analysis.FZInterval
