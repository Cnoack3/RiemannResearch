import RiemannResearch.Analysis.FMZRealFrequencyEnvelope
import RiemannResearch.Analysis.FMZWeightedRow
import RiemannResearch.Analysis.FMZSmallFrequencyNecessity

/-!
# Dual bounds for nearly constant real frequencies

Cauchy–Schwarz bounds the contribution of a punctured frequency window.
At the reciprocal height the same modes give a lower bound on the exact
signed operator norm. The clipped part of the dual row vanishes.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

def clippedRowMass {d : ℕ} (v : Mode d → ℝ) (b T : ℝ) :=
  ∑' k, (min ‖signedMode T (v k)‖ b) ^ 2 / weight k

private theorem summable_clippedRow {d : ℕ} (v : Mode d → ℝ) {b : ℝ} (hb : 0 ≤ b) (T : ℝ) :
    Summable fun k => (min ‖signedMode T (v k)‖ b) ^ 2 / weight k := by
  apply ((inverse_summable d).mul_left (b ^ 2)).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (weight_pos k).le), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min (norm_nonneg _) hb) (min_le_right ..) 2)
    (inv_nonneg.mpr (weight_pos k).le)

theorem clippedMass_le_dual {d : ℕ} (a : Mode d → ℂ) (ha : Summable (energy a))
    (v : Mode d → ℝ) {b : ℝ} (hb : 0 ≤ b) (T : ℝ) :
    clippedMass a v b T ≤ energyNorm a * Real.sqrt (clippedRowMass v b T) :=
  weighted_tsum_bound _ _ weight weight_pos (fun k => mul_nonneg (norm_nonneg _) (le_min (norm_nonneg _) hb))
    ha (summable_clippedRow v hb T)

theorem clippedRowMass_tendsto_zero {d : ℕ} (v : Mode d → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (clippedRowMass v b) atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => ∑' k, (min ‖signedMode T (v k)‖ b) ^ 2 / weight k)
      atTop (𝓝 (∑' _k : Mode d, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence ((inverse_summable d).mul_left (b ^ 2))
    · intro k
      have h0 : Tendsto (fun T : ℝ => ‖signedMode T (v k)‖) atTop (𝓝 0) := by
        simpa [signedMode] using ((ordinateMode_limit (v k)).sub_const (mainMode (v k))).norm
      simpa only [min_eq_left hb, zero_pow (by decide : 2 ≠ 0), zero_div] using
        (((h0.min (tendsto_const_nhds (x := b))).pow 2).div_const (weight k))
    · apply Eventually.of_forall; intro T k
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (weight_pos k).le), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min (norm_nonneg _) hb) (min_le_right ..) 2)
        (inv_nonneg.mpr (weight_pos k).le)
  unfold clippedRowMass
  simpa only [tsum_zero] using ht

theorem nearZeroMass_le_dual {d : ℕ} (a : Mode d → ℂ) (ha : Summable (energy a))
    (v : Mode d → ℝ) (X : ℝ) :
    nearZeroMass v (fun k => ‖a k‖) X ≤ energyNorm a * Real.sqrt (smallFrequencyInverseMass v X) := by
  classical
  let P := fun k => 0 < |v k| ∧ |v k| ≤ Real.exp (-X)
  let q := fun k => if P k then (1 : ℝ) else 0
  have hq (k) : 0 ≤ q k := by dsimp [q]; split_ifs <;> norm_num
  have hmass (k) : (q k) ^ 2 / weight k = (if P k then (weight k)⁻¹ else 0) := by
    dsimp [q]; split_ifs <;> simp [one_div]
  have hs : Summable fun k => (q k) ^ 2 / weight k := by
    apply (inverse_summable d).of_norm_bounded
    intro k; rw [hmass]; split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos (weight_pos k),
      inv_nonneg.mpr (weight_pos k).le]
  have h := weighted_tsum_bound (fun k => ‖a k‖) q weight weight_pos
    (fun k => mul_nonneg (norm_nonneg _) (hq k)) ha hs
  have hpoint (k) : ‖a k‖ * q k = if P k then ‖a k‖ else 0 := by dsimp [q]; split_ifs <;> simp
  simp_rw [hpoint, hmass] at h
  exact h

/-- Lower bound on the *signed* row for any frequency map. The constant is
independent of the dimension and direction. -/
theorem eventually_small_mass_le_signed_row :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ {d : ℕ} (v : Mode d → ℝ),
      c * (X ^ 2 * smallFrequencyInverseMass v X) ≤ rowMass (Real.exp X) v weight := by
  obtain ⟨s, hs, he⟩ := exists_ordinate_small_frequency_lower
  let b := 1 / (Real.pi * Real.exp 1)
  let c := s / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c ^ 2, sq_pos_of_pos hc, ?_⟩
  filter_upwards [he, eventually_ge_atTop (b / c), eventually_ge_atTop (0 : ℝ)] with X hmod hX hX0 d v
  have hb : b ≤ c * X := by simpa only [mul_comm] using (div_le_iff₀ hc).1 hX
  have hst := summable_signed_dual (Real.exp_pos X) v weight weight_pos (inverse_summable d)
  change c ^ 2 * (X ^ 2 * ∑' k, (if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then (weight k)⁻¹ else 0)) ≤ _
  rw [← mul_assoc, ← tsum_mul_left]
  apply Real.tsum_le_of_sum_le
  · intro k
    change 0 ≤ c ^ 2 * X ^ 2 * (if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then (weight k)⁻¹ else 0)
    split_ifs <;> first | positivity | exact mul_nonneg (by positivity) (inv_nonneg.mpr (weight_pos _).le)
  · intro t
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (hst.sum_le_tsum t (fun k _ => div_nonneg (sq_nonneg _) (weight_pos k).le))
    change c ^ 2 * X ^ 2 * (if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then (weight k)⁻¹ else 0) ≤
      ‖signedMode (Real.exp X) (v k)‖ ^ 2 / weight k
    split_ifs with hk
    · have hupper : ‖ordinateMode (Real.exp X) (v k)‖ ≤ ‖signedMode (Real.exp X) (v k)‖ + b := by
        calc
          _ = ‖signedMode (Real.exp X) (v k) + mainMode (v k)‖ := by simp [signedMode]
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_mainMode_le _))
      have hl : c * X ≤ ‖signedMode (Real.exp X) (v k)‖ := by
        have htwo : 2 * c = s := by dsimp [c]; ring
        have hh := hmod _ hk.1 hk.2
        rw [← htwo] at hh
        linarith only [hh, hupper, hb]
      rw [← mul_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc.le hX0) hl 2)
        (inv_nonneg.mpr (weight_pos k).le)
    · simp [div_nonneg (sq_nonneg _) (weight_pos k).le]

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
