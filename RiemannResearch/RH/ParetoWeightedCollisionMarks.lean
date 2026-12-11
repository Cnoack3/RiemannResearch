import RiemannResearch.Analysis.WeightedCollisionRates
import RiemannResearch.Analysis.ActualZeroReciprocalNumerics
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.RH.SparseParetoZeroMarks
import RiemannResearch.RH.ParetoHorizontalZeroBridge
import RiemannResearch.RH.MellinDPPIntensity

/-! # Comparing the actual marked determinant with weighted collisions

At the macroscopic sampling points γ/T the conductor-two feature is
uniformly separated from zero. We use the reciprocal zero sum to check
this on the whole closed unit interval. The comparison keeps the same
cutoff, occurrence measure and rank-one hole parameter on both sides.
-/
noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis
open ActualZeroOrdinate ActualZeroCoshMass ActualZeroHorizontalEnergy
open ActualZeroReciprocalConstant PrimeCountingWindow MontgomeryLocalMass
open RiemannResearch.RH.ParetoHorizontalZeroBridge
open MellinFrequency

/-- No zero can have |Im ρ| ≤ 4. Even its single ordinate term would
cost at least 1/17 in the reciprocal sum. -/
theorem four_lt_abs_im_of_zero {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    4 < |ρ.im| := by
  let z : ActualZero := ⟨ρ, hz⟩
  have hm : (1 : ℝ) ≤ zeroMult ρ := by exact_mod_cast zetaSeam.one_le_mult ρ hz
  have ht : 1 / (1 + ρ.im ^ 2) ≤ ordinateInverseSquareTerm z :=
    div_le_div_of_nonneg_right hm (by positivity)
  have hs := (ordinateInverseSquareTerm_summable.sum_le_tsum
    ({z} : Finset ActualZero) (fun w _ => ordinateInverseSquareTerm_nonneg w)).trans
    ordinateInverseSquareSum_le_constant
  rw [Finset.sum_singleton] at hs
  have h := (div_lt_iff₀ (show 0 < 1 + ρ.im ^ 2 by positivity)).mp
    (ht.trans_lt (hs.trans_lt reciprocalConstant_lt_one_div_seventeen))
  by_contra! hle
  have hp := pow_le_pow_left₀ (abs_nonneg ρ.im) hle 2
  rw [sq_abs] at hp
  linarith

theorem first_feature_ne_zero_on_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    feature 0 x ≠ 0 := by
  have hz : riemannZeta (criticalPoint x) ≠ 0 := by
    intro he
    have hρ : IsNontrivialZero (criticalPoint x) :=
      ⟨he, by norm_num, by norm_num⟩
    have hi := four_lt_abs_im_of_zero hρ
    have him : (criticalPoint x).im = x := by simp [criticalPoint]
    rw [him, abs_of_nonneg hx.1] at hi
    linarith [hx.2]
  have he : zetaEnvelope x ≠ 0 := div_ne_zero hz (criticalPoint_ne_zero x)
  rw [feature, index_zero, modeFeature_zero_formula]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))).ne'))
    (mul_ne_zero he (residueSymbol_zero_ne_zero x))

theorem first_feature_unit_bounds :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      m ≤ ‖feature 0 x‖ ^ 2 ∧ ‖feature 0 x‖ ^ 2 ≤ M := by
  have hc : Continuous (fun x => ‖feature 0 x‖ ^ 2) :=
    (modeFeature_continuous (index 0)).norm.pow 2
  have hn : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hn hc.continuousOn
  exact ⟨_, _, sq_pos_of_pos (norm_pos_iff.mpr (first_feature_ne_zero_on_unit ha)),
    sq_pos_of_pos (norm_pos_iff.mpr (first_feature_ne_zero_on_unit hb)),
    fun _ hx => ⟨hmin hx, hmax hx⟩⟩

/-- Uniform two-sided constants for the unnormalized rank-one mark. -/
theorem markedMass_horizontal_bounds {u : ℝ} (hu : u ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ T : ℝ, 0 < T →
      a * horizontalEnergy T ≤ markedMass T u ∧ markedMass T u ≤ b * horizontalEnergy T := by
  obtain ⟨m,M,hm,hM,hf⟩ := first_feature_unit_bounds
  refine ⟨m * (u^2 / 2), M * (u^2 * Real.exp (|u| / 2)), by positivity, by positivity, ?_⟩
  intro T hT
  have harg (ρ : ℂ) (hρ : ρ ∈ cutoff T) : ρ.im / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mem_cutoff.mp hρ).2.1.le hT.le, (div_le_one hT).mpr (mem_cutoff.mp hρ).2.2⟩
  constructor
  · rw [mul_comm _ (horizontalEnergy T), horizontalEnergy, ← realSum_mul_const, markedMass]
    apply realSum_mono
    intro ρ hρ
    calc
      _ = (u * (ρ.re - 1 / 2)) ^ 2 / 2 * m := by ring
      _ ≤ _ := mul_le_mul (Real.sq_div_two_le_cosh_sub_one _)
        (hf _ (harg ρ hρ)).1 hm.le (coshDefect_nonneg u ρ)
  · calc
      _ ≤ M * coshMass T u := by
        rw [mul_comm M, coshMass, ← realSum_mul_const, markedMass]
        exact realSum_mono T _ _ fun ρ hρ =>
          mul_le_mul_of_nonneg_left (hf _ (harg ρ hρ)).2 (coshDefect_nonneg u ρ)
      _ ≤ M * ((u^2 * Real.exp (|u| / 2)) * horizontalEnergy T) :=
        mul_le_mul_of_nonneg_left ((coshMass_le_horizontalEnergy_sharp T u).trans
          (mul_le_mul_of_nonneg_right (sharp_coefficient_le_exponential u)
            (horizontalEnergy_nonneg T))) hM.le
      _ = _ := by ring

/-- The left inequality costs one row bound. The other direction uses
every reflected pair, with no logarithmic factor. -/
theorem scaled_determinant_weighted_bounds {u : ℝ} (hu : u ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ T : ℝ, 0 < T →
      let D := (2 * Real.pi * (Ncount 0 T : ℝ)) * ((occurrenceDet 1 T (-1) 1).re -
        (occurrenceDet 1 T (-1) (fun ρ => Real.cosh (u * (ρ.re - 1 / 2)))).re)
      a * weightedCollisions T ≤ Real.log (T+3) * D ∧ D ≤ b * weightedCollisions T := by
  obtain ⟨m,M,hm,hM,hb⟩ := markedMass_horizontal_bounds hu
  obtain ⟨B,hB,hr⟩ := exists_actual_cauchy_row_bound
  refine ⟨m / (2*B), M, by positivity, hM, ?_⟩
  intro T hT
  dsimp only
  rw [scaled_marked_difference]
  have hlog : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  constructor
  · calc
      _ ≤ m / (2*B) * ((2 * (B * Real.log (T+3))) * horizontalEnergy T) :=
        mul_le_mul_of_nonneg_left (weightedCollisions_le_rows T (fun _ => hr T hT.le _))
          (by positivity)
      _ = Real.log (T+3) * (m * horizontalEnergy T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb T hT).1 hlog
  · exact (hb T hT).2.trans (mul_le_mul_of_nonneg_left
      (horizontalEnergy_le_weightedCollisions T) hM.le)

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
