import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeGapBlocks
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.AriasRodgersPrimeRanks
import RiemannResearch.Analysis.CriticalPrimeGapEnergy
import RiemannResearch.Analysis.OrdinateLagPhase
import RiemannResearch.Analysis.GapBlockEquicontinuity
import Mathlib.Analysis.Complex.Exponential

/-!
# Fourier tests from inverse-logarithmic phases anchored at actual zero occurrences

The phase of each ordinate is exp(i γ / log T). Divide consecutive phases
inside a genuine block of labels. Integer powers of these quotients resolve
mean-spacing tests at orders proportional to (log T)². Below that order the
tests converge to one. The finite estimates use the telescoping gap sum.
Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441, Theorem 2(iv)
and §5.2 describe the sine Palm target for anchored unfolded spacings.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.InverseLogAnchoredGapTests
open ActualZeroOrdinate ActualInfinitePrimeTorus ThreePrimeFirstGap AriasRodgersSpacing

/-- Quotient of the successor phase by the anchor phase. -/
def phaseRatio (T : ℝ) (j : ℕ) : ℂ :=
  OrdinateLagPhase.phase (Real.log T)⁻¹ (cutoffOrdinate T (j + 1)) /
    OrdinateLagPhase.phase (Real.log T)⁻¹ (cutoffOrdinate T j)

theorem phaseRatio_zpow (T : ℝ) (j : ℕ) (k : ℤ) :
    phaseRatio T j ^ k =
      OrdinateLagPhase.phase 1 ((k : ℝ) * (Real.log T)⁻¹ * cutoffGap T j) := by
  simp only [phaseRatio, OrdinateLagPhase.phase, cutoffGap, one_mul,
    ← Complex.exp_sub, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- The denominator counts all occurrences, and every contributing block lies in the cutoff. -/
def ratioBlock (T : ℝ) {d : ℕ} (k : Fin d → ℤ) : ℂ :=
  (∑ j ∈ Finset.range (Ncount 0 T - d), ∏ r : Fin d, phaseRatio T (j + r.val) ^ k r) /
    (Ncount 0 T : ℂ)

theorem ratioBlock_eq_gapBlockTransform (T : ℝ) {d : ℕ} (k : Fin d → ℤ) :
    ratioBlock T k = gapBlockTransform T (fun r => (k r : ℝ) * (Real.log T)⁻¹) := by
  unfold ratioBlock gapBlockTransform
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [phaseRatio_zpow]
  simp only [OrdinateLagPhase.phase, one_mul, Complex.ofReal_sum, Finset.mul_sum,
    Complex.exp_sum]

/-- Nearest integer powers for testing a block of gaps in units of the mean spacing. -/
def roundedRatioBlock (T : ℝ) {d : ℕ} (ξ : Fin d → ℝ) : ℂ :=
  ratioBlock T (fun r => roundedOrder (Real.log T)⁻¹ ((Real.log T / (2 * Real.pi)) * ξ r))

theorem roundedRatioBlock_error {T : ℝ} (hT : 1 < T) {d : ℕ} (ξ : Fin d → ℝ) :
    ‖roundedRatioBlock T ξ -
      gapBlockTransform T (fun r => (Real.log T / (2 * Real.pi)) * ξ r)‖ ≤
      ((d : ℝ) * ((Real.log T)⁻¹ / 2)) * (T / (Ncount 0 T : ℝ)) := by
  have ht : 0 ≤ T := le_trans zero_le_one hT.le
  rw [roundedRatioBlock, ratioBlock_eq_gapBlockTransform]
  apply (gapBlockTransform_lipschitz ht _ _).trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg ht (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _r : Fin d, (Real.log T)⁻¹ / 2 :=
      Finset.sum_le_sum fun r _ => roundedOrder_error (inv_pos.mpr (Real.log_pos hT)) _
    _ = _ := by simp

theorem tendsto_roundedRatioBlock_iff {d : ℕ} (ξ : ℝ → Fin d → ℝ) (z : ℂ) :
    Tendsto (fun T => roundedRatioBlock T (ξ T)) atTop (𝓝 z) ↔
      Tendsto (fun T => gapBlockTransform T
        (fun r => (Real.log T / (2 * Real.pi)) * ξ T r)) atTop (𝓝 z) := by
  have hi : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hb := (((hi.div_const 2).const_mul (d : ℝ)).mul tendsto_height_div_zero_count)
  simp only [zero_div, mul_zero] at hb
  have hd : Tendsto (fun T : ℝ => roundedRatioBlock T (ξ T) -
      gapBlockTransform T (fun r => (Real.log T / (2 * Real.pi)) * ξ T r)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact roundedRatioBlock_error hT (ξ T)
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hd
  · intro h
    simpa only [sub_add_cancel, zero_add] using hd.add h

private theorem fixedFraction_tendsto (d : ℕ) :
    Tendsto (fun T => validFraction T d) atTop (𝓝 1) :=
  validFraction_tendsto (fun _ : ℝ => d) (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)

private theorem tendsto_roundedRatioBlock_iff_valid {d : ℕ} (ξ : Fin d → ℝ) (z : ℂ) :
    Tendsto (fun T => roundedRatioBlock T ξ) atTop (𝓝 z) ↔
      Tendsto (fun T => validBlockTransform T
        (fun r => (Real.log T / (2 * Real.pi)) * ξ r)) atTop (𝓝 z) := by
  let u (T : ℝ) := fun r => (Real.log T / (2 * Real.pi)) * ξ r
  rw [tendsto_roundedRatioBlock_iff (fun _ => ξ) z]
  have hf := fixedFraction_tendsto d
  have hc : Tendsto (fun T : ℝ => (validFraction T d : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hf
  have hev := valid_eventually (fun _ => d) hf
  change Tendsto (fun T => gapBlockTransform T (u T)) atTop (𝓝 z) ↔
    Tendsto (fun T => validBlockTransform T (u T)) atTop (𝓝 z)
  constructor
  · intro h
    have hdiv := h.div hc (by norm_num : (1 : ℂ) ≠ 0)
    rw [div_one] at hdiv
    apply hdiv.congr'
    filter_upwards [hev] with T hJ
    exact (validBlockTransform_eq (by omega) (u T)).symm
  · intro h
    have hm := h.mul hc
    rw [mul_one] at hm
    apply hm.congr'
    filter_upwards [hev] with T hJ
    have hd : d < Ncount 0 T := by omega
    have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hd
    have hj : 0 < ((Ncount 0 T - d : ℕ) : ℝ) := by exact_mod_cast hJ
    have hp : 0 < validFraction T d := div_pos hj hN
    have hn : (validFraction T d : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    change validBlockTransform T (u T) * (validFraction T d : ℂ) = gapBlockTransform T (u T)
    rw [validBlockTransform_eq hd, div_mul_cancel₀ _ hn]

/-- For any proposed joint gap law, the critical integer harmonics of the
inverse-log ratios give an equivalent convergence test on all genuine blocks. -/
theorem unfoldedBlockLaw_iff_roundedRatioBlock (d : ℕ)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun T => unfoldedBlockLaw T d) atTop (𝓝 μ) ↔
      ∀ ξ : EuclideanSpace ℝ (Fin d), Tendsto (fun T => roundedRatioBlock T (fun r => ξ r))
        atTop (𝓝 (charFun (μ : Measure _) ξ)) := by
  constructor
  · intro h ξ
    apply (tendsto_roundedRatioBlock_iff_valid (fun r => ξ r) _).2
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro T hT
    exact (unfoldedBlockLaw_tendsto_iff d T hT μ).1 (h.comp hT) ξ
  · intro h
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro T hT
    apply (unfoldedBlockLaw_tendsto_iff d T hT μ).2
    intro ξ
    exact ((tendsto_roundedRatioBlock_iff_valid (fun r => ξ r) _).1 (h ξ)).comp hT

/-- A countable family suffices for any proposed joint law, including
singular laws. Equicontinuity is used on the unrounded genuine-block
transforms, so no continuity of integer rounding is required. -/
theorem unfoldedBlockLaw_iff_rational_roundedRatios (d : ℕ)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun T => unfoldedBlockLaw T d) atTop (𝓝 μ) ↔
      ∀ q : Fin d → ℚ, Tendsto (fun T => roundedRatioBlock T (fun r => (q r : ℝ)))
        atTop (𝓝 (charFun (μ : Measure _) (WithLp.toLp 2 (fun r => (q r : ℝ))))) := by
  rw [unfoldedBlockLaw_iff_roundedRatioBlock]
  constructor
  · intro h q
    exact h (WithLp.toLp 2 (fun r => (q r : ℝ)))
  intro h
  let castVec : (Fin d → ℚ) → Fin d → ℝ := fun q i => q i
  have hD : DenseRange castVec :=
    DenseRange.piMap (f := fun _ : Fin d => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  let φ : (Fin d → ℝ) → ℂ := fun ξ => charFun (μ : Measure _) (WithLp.toLp 2 ξ)
  have hφ : Continuous φ := by
    exact continuous_charFun.comp (by fun_prop : Continuous
      (fun ξ : Fin d → ℝ => (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))))
  have hall : ∀ ξ : Fin d → ℝ, Tendsto (fun T => GapBlockEquicontinuity.unfolded T ξ)
      atTop (𝓝 (φ ξ)) := by
    apply GapBlockEquicontinuity.tendsto_of_dense (Set.range castVec) hD φ hφ
    rintro _ ⟨q, rfl⟩
    exact (tendsto_roundedRatioBlock_iff_valid (castVec q) _).mp (h q)
  intro ξ
  exact (tendsto_roundedRatioBlock_iff_valid (fun r => ξ r) _).mpr (hall (fun r => ξ r))

theorem ratioBlock_subcritical_bound {T : ℝ} (hT : 1 < T) {d : ℕ} (k : Fin d → ℤ) :
    ‖ratioBlock T k - (validFraction T d : ℂ)‖ ≤
      ((∑ r, |(k r : ℝ)|) * (Real.log T)⁻¹) * (T / (Ncount 0 T : ℝ)) := by
  have hz : gapBlockTransform T (fun _ : Fin d => (0 : ℝ)) = (validFraction T d : ℂ) := by
    simp [gapBlockTransform, OrdinateLagPhase.phase, validFraction, Complex.ofReal_div]
  rw [ratioBlock_eq_gapBlockTransform, ← hz]
  simpa only [sub_zero, abs_mul, abs_of_nonneg (inv_pos.mpr (Real.log_pos hT)).le,
    ← Finset.sum_mul] using
    (gapBlockTransform_lipschitz (le_trans zero_le_one hT.le)
      (fun r => (k r : ℝ) * (Real.log T)⁻¹) (fun _ : Fin d => (0 : ℝ)))

theorem ratioBlock_tendsto_one_of_subcritical {d : ℕ} (k : ℝ → Fin d → ℤ)
    (hk : Tendsto (fun T : ℝ => (∑ r, |(k T r : ℝ)|) / (Real.log T) ^ 2)
      atTop (𝓝 0)) : Tendsto (fun T => ratioBlock T (k T)) atTop (𝓝 1) := by
  have hb := (hk.div tendsto_count_div_mainTerm (by norm_num : (1 : ℝ) ≠ 0)).mul_const
    (2 * Real.pi)
  simp only [zero_div, zero_mul] at hb
  have hd : Tendsto (fun T : ℝ => ratioBlock T (k T) - (validFraction T d : ℂ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
    have hpos : 0 < T := lt_trans zero_lt_one hT
    have hlog := Real.log_pos hT
    have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
    apply (ratioBlock_subcritical_bound hT (k T)).trans_eq
    dsimp only [Pi.div_apply, Pi.mul_apply]
    field_simp [hpos.ne', hlog.ne', hn.ne', Real.pi_ne_zero]
  have hv := fixedFraction_tendsto d
  have hc : Tendsto (fun T : ℝ => (validFraction T d : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hv
  simpa only [sub_add_cancel, zero_add] using hd.add hc

/-- Every choice of subcritical powers misses some first-gap sine Palm Fourier value. -/
theorem exists_firstPalm_frequency_missed {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) (orders : ℝ → ℝ → Fin 1 → ℤ)
    (hk : ∀ ξ : ℝ, Tendsto (fun T : ℝ => (∑ r, |(orders ξ T r : ℝ)|) / (Real.log T) ^ 2)
      atTop (𝓝 0)) :
    ∃ ξ : ℝ, ¬ Tendsto (fun T => ratioBlock T (orders ξ T)) atTop
      (𝓝 (charFun (firstPalmLaw P : Measure ℝ) ξ)) := by
  obtain ⟨ξ, hξ⟩ := AriasRodgersPrimeRanks.exists_firstPalm_frequency_ne_one hP
  exact ⟨ξ, fun h => hξ (tendsto_nhds_unique h (ratioBlock_tendsto_one_of_subcritical _ (hk ξ)))⟩

/-- info: 'RiemannResearch.Analysis.InverseLogAnchoredGapTests.unfoldedBlockLaw_iff_roundedRatioBlock' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedBlockLaw_iff_roundedRatioBlock

/-- info: 'RiemannResearch.Analysis.InverseLogAnchoredGapTests.exists_firstPalm_frequency_missed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_firstPalm_frequency_missed

/-- info:
'RiemannResearch.Analysis.InverseLogAnchoredGapTests.unfoldedBlockLaw_iff_rational_roundedRatios'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedBlockLaw_iff_rational_roundedRatios

end RiemannResearch.Analysis.InverseLogAnchoredGapTests
