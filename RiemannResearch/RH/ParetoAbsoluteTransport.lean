import RiemannResearch.RH.ParetoReflectedTransport
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.RH.LegalTailGUEWindow

/-! # The absolute Pareto transport criterion for actual zeta zeros

The positive contribution of physical site two gives a quantitative floor
for a reflected pair with its analytic multiplicity. Cofinal smallness of the
full, unnormalized optimal quadratic cost is equivalent to RH. The result is
an equivalence and does not assume a zeta pair-correlation conjecture.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators ENNReal
namespace RiemannResearch.Analysis.ActualParetoTransport
open ActualZeroOrdinate ActualZeroCoshMass
open RiemannResearch.RH.Pareto RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.RH.Pareto.PrimePowerSchur

/-- The contribution of the single physical coordinate n=2, with P(2)=1/6. -/
def primeTwoCharge (ρ : ℂ) : ℝ :=
  (coshDefect (Real.log 2) ρ)^2 / 6

def primeTwoEnergy (T : ℝ) : ℝ :=
  realSum T primeTwoCharge

theorem primeTwoCharge_nonneg (ρ : ℂ) : 0 ≤ primeTwoCharge ρ := by
  unfold primeTwoCharge
  positivity

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem primeTwoCharge_pos {ρ : ℂ} (hρ : ρ.re ≠ 1 / 2) :
    0 < primeTwoCharge ρ := by
  have h := coshDefect_pos log_two_pos.ne' hρ
  exact div_pos (sq_pos_of_pos h) (by norm_num)

theorem primeTwoEnergy_nonneg (T : ℝ) : 0 ≤ primeTwoEnergy T :=
  realSum_nonneg T _ (fun ρ _ => primeTwoCharge_nonneg ρ)

theorem primeTwoEnergy_monotone : Monotone primeTwoEnergy := by
  intro S T hST
  unfold primeTwoEnergy realSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (cutoff_subset_of_le hST)
  intro ρ _ _
  exact mul_nonneg (Nat.cast_nonneg _) (primeTwoCharge_nonneg ρ)

theorem primeTwoEnergy_eq_zero_iff (T : ℝ) :
    primeTwoEnergy T = 0 ↔ ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  constructor
  · intro h ρ hρ
    by_contra hne
    have hm : (0 : ℝ) < (zeroMult ρ : ℝ) := by exact_mod_cast multiplicity_pos hρ
    have hpos := mul_pos hm (primeTwoCharge_pos hne)
    have hle : (zeroMult ρ : ℝ) * primeTwoCharge ρ ≤ primeTwoEnergy T := by
      unfold primeTwoEnergy realSum
      exact Finset.single_le_sum (fun z _ =>
        mul_nonneg (Nat.cast_nonneg _) (primeTwoCharge_nonneg z)) hρ
    linarith
  · intro hall
    unfold primeTwoEnergy realSum
    apply Finset.sum_eq_zero
    intro ρ hρ
    simp [primeTwoCharge, coshDefect, hall ρ hρ]

theorem primeTwoCharge_reflect (ρ : ℂ) :
    primeTwoCharge (reflect ρ) = primeTwoCharge ρ := by
  unfold primeTwoCharge coshDefect
  rw [reflect_re, show Real.log 2 * (1 - ρ.re - 1/2) =
    -(Real.log 2 * (ρ.re - 1/2)) by ring, Real.cosh_neg]

/-- A pair of distinct reflected roots of multiplicity m contributes
m/3 times the squared site-two cosh defect at every cutoff containing it. -/
theorem reflected_pair_primeTwo_floor {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ cutoff T) (hoff : ρ.re ≠ 1 / 2) :
    (zeroMult ρ : ℝ) / 3 * (coshDefect (Real.log 2) ρ)^2 ≤ primeTwoEnergy T := by
  classical
  have hne : ρ ≠ reflect ρ := by
    intro he
    have hre := congrArg Complex.re he
    rw [reflect_re] at hre
    exact hoff (by linarith)
  have hsub : ({ρ, reflect ρ} : Finset ℂ) ⊆ cutoff T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hρ
    · exact reflect_mem hρ
  have hs : (∑ z ∈ ({ρ, reflect ρ} : Finset ℂ), (zeroMult z : ℝ) * primeTwoCharge z)
      ≤ primeTwoEnergy T := by
    unfold primeTwoEnergy realSum
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (primeTwoCharge_nonneg z))
  have hm := zetaSeam.mult_reflect ρ (mem_cutoff.mp hρ).1
  simp only [Finset.sum_insert (by simpa using hne : ρ ∉ ({reflect ρ} : Finset ℂ)),
    Finset.sum_singleton, hm, primeTwoCharge_reflect] at hs
  unfold primeTwoCharge at hs
  linarith only [hs]

/-- One coordinate bounds the full radial cost of the optimal match. -/
theorem primeTwoCharge_le_radial (ρ : ℂ) :
    ENNReal.ofReal (primeTwoCharge ρ) ≤ radialCost (rootAmplitude ρ) := by
  have h : ENNReal.ofReal (paretoWeight 1 * (rootAmplitude ρ 1 - 1)^2) ≤
      ∑' n : ℕ, ENNReal.ofReal (paretoWeight n * (rootAmplitude ρ n - 1)^2) := ENNReal.le_tsum 1
  have hterm : paretoWeight 1 * (rootAmplitude ρ 1 - 1)^2 = primeTwoCharge ρ := by
    norm_num [paretoWeight, rootAmplitude, primeTwoCharge, coshDefect] <;> ring
  simpa only [hterm, radialCost] using h

theorem primeTwoEnergy_le_cumulative (T : ℝ) :
    ENNReal.ofReal (primeTwoEnergy T) ≤ actualCumulativeCost T := by
  classical
  unfold primeTwoEnergy actualCumulativeCost
  rw [realSum_eq_copies, ENNReal.ofReal_sum_of_nonneg (fun i _ => primeTwoCharge_nonneg i.1.1)]
  exact Finset.sum_le_sum (fun i _ => primeTwoCharge_le_radial i.1.1)

theorem reflected_pair_cumulative_floor {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ cutoff T) (hoff : ρ.re ≠ 1 / 2) :
    ENNReal.ofReal ((zeroMult ρ : ℝ) / 3 * (coshDefect (Real.log 2) ρ)^2)
      ≤ actualCumulativeCost T :=
  (ENNReal.ofReal_le_ofReal (reflected_pair_primeTwo_floor hρ hoff)).trans
    (primeTwoEnergy_le_cumulative T)

theorem cofinal_primeTwoEnergy_small_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ primeTwoEnergy T < ε) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    have hzero (B : ℝ) : primeTwoEnergy B = 0 := by
      apply le_antisymm _ (primeTwoEnergy_nonneg B)
      by_contra! hp
      obtain ⟨T, hT, hsmall⟩ := h (primeTwoEnergy B) hp B
      exact (not_lt_of_ge (primeTwoEnergy_monotone hT)) hsmall
    apply cofinal_sineRootGaussianTest_iff_RH.mp
    apply Filter.Eventually.frequently
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
    exact (sineRootGaussian_finite_iff hT hN).mpr
      ((primeTwoEnergy_eq_zero_iff T).mp (hzero T))
  · intro hRH ε hε B
    have he := (primeTwoEnergy_eq_zero_iff B).mpr
      (fun ρ hρ => RH_implies_on_line hRH (mem_cutoff.mp hρ).1)
    exact ⟨B, le_rfl, by simpa only [he] using hε⟩

theorem cumulativeCost_eq_zero_of_RH (hRH : RiemannHypothesis) (T : ℝ) :
    actualCumulativeCost T = 0 := by
  classical
  unfold actualCumulativeCost
  apply Finset.sum_eq_zero
  intro i _
  have hline := RH_implies_on_line hRH (mem_cutoff.mp i.1.2).1
  simp [radialCost, rootAmplitude, hline]

/-- The sum is the unnormalized optimal quadratic cost N(T) W₂(T)².
Arbitrarily small values at arbitrarily large cutoffs are equivalent to RH. -/
theorem cofinal_actualCumulativeCost_small_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
      ∃ T : ℝ, B ≤ T ∧ actualCumulativeCost T < ENNReal.ofReal ε) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply cofinal_primeTwoEnergy_small_iff_RH.mp
    intro ε hε B
    obtain ⟨T, hT, hsmall⟩ := h ε hε B
    refine ⟨T, hT, (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_⟩
    exact (primeTwoEnergy_le_cumulative T).trans_lt hsmall
  · intro hRH ε hε B
    refine ⟨B, le_rfl, ?_⟩
    rw [cumulativeCost_eq_zero_of_RH hRH B]
    exact ENNReal.ofReal_pos.mpr hε

end RiemannResearch.Analysis.ActualParetoTransport
end
