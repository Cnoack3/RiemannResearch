import RiemannResearch.Analysis.AriasRodgersSpacingCondition
import RiemannResearch.Analysis.ActualConsecutiveTieDensity
import RiemannResearch.Analysis.StationaryPalmSupportRH
import RiemannResearch.Analysis.UniformLabelLimits
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# What the indexed sine spacing hypothesis implies for actual zeros

Theorem 2(iv) and §5.2 of Arias de Reyna and Rodgers,
https://arxiv.org/abs/2311.13441, give the formulation of the spacing
hypothesis. We use its first marginal and retain the last sampled label.
Reflection at a common height is the observation used in §7 of Goldston,
Lee, Schettler and Suriajaya, https://arxiv.org/abs/2503.15449.

The indexed convergence for the zeta zeros is a hypothesis. Global RH and
simplicity additionally require an identification of the actual exceptional
marks in the support of a stationary law. Inserting a duplicate at the
beginning preserves all fixed forward block limits.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators ENNReal

namespace RiemannResearch.Analysis.AriasRodgersSpacing
open ThreePrimeFirstGap ActualZeroOrdinate ActualZeroCollisionCertificate
open SinePalmGapBlockSieve StationaryMarkedPalmSequence

/-- The determinant series for the first sine Palm position gives zero mass
to the whole closed negative half-line, including the origin. -/
theorem firstPalmLaw_Iic_zero {P : ProbabilityMeasure (ℕ → ℝ)}
    (hp : SinePalmForwardLaw P) : (firstPalmLaw P : Measure ℝ) (Iic 0) = 0 := by
  have hc (r : ℕ) : palmCoeff (d := 0) 0 (fun _ => (0 : ℝ)) r = 0 := by
    apply abs_nonpos_iff.mp
    have hn : 0 + 1 + r ≠ 0 := by omega
    simpa only [zero_pow hn, zero_div] using
      (abs_palmCoeff_le (d := 0) (Q := 0) le_rfl (fun _ => (0 : ℝ)) r)
  have h := hp 0 (fun _ => 0) 0 le_rfl (fun _ => le_rfl)
  have he : (fun y : ℕ → ℝ => y 0) ⁻¹' Iic (0 : ℝ) =
      {y : ℕ → ℝ | ∀ i : Fin 1, y i.val ≤ 0} := by ext y; simp
  have hr : (firstPalmLaw P : Measure ℝ).real (Iic 0) = 0 := by
    unfold firstPalmLaw Measure.real
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (continuous_apply 0).measurable measurableSet_Iic, he]
    simpa [Measure.real, palmBlockSeries, hc] using h
  exact ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top _ _)

/-- The true successor of the last sampled label is the sole extra term.
The finite identity holds for every nonempty cutoff and measurable gap set. -/
theorem indexed_firstGap_mass {T : ℝ} (hT : 0 < Ncount 0 T) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (UniformLabels.law (Ncount 0 T) (fun j => positions j 0) : Measure ℝ).real s =
      ((firstGapCount ActualZeroDiscrepancy.smoothCount T s : ℝ) +
        s.indicator (1 : ℝ → ℝ) (positions (Ncount 0 T - 1) 0)) / (Ncount 0 T : ℝ) := by
  classical
  have he := UniformLabels.integral_law (Ncount 0 T) hT (fun j => positions j 0)
    (s.indicator (1 : ℝ → ℝ)) (measurable_const.indicator hs)
  rw [integral_indicator_one hs] at he
  rw [he]
  congr 1
  have hn : Ncount 0 T - 1 + 1 = Ncount 0 T := by omega
  have hend := Finset.sum_range_succ (fun j => s.indicator (1 : ℝ → ℝ) (positions j 0))
    (Ncount 0 T - 1)
  rw [hn] at hend
  rw [hend]
  have hi : (∑ j ∈ Finset.range (Ncount 0 T - 1),
      s.indicator (1 : ℝ → ℝ) (positions j 0)) =
      (firstGapCount ActualZeroDiscrepancy.smoothCount T s : ℝ) := by
    unfold firstGapCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have ha : j < Ncount 0 T := by omega
    have hb : j + 1 < Ncount 0 T := by omega
    have hjgap : positions j 0 = unfoldedInteriorGap ActualZeroDiscrepancy.smoothCount T j := by
      simp [positions, unfoldedInteriorGap, ordinate_eq_cutoff ha, ordinate_eq_cutoff hb]
    rw [hjgap]
    by_cases hm : unfoldedInteriorGap ActualZeroDiscrepancy.smoothCount T j ∈ s <;>
      simp [Set.indicator_apply, hm]
  rw [hi]

/-- Weak convergence of the first gap at a uniform index to any law with
zero mass at zero controls physical ties at every sufficiently high cutoff. -/
theorem tie_density_of_indexed_firstGap {μ : ProbabilityMeasure ℝ}
    (hw : Tendsto (fun N => labelLaw N (fun j => positions j 0)) atTop (𝓝 μ))
    (h0 : (μ : Measure ℝ) {0} = 0) :
    Tendsto (fun T : ℝ => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hfront : (μ : Measure ℝ) (frontier ({0} : Set ℝ)) = 0 :=
    measure_mono_null (isClosed_singleton.frontier_subset) h0
  have hraw := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hfront
  rw [h0] at hraw
  have hN : Tendsto (fun T : ℝ => Ncount 0 T - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    obtain ⟨B, hb, _⟩ := exists_cutoff_ordinate (k + 1)
    filter_upwards [eventually_ge_atTop B] with T hT
    have ht := hb.trans_le (Ncount_mono le_rfl hT)
    omega
  have hreal := ((ENNReal.tendsto_toReal (a := 0) (by simp)).comp hraw).comp hN
  change Tendsto (fun T : ℝ =>
    (UniformLabels.law (Ncount 0 T) (fun j => positions j 0) : Measure ℝ).real {0})
    atTop (𝓝 (0 : ℝ≥0∞).toReal) at hreal
  rw [ENNReal.toReal_zero] at hreal
  apply squeeze_zero' _ _ hreal
  · filter_upwards with T; positivity
  · filter_upwards [eventually_count_pos] with T hT
    rw [indexed_firstGap_mass hT (measurableSet_singleton (0 : ℝ))]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hh : (zeroInteriorGapCount T : ℝ) ≤
        (firstGapCount ActualZeroDiscrepancy.smoothCount T {0} : ℝ) := by
      exact_mod_cast zeroInteriorGapCount_le_firstGapCount ActualZeroDiscrepancy.smoothCount T
        (Set.mem_singleton (0 : ℝ))
    apply hh.trans (le_add_of_nonneg_right _)
    rw [Set.indicator_apply]
    split <;> norm_num

/-- Condition (iv) gives density one for jointly simple, critical-line
occurrences. The proof uses only the first coordinate of its weak limit. -/
theorem simpleCritical_density_of_conditionIV {P : ProbabilityMeasure (ℕ → ℝ)}
    (hp : SinePalmForwardLaw P) (hIV : ConditionIV P) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one.mp
  apply tie_density_of_indexed_firstGap (actual_firstGap_tendsto
    ((gueSpacings_iff_conditionIV hp).mpr hIV))
  have hsub : ({0} : Set ℝ) ⊆ Set.Iic (0 : ℝ) := by simp
  exact measure_mono_null hsub (firstPalmLaw_Iic_zero hp)

/-- At each positive block length, adding one extra copy of the first
ordinate preserves and reflects convergence to every proposed block law. -/
theorem prepend_duplicate_block_limit_iff (u : ℕ → ℝ) (d : ℕ)
    (ν : ProbabilityMeasure (Fin (d + 1) → ℝ)) :
    Tendsto (fun N => labelLaw N (fun j (i : Fin (d + 1)) =>
      u (j + i.val + 1 - 1) - u (j - 1))) atTop (𝓝 ν) ↔
    Tendsto (fun N => labelLaw N (fun j (i : Fin (d + 1)) =>
      u (j + i.val + 1) - u j)) atTop (𝓝 ν) := by
  let b := fun (j : ℕ) (i : Fin (d + 1)) => u (j + i.val + 1 - 1) - u (j - 1)
  have hs := UniformLabels.shift_iff (M := fun N : ℕ => N + 1) (fun _ j => b j)
    1 (a := ν) (tendsto_add_atTop_nat 1)
  have he (j : ℕ) : b (j + 1) = fun i => u (j + i.val + 1) - u j := by
    funext i
    dsimp [b]
    rw [show j + 1 + i.val = j + i.val + 1 by omega]
  change Tendsto (fun N => labelLaw N (fun j => b j)) atTop (𝓝 ν) ↔
    Tendsto (fun N => labelLaw N (fun j (i : Fin (d + 1)) =>
      u (j + i.val + 1) - u j)) atTop (𝓝 ν)
  simpa only [UniformLabels.law, Nat.add_sub_cancel, he] using hs.symm

/-- A conditional pointwise upgrade. The support and mark readings identify
one fixed configuration with every actual zero occurrence at positive height.
Complex conjugation in the cofinal tie theorem then covers negative heights. -/
theorem rh_and_simple_of_conditionIV_supported_marks {P : ProbabilityMeasure (ℕ → ℝ)}
    (hp : SinePalmForwardLaw P) (hIV : ConditionIV P)
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℤ → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hn : ∀ j, 0 ≤ᵐ[μ] f j)
    (hs : IndexStationaryMarkMeans μ f) (hc : ∀ j, IsClosed {ω | f j ω = 0})
    (hmean : Tendsto (fun T : ℝ => 1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 (∫ ω, f 0 ω ∂μ)))
    (x : Ω) (hx : x ∈ μ.support) (label : ℂ → ℤ)
    (hread : ∀ T, ∀ ρ ∈ cutoff T, f (label ρ) x =
      if ρ.re = 1 / 2 ∧ zeroMult ρ = 1 then 0 else 1) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  have hlim : Tendsto (fun T : ℝ => 1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (simpleCritical_density_of_conditionIV hp hIV)
  have hm := marks_zero_on_support μ f hf hn hs (tendsto_nhds_unique hmean hlim) hc hx
  apply rh_and_simple_iff_cofinal_zeroGapCount.mpr
  intro H
  refine ⟨H, le_rfl, (zeroInteriorGapCount_eq_zero_iff H).mpr ?_⟩
  intro ρ hρ
  by_contra h
  have he := hread H ρ hρ
  rw [if_neg h, hm (label ρ)] at he
  exact zero_ne_one he

#print axioms simpleCritical_density_of_conditionIV
#print axioms prepend_duplicate_block_limit_iff
#print axioms rh_and_simple_of_conditionIV_supported_marks

end RiemannResearch.Analysis.AriasRodgersSpacing
