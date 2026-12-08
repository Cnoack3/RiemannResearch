import RiemannResearch.Analysis.DyadicOrdinateFourthMoment
import RiemannResearch.Analysis.GLSSHorizontalThirdMoment
import RiemannResearch.Analysis.DyadicSingletonBandDeletion

/-!
# Consequences of Fujii's third count moment

The literature input is Arias de Reyna and Rodgers, Corollary 35,
https://arxiv.org/abs/2311.13441v2, at order three and fixed physical
width A / log U. The dyadic estimate applies to the full count.
The prefix and every pair sum below retain analytic multiplicities.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.GLSSHorizontalThirdMoment

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open ActualZeroWindowVariance MicroscopicRankCover MontgomeryPositiveGap
open ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs GLSSPrimeTwoBand

/-- Fujii's dyadic third count moment at physical width A / log U. -/
def FujiiThirdMomentAt (A : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ DyadicOrdinateCountMoment 1 A C

/-- The translated third moment of the actual prefix, in unfolded units. -/
theorem thirdWindow_of_fujii_dyadic {r : ℝ} (hr : 0 ≤ r)
    (h : FujiiThirdMomentAt (2 * Real.pi * r)) : BoundedRankWindowMoment r 1 := by
  obtain ⟨C, hC, hd⟩ := h
  exact boundedRankWindowMoment_of_dyadic 1 hr hC hd

private theorem thirdWindow_at_inv_pi (h : FujiiThirdMomentAt 2) :
    BoundedRankWindowMoment (1 / Real.pi) 1 := by
  apply thirdWindow_of_fujii_dyadic (by positivity)
  convert h using 1
  field_simp [Real.pi_ne_zero]

theorem cubicUpper_of_fujii_dyadic (h : FujiiThirdMomentAt 2) : CubicUpper :=
  cubicUpper_of_thirdWindow (thirdWindow_at_inv_pi h)

/-- The quantitative comparison of normalized ordered and adjacent ties. -/
theorem eventually_excess_ratio_sq_le_of_fujii_dyadic (h : FujiiThirdMomentAt 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ)) ^ 2 ≤
        C * ((zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := cubicUpper_of_fujii_dyadic h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_count_pos] with T hT hn
  let N : ℝ := Ncount 0 T
  have hN : 0 < N := Nat.cast_pos.mpr hn
  change ((occurrenceExcess (copyOrdinate T) : ℝ) / N) ^ 2 ≤
    C * ((zeroInteriorGapCount T : ℝ) / N)
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hN)]
  calc
    _ ≤ (zeroInteriorGapCount T : ℝ) * horizontalThird T := excess_sq_le_ties_mul_third T
    _ ≤ (zeroInteriorGapCount T : ℝ) * (C * N) :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    _ = _ := by field_simp [hN.ne'] <;> ring

/-- The large fibres contribute a uniformly integrable quadratic mass.
This bounds the ordered tie excess from those fibres as well. -/
theorem eventually_large_fibre_squareMass_le_of_fujii_dyadic (h : FujiiThirdMomentAt 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ K : ℝ, 0 < K →
      (∑ τ ∈ (actualOrdinateSupport T).filter (fun τ =>
          K ≤ (actualOrdinateMultiplicity T τ : ℝ)),
        (actualOrdinateMultiplicity T τ : ℝ) ^ 2) / (Ncount 0 T : ℝ) ≤ C / K := by
  classical
  obtain ⟨C, hC, hbound⟩ := cubicUpper_of_fujii_dyadic h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_count_pos] with T hT hn
  intro K hK
  let S := actualOrdinateSupport T
  let m (τ : ℝ) : ℝ := actualOrdinateMultiplicity T τ
  let L := S.filter (fun τ => K ≤ m τ)
  have hN : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
  change (∑ τ ∈ L, m τ ^ 2) / (Ncount 0 T : ℝ) ≤ C / K
  apply (div_le_div_iff₀ hN hK).mpr
  calc
    _ = ∑ τ ∈ L, m τ ^ 2 * K := Finset.sum_mul ..
    _ ≤ ∑ τ ∈ L, m τ ^ 3 := Finset.sum_le_sum fun τ hτ => by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hτ).2 (sq_nonneg _)
    _ ≤ horizontalThird T := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun τ _ _ => pow_nonneg (Nat.cast_nonneg _) 3)
    _ ≤ _ := hT

/-- The exact tie criterion using the published dyadic input at width 2/log U. -/
theorem glss_counts_iff_ties_of_fujii_dyadic (h : FujiiThirdMomentAt 2) :
    GLSSCountAsymptotics ↔
      Tendsto (fun T : ℝ => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  glss_counts_iff_ties_of_cubic (cubicUpper_of_fujii_dyadic h)

/-- The two tie conventions give equivalent vanishing normalized excesses. -/
theorem excess_ratio_zero_iff_ties_of_fujii_dyadic (h : FujiiThirdMomentAt 2) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun T : ℝ => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  rw [← horizontalMultiplicity_iff_excess_ratio]
  exact ⟨fun hm => (glss_counts_iff_ties_of_fujii_dyadic h).mp
    (glss_counts_of_horizontal_multiplicity hm),
    fun ht => ((glss_counts_iff_ties_of_fujii_dyadic h).mpr ht).horizontal⟩

/-- The adaptive prime-two test gives HMH and both simplicity asymptotics. -/
theorem glss_counts_iff_bandScore_of_fujii_dyadic (h : FujiiThirdMomentAt 2) (g : ℝ → ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    GLSSCountAsymptotics ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
      bandScore T (g T) H / (Ncount 0 T : ℝ) < ε :=
  glss_counts_iff_bandScore_of_cubic (cubicUpper_of_fujii_dyadic h) g hg

/-- Any first-gap limit with no atom at zero gives the three GLSS
asymptotics under the published third moment. -/
theorem glss_counts_of_firstGapLaw_of_fujii_dyadic (h : FujiiThirdMomentAt 2)
    {u : ℝ → ℝ} {μ : FiniteMeasure ℝ}
    (hw : Tendsto (firstGapLaw u) atTop (𝓝 μ)) (h0 : (μ : Measure ℝ) {0} = 0) :
    GLSSCountAsymptotics :=
  (glss_counts_iff_ties_of_fujii_dyadic h).mpr (zeroGap_proportion_tendsto_of_firstGapLaw hw h0)

private theorem eventually_thirdWindow_le {Q C ε : ℝ} (hQ : 0 < Q) (hC : 0 ≤ C)
    (hε : 0 < ε) (h : DyadicOrdinateCountMoment 1 (4 * Real.pi * Q) C) :
    ∀ᶠ T : ℝ in atTop,
      (∫ t : ℝ, actualWindowCount T (2 * Q / (Real.log T / (2 * Real.pi))) t ^ 3) / T
        ≤ C + ε := by
  apply eventually_normalized_windowMoment_le_of_dyadic 1 (by positivity) hC hε
  convert h using 1
  ring

/-- The third moment gives a uniform inverse-rank error for all smaller
positive-gap windows. The coefficient comes from the exact binomial cover. -/
theorem eventually_positiveGap_rank_truncation_of_fujii_dyadic_third
    {Q C ε : ℝ} (hQ : 0 < Q) (hC : 0 ≤ C) (hε : 0 < ε)
    (h : DyadicOrdinateCountMoment 1 (4 * Real.pi * Q) C) :
    ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J → ∀ q : ℝ, q ≤ Q →
      |positiveGapMass T q - finiteIndexGapMass T q J| ≤ 2 * (C + ε) / (27 * Q * (J : ℝ)) := by
  have hm := eventually_thirdWindow_le hQ hC hε h
  have hb := eventually_positiveGap_rank_truncation_sharp_rpow (p := 1) hQ zero_lt_one
    (by simpa only [show (1 : ℝ) + 2 = (3 : ℕ) by norm_num, Real.rpow_natCast] using hm)
  filter_upwards [hb] with T hT
  intro J hJ q hq
  refine (hT J hJ q hq).trans_eq ?_
  rw [Real.rpow_one, Real.rpow_one, show (1 : ℝ) + 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  ring

/-- Change in a pair statistic per occurrence after deleting a finite set of labels. -/
def normalizedPairDeletion {V : Type*} [SeminormedAddCommGroup V]
    (T : ℝ) (D : Finset (Copies T)) (F : Copies T × Copies T → V) : ℝ := by
  classical
  let S : Finset (Copies T) := Finset.univ
  exact ‖(∑ e ∈ S ×ˢ S, F e) - (∑ e ∈ (S \ D) ×ˢ (S \ D), F e)‖ / (Ncount 0 T : ℝ)

/-- The cubic count bound suffices for a square-root bound on the deletion
error of every pair statistic dominated by a multiple of the Cauchy kernel. -/
theorem eventually_normalizedPairDeletion_le_of_fujii_dyadic {V : Type*}
    [SeminormedAddCommGroup V] (h : FujiiThirdMomentAt 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ (D : Finset (Copies T))
      (F : Copies T × Copies T → V),
      (∀ e ∈ incident Finset.univ D, ‖F e‖ ≤ A * gapWeight T e.1 e.2) →
      normalizedPairDeletion T D F ≤ B * Real.sqrt ((D.card : ℝ) / (Ncount 0 T : ℝ)) := by
  classical
  obtain ⟨C, hC, hrow⟩ := microscopic_rowMoment_of_windowMoment 1 (thirdWindow_at_inv_pi h)
  refine ⟨2 * A * Real.sqrt C, by positivity, ?_⟩
  filter_upwards [hrow] with T hT
  intro D F hF
  let S : Finset (Copies T) := Finset.univ
  let N : ℝ := Ncount 0 T
  have hN : 0 ≤ N⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hD : D ⊆ S := Finset.subset_univ _
  have hmass := incident_mass_le S D hD (gapWeight T) (gapWeight_nonneg T) (gapWeight_symm T)
    (m := N⁻¹) (δ := (D.card : ℝ) / N) (q := 2) (R := C) hN (by norm_num)
    (by simp [div_eq_mul_inv, nsmul_eq_mul])
    (by simpa only [Real.rpow_two, S, N, Nat.reduceAdd] using hT)
  have hsqrt :
      (∑ e ∈ incident S D, N⁻¹ * gapWeight T e.1 e.2) ≤
        2 * Real.sqrt ((D.card : ℝ) / N) * Real.sqrt C := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] using hmass
  change ‖(∑ e ∈ S ×ˢ S, F e) - (∑ e ∈ (S \ D) ×ˢ (S \ D), F e)‖ / N ≤ _
  rw [signed_deletion_identity S D hD F, div_eq_mul_inv]
  calc
    _ ≤ (∑ e ∈ incident S D, A * gapWeight T e.1 e.2) * N⁻¹ :=
      mul_le_mul_of_nonneg_right ((_root_.norm_sum_le _ _).trans (Finset.sum_le_sum hF)) hN
    _ = A * ∑ e ∈ incident S D, N⁻¹ * gapWeight T e.1 e.2 := by
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsqrt hA).trans_eq (by ring)

/-- Every density-zero deletion has a vanishing effect on such normalized
tests. The test and the deleted labels can both depend on height. -/
theorem normalizedPairDeletion_tendsto_zero_of_fujii_dyadic {V : Type*}
    [SeminormedAddCommGroup V] (h : FujiiThirdMomentAt 2) {A : ℝ} (hA : 0 ≤ A)
    (D : (T : ℝ) → Finset (Copies T)) (F : (T : ℝ) → Copies T × Copies T → V)
    (hD : Tendsto (fun T => ((D T).card : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (hF : ∀ᶠ T : ℝ in atTop, ∀ e ∈ incident Finset.univ (D T),
      ‖F T e‖ ≤ A * gapWeight T e.1 e.2) :
    Tendsto (fun T => normalizedPairDeletion T (D T) (F T)) atTop (𝓝 0) := by
  obtain ⟨B, _, hbound⟩ := eventually_normalizedPairDeletion_le_of_fujii_dyadic (V := V) h hA
  have hu := (Real.continuous_sqrt.continuousAt.tendsto.comp hD).const_mul B
  simp only [Real.sqrt_zero, mul_zero] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards [hbound, hF] with T hT hf
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold normalizedPairDeletion; positivity)]
  exact hT (D T) (F T) hf

#print axioms glss_counts_iff_bandScore_of_fujii_dyadic
#print axioms eventually_positiveGap_rank_truncation_of_fujii_dyadic_third
#print axioms normalizedPairDeletion_tendsto_zero_of_fujii_dyadic

end RiemannResearch.Analysis.GLSSHorizontalThirdMoment

namespace RiemannResearch.Analysis.DyadicSingletonBandDeletion

open GLSSHorizontalThirdMoment DyadicPrimeGapZeroMode

/-- A countable family of exact nonzero gaps can be tested on the retained
labels at its exceptional heights using the same published cubic input. -/
theorem limit_iff_kept_exceptional_of_fujii_dyadic (h : FujiiThirdMomentAt 2)
    (S : Set ℝ) (hS : S.Countable) (k : ℝ → Finset ℕ)
    (hk : ∀ᶠ T : ℝ in atTop, k T ⊆ ranks T)
    (hx : Tendsto (fun T => (((ranks T) \ k T).card : ℝ) / ((ranks T).card : ℝ)) atTop (𝓝 0)) :
    ExceptionalComparison S k :=
  limit_iff_kept_exceptional S hS (cubicUpper_of_fujii_dyadic h) k hk hx

end RiemannResearch.Analysis.DyadicSingletonBandDeletion
