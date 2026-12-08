import RiemannResearch.Analysis.GUEHorizontalMultiplicityMoments
import RiemannResearch.Analysis.DyadicHMHContour
import RiemannResearch.Analysis.ProjectedOrdinateMultiplicity

/-!
# Dyadic horizontal multiplicity from the first spacing law

The dyadic sample consists of the actual occurrences with T < ordinate ≤ 2T.
Entire horizontal fibres enter or leave at a cutoff. We first split the finite
sums exactly, then use the Riemann–von Mangoldt normalization to transfer the
first-spacing deductions to this sample.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

open ActualZeroCollisionCertificate OrdinateCollisionCertificate
open AriasRodgersSpacing MeasureTheory MicroscopicRankCover
open ActualMontgomeryExceptionalPairs

/-- Distinct actual ordinates in the dyadic block (T,2T]. -/
def dyadicOrdinateSupport (T : ℝ) : Finset ℝ :=
  (actualOrdinateSupport (2 * T)).filter (fun τ => T < τ)

private theorem mem_ordinateSupport_iff {T τ : ℝ} :
    τ ∈ actualOrdinateSupport T ↔ ∃ ρ ∈ cutoff T, ρ.im = τ := by
  classical
  change (τ ∈ (Finset.univ : Finset (Copies T)).image (copyOrdinate T)) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i.1.1, i.1.2, hi⟩
  · rintro ⟨ρ, hρ, hτ⟩
    exact ⟨⟨⟨ρ, hρ⟩, ⟨0, multiplicity_pos hρ⟩⟩, Finset.mem_univ _, hτ⟩

private theorem support_mono {S T : ℝ} (hST : S ≤ T) :
    actualOrdinateSupport S ⊆ actualOrdinateSupport T := by
  intro τ hτ
  obtain ⟨ρ, hρ, he⟩ := mem_ordinateSupport_iff.mp hτ
  exact mem_ordinateSupport_iff.mpr ⟨ρ, DyadicAnchoredSinePairs.subcut hST hρ, he⟩

private theorem mem_support_of_height_le {S T τ : ℝ} (hτ : τ ≤ S)
    (hm : τ ∈ actualOrdinateSupport T) : τ ∈ actualOrdinateSupport S := by
  obtain ⟨ρ, hρ, he⟩ := mem_ordinateSupport_iff.mp hm
  obtain ⟨hz, hp, _⟩ := mem_cutoff.mp hρ
  exact mem_ordinateSupport_iff.mpr ⟨ρ, mem_cutoff.mpr ⟨hz, hp, he.symm ▸ hτ⟩, he⟩

private theorem multiplicity_eq_of_height_le {S T τ : ℝ} (hST : S ≤ T) (hτ : τ ≤ S) :
    actualOrdinateMultiplicity S τ = actualOrdinateMultiplicity T τ := by
  classical
  rw [actualOrdinateMultiplicity_eq_height_sum, actualOrdinateMultiplicity_eq_height_sum]
  apply Finset.sum_subset (DyadicAnchoredSinePairs.subcut hST)
  intro ρ hρ hnot
  split_ifs with he
  · obtain ⟨hz, hp, _⟩ := mem_cutoff.mp hρ
    exact False.elim (hnot (mem_cutoff.mpr ⟨hz, hp, he.symm ▸ hτ⟩))
  · rfl

/-- A cutoff splits whole fibres, for any observable of their multiplicities. -/
theorem sum_dyadic_fibres_eq_sub (w : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∑ τ ∈ dyadicOrdinateSupport T, w (actualOrdinateMultiplicity (2 * T) τ)) =
      (∑ τ ∈ actualOrdinateSupport (2 * T), w (actualOrdinateMultiplicity (2 * T) τ)) -
        (∑ τ ∈ actualOrdinateSupport T, w (actualOrdinateMultiplicity T τ)) := by
  classical
  have ht : T ≤ 2 * T := by linarith
  have he : dyadicOrdinateSupport T = actualOrdinateSupport (2 * T) \ actualOrdinateSupport T := by
    ext τ
    simp only [dyadicOrdinateSupport, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hτ, hh⟩
      refine ⟨hτ, ?_⟩
      intro ha
      obtain ⟨ρ, hρ, hEq⟩ := mem_ordinateSupport_iff.mp ha
      exact (not_le_of_gt hh) (hEq ▸ (mem_cutoff.mp hρ).2.2)
    · rintro ⟨hτ, hn⟩
      exact ⟨hτ, lt_of_not_ge (fun h => hn (mem_support_of_height_le h hτ))⟩
  have hsmall : (∑ τ ∈ actualOrdinateSupport T, w (actualOrdinateMultiplicity (2 * T) τ)) =
      ∑ τ ∈ actualOrdinateSupport T, w (actualOrdinateMultiplicity T τ) := by
    apply Finset.sum_congr rfl
    intro τ hτ
    obtain ⟨ρ, hρ, heq⟩ := mem_ordinateSupport_iff.mp hτ
    rw [multiplicity_eq_of_height_le ht (heq ▸ (mem_cutoff.mp hρ).2.2)]
  have hs := Finset.sum_sdiff (f := fun τ => w (actualOrdinateMultiplicity (2 * T) τ))
    (support_mono ht)
  rw [← he, hsmall] at hs
  linarith only [hs]

private theorem prefix_count_div_dyadic_count :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) := by
  have h := DyadicHMHContour.total_count_div_dyadic_count.sub_const 1
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ), DyadicAnchoredSinePairs.block_mass_pos]
    with T hT hd
  rw [DyadicAnchoredSinePairs.block_mass hT] at hd
  change (Ncount 0 (2 * T) : ℝ) / (Ncount T (2 * T) : ℝ) - 1 =
    (Ncount 0 T : ℝ) / (Ncount T (2 * T) : ℝ)
  rw [Ncount_add (a := 0) (b := T) hT (by linarith), Nat.cast_add, add_div, div_self hd.ne',
    add_sub_cancel_right]

private theorem twice_atTop : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (b / 2)).mono fun _ h => by linarith

/-- A normalized cumulative limit transfers to the corresponding dyadic increment. -/
theorem prefix_difference_div_dyadic_count {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun T => f T / (Ncount 0 T : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun T => (f (2 * T) - f T) / (Ncount T (2 * T) : ℝ)) atTop (𝓝 a) := by
  have h₁ := h.mul prefix_count_div_dyadic_count
  have h₂ := (h.comp twice_atTop).mul DyadicHMHContour.total_count_div_dyadic_count
  have hlim := h₂.sub h₁
  rw [mul_one, show a * 2 - a = a by ring] at hlim
  apply hlim.congr'
  filter_upwards [eventually_count_pos, twice_atTop.eventually eventually_count_pos] with T hT h2T
  have hn : (Ncount 0 T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hn₂ : (Ncount 0 (2 * T) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2T.ne'
  change (f (2 * T) / (Ncount 0 (2 * T) : ℝ)) *
      ((Ncount 0 (2 * T) : ℝ) / (Ncount T (2 * T) : ℝ)) -
    (f T / (Ncount 0 T : ℝ)) * ((Ncount 0 T : ℝ) / (Ncount T (2 * T) : ℝ)) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn₂, ← mul_div_assoc, div_mul_cancel₀ _ hn, ← sub_div]

/-- All fixed horizontal moments have dyadic mean one in the ordinary
occurrence-count normalization. -/
theorem dyadic_horizontalPowerMoment_tendsto_one_of_conditionIV {P : ProbabilityMeasure (ℕ → ℝ)}
    (hp : SinePalmForwardLaw P) (hIV : ConditionIV P)
    (hm : ∀ p : ℕ, BoundedRankWindowMoment (1 / Real.pi) p) (k : ℕ) :
    Tendsto (fun T =>
      (∑ τ ∈ dyadicOrdinateSupport T, (actualOrdinateMultiplicity (2 * T) τ : ℝ)^k) /
        (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) := by
  apply (prefix_difference_div_dyadic_count
    (horizontalPowerMoment_tendsto_one_of_conditionIV hp hIV hm k)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [sum_dyadic_fibres_eq_sub (fun n => (n : ℝ)^k) hT]
  rfl

/-- Repeated ordinates contribute vanishing dyadic mass with every fixed
positive power of their full horizontal multiplicity. -/
theorem dyadic_repeatedFibrePowers_tendsto_zero_of_conditionIV {P : ProbabilityMeasure (ℕ → ℝ)}
    (hp : SinePalmForwardLaw P) (hIV : ConditionIV P)
    (hm : ∀ p : ℕ, BoundedRankWindowMoment (1 / Real.pi) p) (p : ℕ) :
    Tendsto (fun T =>
      (∑ τ ∈ (dyadicOrdinateSupport T).filter (fun τ => 1 < actualOrdinateMultiplicity (2 * T) τ),
        (actualOrdinateMultiplicity (2 * T) τ : ℝ) ^ (p + 1)) /
          (Ncount T (2 * T) : ℝ)) atTop (𝓝 0) := by
  have ht := zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one.mpr
    (simpleCritical_density_of_conditionIV hp hIV)
  have h := repeatedFibrePowers_tendsto_zero_of_zeroGap
    (fujiiMicroscopicRowMoments_of_fixedWidth hm) ht p
  apply (prefix_difference_div_dyadic_count h).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    sum_dyadic_fibres_eq_sub (fun n => if 1 < n then (n : ℝ) ^ (p + 1) else 0) hT]

end RiemannResearch.Analysis.ActualZeroOrdinate
