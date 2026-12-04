import RiemannResearch.Analysis.AdjacentShortfallPairBound
import RiemannResearch.Analysis.HMHMicroscopicStopLoss
import RiemannResearch.Analysis.HMHAdjacentShortfall

/-! # Actual short pairs below a height-dependent dyadic strike

For each finite prefix, every sufficiently fine strike counts exactly the
horizontal ties. The selected scale depends on the prefix. It therefore
gives a moving-width criterion, with a different order of quantifiers from
the fixed-strike height limits in essential simplicity (Goldston, Lee,
Schettler and Suriajaya, https://arxiv.org/abs/2503.15449, §2).
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimeCountingWindow
open SinePalmGapBlockSieve AdjacentShortfallPairBound

private theorem eventually_dyadic_pairMass_eq (x : ℕ → ℝ) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, pairMass x n ((1/2 : ℝ)^k) = pairMass x n 0 := by
  classical
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)
  have hcut (i j : ℕ) : ∀ᶠ k : ℕ in atTop,
      x j - x i ≤ (1/2 : ℝ)^k ↔ x j - x i ≤ 0 := by
    by_cases h : x j - x i ≤ 0
    · exact Eventually.of_forall fun k => iff_of_true (h.trans (by positivity)) h
    · filter_upwards [ht.eventually (eventually_lt_nhds (lt_of_not_ge h))] with k hk
      exact iff_of_false (not_le.mpr hk) h
  have hu : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      x j - x i ≤ (1/2 : ℝ)^k ↔ x j - x i ≤ 0 :=
    (Filter.eventually_all_finset _).2 fun i _ => (Filter.eventually_all_finset _).2
      fun j _ => hcut i j
  filter_upwards [hu] with k hk
  unfold pairMass
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold laterCount
  congr 2
  exact Finset.filter_congr fun j hj => and_congr_right fun _ => hk i hi j hj

private theorem exists_dyadic_pair_threshold (T : ℝ) (hT : 1 < T) :
    ∃ J : ℕ, ∀ k ≥ J, firstUnfoldedCoeff T ((1/2 : ℝ)^k) = firstCoeffTieMass T := by
  apply eventually_atTop.1
  filter_upwards [eventually_dyadic_pairMass_eq (unfoldedLabel T) (Ncount 0 T)] with k hk
  rw [← firstUnfoldedCoeff_zeroStrike, actual_pairMass T _ hT, actual_pairMass T _ hT]
  exact hk

/-- The exponent is at least the height's natural floor, and beyond the
last strictly positive distance detected in its finite prefix. -/
def pairResolutionExponent (T : ℝ) : ℕ :=
  max ⌊T⌋₊ (if h : 1 < T then Classical.choose (exists_dyadic_pair_threshold T h) else 0)

theorem pairResolutionExponent_tendsto :
    Tendsto pairResolutionExponent atTop atTop := by
  apply tendsto_atTop_mono (fun T => le_max_left _ _)
  exact tendsto_nat_floor_atTop

/-- At every finer dyadic resolution the true inclusive count is exactly
its equal-height contribution. This is unconditional at each height. -/
theorem firstCoeff_eq_ties_of_resolution {T : ℝ} (hT : 1 < T) {k : ℕ}
    (hk : pairResolutionExponent T ≤ k) :
    firstUnfoldedCoeff T ((1/2 : ℝ)^k) = firstCoeffTieMass T := by
  have hmin : Classical.choose (exists_dyadic_pair_threshold T hT) ≤
      pairResolutionExponent T := by
    unfold pairResolutionExponent
    simp only [dif_pos hT]
    exact le_max_right _ _
  exact Classical.choose_spec (exists_dyadic_pair_threshold T hT) k (hmin.trans hk)

theorem adaptive_firstCoeff_tendsto_iff_ties :
    Tendsto (fun T : ℝ => firstUnfoldedCoeff T ((1/2 : ℝ)^pairResolutionExponent T))
      atTop (𝓝 0) ↔ Tendsto firstCoeffTieMass atTop (𝓝 0) := by
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact firstCoeff_eq_ties_of_resolution hT le_rfl

open ActualZeroOrdinate ActualZeroWindowVariance ActualZeroCollisionCertificate
  MontgomeryPositiveGap OrdinateCollisionCertificate Asymptotics

local notation "HMH" =>
  ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
    ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ)))

/-- Horizontal multiplicity is equivalent to vanishing of the actual
inclusive count along the selected positive widths. -/
theorem horizontalMultiplicity_iff_adaptive_firstCoeff :
    HMH ↔ Tendsto (fun T : ℝ => firstUnfoldedCoeff T ((1/2 : ℝ)^pairResolutionExponent T))
      atTop (𝓝 0) :=
  horizontalMultiplicity_iff_firstCoeffTieMass.trans adaptive_firstCoeff_tendsto_iff_ties.symm

/-- Existence of one sufficiently fine moving dyadic schedule is precisely
HMH. This differs from taking the height limit at every fixed width. -/
theorem horizontalMultiplicity_iff_exists_dyadic_schedule :
    HMH ↔ ∃ k : ℝ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun T : ℝ => firstUnfoldedCoeff T ((1/2 : ℝ)^k T)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact ⟨_, pairResolutionExponent_tendsto,
      horizontalMultiplicity_iff_adaptive_firstCoeff.mp h⟩
  · rintro ⟨k, _, h⟩
    apply horizontalMultiplicity_iff_firstCoeffTieMass.mpr
    apply squeeze_zero' (Eventually.of_forall fun T => by
      unfold firstCoeffTieMass; positivity) _ h
    filter_upwards [eventually_gt_atTop (1:ℝ), eventually_count_pos] with T hT hN
    have hq : 0 < (1/2 : ℝ)^k T := by positivity
    have hu := firstCoeff_stopLoss_secant hT hN (q := 0) le_rfl hq
    rw [firstUnfoldedCoeff_zeroStrike] at hu
    exact hu.1.trans hu.2

/-- HMH gives full first-order signed-prime hit coverage at the selected
resolution. Its threshold is allowed to depend on the actual finite prefix. -/
theorem adaptive_hit_coverage_of_horizontalMultiplicity {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hm : HMH) :
    let r := fun T : ℝ => (1/2 : ℝ)^pairResolutionExponent T
    Tendsto (fun T : ℝ => T * unfoldingScale T * containedHitFraction A T (r T) /
      ((Ncount 0 T : ℝ) * r T)) atTop (𝓝 1) := by
  let r := fun T : ℝ => (1/2 : ℝ)^pairResolutionExponent T
  have h := horizontalMultiplicity_iff_adaptive_firstCoeff.mp hm
  have hsmall : Tendsto (fun T : ℝ => firstUnfoldedCoeff T (r T) + 2/(Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
    simpa only [r, div_eq_mul_inv, add_zero, mul_zero] using
      h.add (tendsto_inv_actualOccurrenceCount.const_mul 2)
  have bounds := (eventually_gt_atTop (1:ℝ)).and eventually_count_pos
  have he := bounds.mono (fun T ht => hitDeficit_bounds_firstCoeff hA hb ht.1 ht.2
    (show 0 < r T by dsimp [r]; positivity))
  have hz := squeeze_zero' (he.mono fun _ h => h.1) (he.mono fun _ h => h.2) hsmall
  simpa [r] using (tendsto_const_nhds (x := (1:ℝ))).sub hz

#print axioms horizontalMultiplicity_iff_exists_dyadic_schedule
#print axioms adaptive_hit_coverage_of_horizontalMultiplicity

end RiemannResearch.Analysis.PrimeCountingWindow
