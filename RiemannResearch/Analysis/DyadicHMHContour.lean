import RiemannResearch.Analysis.DyadicVariancePCC
import RiemannResearch.Analysis.DyadicPrimeGapHorizontalLimit
import RiemannResearch.Analysis.InghamCollisionStrip
import RiemannResearch.Analysis.GLSSZeroCounts

/-!
# The signed dyadic jump and horizontal multiplicity

The frequency is zero and the unfolded interval is the singleton {0}.
Subtracting the one self-label counts precisely the other occurrences at
the same height. The dyadic numerator is a difference of two cumulative
excesses. Applying the proved Ingham strip bound at both endpoints gives
an absolute error of order 1 / log T in the normalized signed jump.

The strip has half-width 3 log(log t) / log t at each prefix endpoint t.
The difference of the two retained prefix counts uses these respective
strips. Decay of the retained term remains open. For the HMH convention
and the positive-gap proof of it under PCC see Goldston, Lee, Schettler
and Suriajaya, sections 7 and 8, <https://arxiv.org/abs/2503.15449>.
-/

noncomputable section
open Filter Asymptotics Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicHMHContour
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open DyadicAnchoredSinePairs DyadicPrimeGapZeroMode PrimeCountingWindow

private abbrev N (T : ℝ) : ℝ := Ncount 0 T
private abbrev D (T : ℝ) : ℝ := mass (block T)
private abbrev E (T : ℝ) : ℝ := (occurrenceExcess (copyOrdinate T) : ℝ)

/-- Number of ordered distinct-label ties retained by the central strip, in
unnormalized units. Both endpoints of a tie have to be in that strip. -/
def centralExcess (T : ℝ) : ℝ :=
  (Ncount 0 T : ℝ) * normalizedTiesOn T (centralStrip T (3 * Real.log (Real.log T)))

private theorem total_split {T : ℝ} (hT : 0 ≤ T) : N (2*T) = N T + D T := by
  change (Ncount 0 (2*T) : ℝ) = (Ncount 0 T : ℝ) + mass (block T)
  rw [block_mass hT, Ncount_add (a := 0) (b := T) hT (by linarith), Nat.cast_add]

private theorem collision_split (T : ℝ) : (actualCollision T : ℝ) = N T + E T := by
  have h : actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) := by
    simpa only [actualCollision, card_copies] using
      occurrenceCollision_eq_card_add_excess (copyOrdinate T)
  exact_mod_cast h

private theorem prefix_ratio : Tendsto (fun T : ℝ => N T / D T) atTop (𝓝 1) := by
  have hn : Tendsto (fun T : ℝ => N T / (T * MontgomeryPositiveGap.unfoldingScale T))
      atTop (𝓝 1) := by
    simpa only [MontgomeryPositiveGap.unfoldingScale, mul_div_assoc] using
      tendsto_count_div_mainTerm
  have h := hn.div anchor_intensity_one one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), block_mass_pos] with T ht hm
  have hL := DyadicAnchoredSinePairs.scale_pos ht
  change (N T / (T * MontgomeryPositiveGap.unfoldingScale T)) /
    (D T / (T * MontgomeryPositiveGap.unfoldingScale T)) = N T / D T
  field_simp

private theorem twice_top : Tendsto (fun T : ℝ => 2*T) atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (b/2)).mono fun _ h => by linarith

private theorem twice_ratio : Tendsto (fun T : ℝ => N (2*T) / D T) atTop (𝓝 2) := by
  have h := prefix_ratio.add_const 1
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ), block_mass_pos] with T ht hm
  rw [total_split ht, add_div, div_self hm.ne']

/-- The full positive-ordinate prefix through 2T has twice the asymptotic
mass of the occurrence sample on (T,2T]. -/
theorem total_count_div_dyadic_count :
    Tendsto (fun T : ℝ => (Ncount 0 (2*T) : ℝ)/(Ncount T (2*T) : ℝ)) atTop (𝓝 2) := by
  apply twice_ratio.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  change (Ncount 0 (2*T) : ℝ) / mass (block T) = _
  rw [block_mass ht]

theorem eventually_ties_eq_horizontal :
    ∀ᶠ T : ℝ in atTop, tieMean T = horizontalMean T 0 0 - 1 := by
  filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty] with T ht hn
  have h0 : tieMean T = actualIntervalMean T 0 0 := by
    simpa only [boxMean_zero, zero_mul, neg_zero] using
      (DyadicGapVarianceDuality.boxMean_eq_rescaled (q := 0) ht le_rfl)
  have h := actual_zeroMode_edge_split (l := 0) (r := 0) ht le_rfl hn
  simp [smoothEdgeMean, anchorMean, selfWeight] at h
  linarith only [h0, h]

theorem eventually_jump_difference :
    ∀ᶠ T : ℝ in atTop, (horizontalMean T 0 0 - 1) * mass (block T) =
      (occurrenceExcess (copyOrdinate (2*T)) : ℝ) - occurrenceExcess (copyOrdinate T) := by
  filter_upwards [eventually_ties_eq_horizontal, eventually_gt_atTop (1 : ℝ),
    block_mass_pos] with T h ht hm
  rw [← h, mul_comm, dyadic_tie_identity ht hm, collision_split, collision_split,
    total_split (by linarith : 0 ≤ T)]
  ring

private theorem prefix_error {T K : ℝ} (hn : 0 < N T)
    (h : |E T / N T - normalizedTiesOn T (centralStrip T (3 * Real.log (Real.log T)))|
      ≤ K / Real.log T) :
    |E T - centralExcess T| ≤ N T * (K / Real.log T) := by
  have he : E T - centralExcess T = N T *
      (E T / N T - normalizedTiesOn T (centralStrip T (3 * Real.log (Real.log T)))) := by
    unfold centralExcess
    rw [mul_sub, mul_comm (N T) (E T / N T), div_mul_cancel₀ _ hn.ne']
  rw [he, abs_mul, abs_of_pos hn]
  exact mul_le_mul_of_nonneg_left h hn.le

/-- Both prefix estimates are evaluated at the same dyadic time. No horizontal
multiplicity, positive-gap or Palm limit is used in this error bound. -/
theorem signed_jump_central_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      |horizontalMean T 0 0 - 1 -
        (centralExcess (2*T) - centralExcess T) / mass (block T)| ≤ C / Real.log T := by
  obtain ⟨K, hK, hstrip⟩ := eventually_ties_outside_three_loglog
  refine ⟨5*K, by positivity, ?_⟩
  filter_upwards [hstrip, twice_top.eventually hstrip, eventually_jump_difference,
    eventually_gt_atTop (1 : ℝ), eventually_count_pos, block_mass_pos,
    prefix_ratio.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)]
    with T hs hs2 hj ht hn hm hratio
  have hn' : 0 < N T := by exact_mod_cast hn
  have hT : 0 < T := zero_lt_one.trans ht
  have hm' : 0 < D T := hm
  have hn2 : 0 < N (2*T) := by rw [total_split hT.le]; positivity
  have hN : N T ≤ 2 * D T := ((div_lt_iff₀ hm').mp hratio).le
  have hlog : 0 < Real.log T := Real.log_pos ht
  have hmono : Real.log T ≤ Real.log (2*T) := Real.log_le_log hT (by linarith)
  have hlarge : K / Real.log (2*T) ≤ K / Real.log T :=
    div_le_div_of_nonneg_left hK hlog hmono
  have h1 := prefix_error hn' hs
  have h2 := (prefix_error hn2 hs2).trans (mul_le_mul_of_nonneg_left hlarge hn2.le)
  have hi : horizontalMean T 0 0 - 1 - (centralExcess (2*T)-centralExcess T) / D T =
      ((E (2*T)-centralExcess (2*T)) - (E T-centralExcess T)) / D T := by
    apply (eq_div_iff hm'.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hm'.ne', hj]
    ring
  rw [hi, abs_div, abs_of_pos hm']
  apply (div_le_iff₀ hm').2
  calc
    _ ≤ |E (2*T)-centralExcess (2*T)| + |E T-centralExcess T| := abs_sub _ _
    _ ≤ N (2*T)*(K/Real.log T) + N T*(K/Real.log T) := add_le_add h2 h1
    _ = (N (2*T) + N T) * (K/Real.log T) := (add_mul _ _ _).symm
    _ ≤ (5*D T)*(K/Real.log T) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg hK hlog.le)
      rw [total_split hT.le]
      linarith only [hN]
    _ = (5*K / Real.log T) * D T := by ring

/-- The single closed zero-gap test suffices for horizontal multiplicity.
The right side is the remaining signed arithmetic estimate. -/
theorem hmh_iff_signed_jump :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ↔
      Tendsto (fun T : ℝ => horizontalMean T 0 0) atTop (𝓝 1) := by
  have hn : ∀ᶠ T : ℝ in atTop, 0 < N T :=
    eventually_count_pos.mono fun T h => by exact_mod_cast h
  constructor
  · intro h
    have he := horizontalMultiplicity_iff_excess_ratio.mp h
    have hz := ((he.comp twice_top).mul twice_ratio).sub (he.mul prefix_ratio)
    simp only [zero_mul, sub_zero] at hz
    have h1 := hz.add_const 1
    rw [zero_add] at h1
    apply h1.congr'
    filter_upwards [hn, twice_top.eventually hn, block_mass_pos, eventually_jump_difference]
      with T h0 h2 hm hj
    change (E (2*T)/N (2*T)*(N (2*T)/D T) - E T/N T*(N T/D T))+1 =
      horizontalMean T 0 0
    field_simp [h0.ne', h2.ne', show D T ≠ 0 from hm.ne'] <;> nlinarith only [hj]
  · intro h
    have h0 := h.sub_const 1
    rw [sub_self] at h0
    have ht : Tendsto tieMean atTop (𝓝 0) :=
      h0.congr' (eventually_ties_eq_horizontal.mono fun _ hh => hh.symm)
    have hp := cumulative_box_limit_of_uniform (q := 0) le_rfl (by
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with T hT
      intro u hu
      have hu' : u = 0 := le_antisymm hu.2 hu.1
      simpa [hu', MontgomeryPositiveGap.sineGapMass, Real.dist_eq] using hT.le)
    have hc : Tendsto (fun T : ℝ => (actualCollision T : ℝ) / N T) atTop (𝓝 1) := by
      simpa [MontgomeryPositiveGap.sineGapMass, full_zero] using hp
    apply (isEquivalent_iff_tendsto_one (hn.mono fun _ hh => hh.ne')).mpr
    change Tendsto (fun T : ℝ => (∑ τ ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T τ : ℝ)^2) / N T) atTop (𝓝 1)
    simpa only [actualCollision_eq_sum_multiplicity_sq, Nat.cast_sum, Nat.cast_pow] using hc

/-- An eventual upper bound on the signed difference of the two central counts
suffices for density one with both the cumulative and dyadic denominators. -/
theorem simple_critical_density_of_central_upper
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (centralExcess (2*T) - centralExcess T) / mass (block T) ≤ ε) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2*T) : ℝ)) atTop (𝓝 1) := by
  apply simpleCritical_of_dyadic_ties
  obtain ⟨C, _, hbound⟩ := signed_jump_central_error
  have hz : Tendsto (fun T : ℝ => C / Real.log T) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε/3 := by linarith
  filter_upwards [hbound, h (ε/3) h3, hz.eventually_lt_const h3,
    eventually_ties_eq_horizontal] with T habs hc he ht
  have hu := (le_abs_self _).trans habs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tieMean_nonneg T)]
  linarith only [hu, hc, he, ht, hε]

#print axioms signed_jump_central_error
#print axioms hmh_iff_signed_jump
#print axioms simple_critical_density_of_central_upper
end RiemannResearch.Analysis.DyadicHMHContour
