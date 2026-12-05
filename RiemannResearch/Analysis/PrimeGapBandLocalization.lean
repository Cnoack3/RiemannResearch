import RiemannResearch.Analysis.CriticalPrimeGapEnergy
import RiemannResearch.Analysis.SignedPrimeWideBandPairs
import RiemannResearch.Analysis.ActualConsecutiveModerateGaps

/-! # Deleting exterior and long blocks of consecutive zero occurrences

The Ingham exterior-count estimate and the forward-span tail estimate are
combined at the same physical cutoff, with the original occurrence ranks
and valid-start denominator. See the two research sites for their bounds:
https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/#sine-rh and
https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/proof.html#forward-spacings.
Discarding an entire start leaves all remaining consecutive blocks unchanged. -/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate MontgomeryPositiveGap

open scoped Classical in
def touchedStarts (T : ℝ) (k : ℕ) (E : Finset (Copies T)) : Finset ℕ :=
  (Finset.range (Ncount 0 T - k)).filter fun j =>
    ∃ c ∈ E, ∃ i < k + 1, ((orderedCopies T).symm c).val = j + i

theorem touchedStarts_card_le (T : ℝ) (k : ℕ) (E : Finset (Copies T)) :
    (touchedStarts T k E).card ≤ (k + 1) * E.card := by
  classical
  let f : Copies T × ℕ → ℕ := fun p => ((orderedCopies T).symm p.1).val - p.2
  have h : touchedStarts T k E ⊆ (E ×ˢ Finset.range (k + 1)).image f := by
    intro j hj
    obtain ⟨c, hc, i, hi, hci⟩ := (Finset.mem_filter.mp hj).2
    refine Finset.mem_image.mpr ⟨(c,i), Finset.mem_product.mpr ⟨hc, Finset.mem_range.mpr hi⟩, ?_⟩
    dsimp [f]
    omega
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans_eq (by simp [Nat.mul_comm]))

def forwardSpan (T : ℝ) (k j : ℕ) : ℝ :=
  unfoldingScale T * (cutoffOrdinate T (j + k) - cutoffOrdinate T j)

open scoped Classical in
def longStarts (T : ℝ) (k : ℕ) (R : ℝ) : Finset ℕ :=
  (Finset.range (Ncount 0 T - k)).filter fun j => R < forwardSpan T k j

theorem longStarts_card (T : ℝ) (k : ℕ) (R : ℝ) :
    (longStarts T k R).card = forwardSpacingTailCount T k R := rfl

open scoped Classical in
def discardedGapStarts (T : ℝ) (k : ℕ) (g R : ℝ) : Finset ℕ :=
  touchedStarts T k (Finset.univ \ wideInghamPairBand T g) ∪ longStarts T k R

open scoped Classical in
theorem discardedGapStarts_card_le (T : ℝ) (k : ℕ) (g R : ℝ) :
    (discardedGapStarts T k g R).card ≤
      (k + 1) * (Finset.univ \ wideInghamPairBand T g).card + forwardSpacingTailCount T k R := by
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (touchedStarts_card_le ..) (le_of_eq rfl))

theorem discardedGapStarts_subset (T : ℝ) (k : ℕ) (g R : ℝ) :
    discardedGapStarts T k g R ⊆ Finset.range (Ncount 0 T - k) := by
  classical
  intro j hj
  rcases Finset.mem_union.mp hj with h | h <;> exact (Finset.mem_filter.mp h).1

theorem movingForwardTailFraction_tendsto (k : ℕ) (R : ℝ → ℝ)
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun T => (forwardSpacingTailCount T k (R T) : ℝ) /
      ((Ncount 0 T - k : ℕ) : ℝ)) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r : ℝ := ((k : ℝ) + 1) / ε
  have hr : 0 < r := div_pos (by positivity) hε
  have he : (k : ℝ) / r < ε := (div_lt_iff₀ hr).mpr (by
    dsimp [r]
    field_simp [hε.ne']; linarith)
  filter_upwards [hR.eventually_ge_atTop r, eventually_forwardSpacingTailFraction_lt k hr he]
    with T ht h
  have hs : longStarts T k (R T) ⊆ longStarts T k r := by
    intro j hj
    obtain ⟨hv, hl⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hv, ht.trans_lt hl⟩
  have hc : (forwardSpacingTailCount T k (R T) : ℝ) ≤ (forwardSpacingTailCount T k r : ℝ) := by
    exact_mod_cast Finset.card_le_card hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)).trans_lt h

private theorem height_div_validStarts_tendsto (k : ℕ) :
    Tendsto (fun T : ℝ => T / ((Ncount 0 T - k : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hv := validFraction_tendsto (fun _ : ℝ => k)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have h := tendsto_height_div_zero_count.div hv (by norm_num : (1 : ℝ) ≠ 0)
  simp only [zero_div] at h
  exact h.congr' (by
    filter_upwards [eventually_count_pos] with T ht
    have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    exact div_div_div_cancel_right₀ hn _ _)

open scoped Classical in
theorem discardedGapFraction_tendsto (k : ℕ) (g R : ℝ → ℝ)
    (hg : ∀ᶠ T in atTop, 0 ≤ g T) (hR : Tendsto R atTop atTop) :
    Tendsto (fun T => ((discardedGapStarts T k (g T) (R T)).card : ℝ) /
      ((Ncount 0 T - k : ℕ) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hfar⟩ := wideInghamBand_exterior_bound
  have hu := ((height_div_validStarts_tendsto k).const_mul (((k : ℝ) + 1) * C)).add
    (movingForwardTailFraction_tendsto k R hR)
  simp only [mul_zero, zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.Eventually.of_forall (fun T => by positivity)
  · filter_upwards [hfar, hg, eventually_ge_atTop (0 : ℝ)] with T hF hm ht
    have he : Real.exp (-(g T)) ≤ 1 := by
      simpa using (Real.exp_le_exp.mpr (neg_nonpos.mpr hm))
    have hE := (hF (g T) hm).trans (mul_le_of_le_one_right (mul_nonneg hC ht) he)
    have hc := discardedGapStarts_card_le T k (g T) (R T)
    have hc' : ((discardedGapStarts T k (g T) (R T)).card : ℝ) ≤
        ((k : ℝ) + 1) * ((Finset.univ \ wideInghamPairBand T (g T)).card : ℝ)
          + (forwardSpacingTailCount T k (R T) : ℝ) := by exact_mod_cast hc
    have hb := hc'.trans (add_le_add
      (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (k : ℝ) + 1)) le_rfl)
    have hd := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (Ncount 0 T - k) : (0 : ℝ) ≤ _)
    convert hd using 1 <;> ring

def originalGapTestAverage (T : ℝ) (k : ℕ) (w : ℕ → ℂ) : ℂ :=
  (∑ j ∈ Finset.range (Ncount 0 T - k), w j) / ((Ncount 0 T - k : ℕ) : ℂ)

open scoped Classical in
def retainedGapTestAverage (T : ℝ) (k : ℕ) (g R : ℝ) (w : ℕ → ℂ) : ℂ :=
  (∑ j ∈ Finset.range (Ncount 0 T - k) \ discardedGapStarts T k g R, w j) /
    ((Ncount 0 T - k : ℕ) : ℂ)

theorem boundedGapTest_deletion_le (T : ℝ) (k : ℕ) (g R B : ℝ) (w : ℕ → ℂ)
    (hw : ∀ j ∈ Finset.range (Ncount 0 T - k), ‖w j‖ ≤ B) :
    ‖originalGapTestAverage T k w - retainedGapTestAverage T k g R w‖ ≤
      B * (((discardedGapStarts T k g R).card : ℝ) / ((Ncount 0 T - k : ℕ) : ℝ)) := by
  classical
  let E := discardedGapStarts T k g R
  have hs := discardedGapStarts_subset T k g R
  have hid := Finset.sum_sdiff (f := w) hs
  have heq : (∑ j ∈ Finset.range (Ncount 0 T - k), w j) -
      (∑ j ∈ Finset.range (Ncount 0 T - k) \ E, w j) = ∑ j ∈ E, w j := by
    rw [← hid]
    abel
  have hsum : ‖∑ j ∈ E, w j‖ ≤ (E.card : ℝ) * B := by
    refine (_root_.norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_sum (s := E) (fun j hj => hw j (hs hj))
    simpa using h
  unfold originalGapTestAverage retainedGapTestAverage
  rw [← sub_div, heq, norm_div]
  have hd := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Ncount 0 T - k) : (0 : ℝ) ≤ _)
  rw [Complex.norm_natCast]
  exact hd.trans_eq (by dsimp [E]; ring)

theorem boundedGapTest_deletion_tendsto (k : ℕ) (g R : ℝ → ℝ)
    (hg : ∀ᶠ T in atTop, 0 ≤ g T) (hR : Tendsto R atTop atTop)
    (w : ℝ → ℕ → ℂ) (B : ℝ)
    (hw : ∀ᶠ T in atTop, ∀ j ∈ Finset.range (Ncount 0 T - k), ‖w T j‖ ≤ B) :
    Tendsto (fun T => originalGapTestAverage T k (w T) -
      retainedGapTestAverage T k (g T) (R T) (w T)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hu := (discardedGapFraction_tendsto k g R hg hR).const_mul B
  simp only [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.Eventually.of_forall (fun T => norm_nonneg _)
  · filter_upwards [hw] with T h
    exact boundedGapTest_deletion_le T k (g T) (R T) B (w T) h

/-- For the physical height unfolding, the full joint gap law is equivalent
to the Fourier evaluations on precisely the original short, in-band blocks.
The prime orders are the nearest integers at the microscopic scale. -/
theorem unfoldedBlockLaw_iff_retained_prime_characters (p : Nat.Primes) (d : ℕ)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (g R : ℝ → ℝ)
    (hg : ∀ᶠ T in atTop, 0 ≤ g T) (hR : Tendsto R atTop atTop) :
    Tendsto (fun T => unfoldedBlockLaw T d) atTop (𝓝 μ) ↔
      ∀ ξ : EuclideanSpace ℝ (Fin d), Tendsto (fun T =>
        retainedGapTestAverage T d (g T) (R T)
          (blockPhase T (roundedBlockFrequencies p T ξ))) atTop
          (𝓝 (charFun (μ : Measure _) ξ)) := by
  have hv := validFraction_tendsto (fun _ : ℝ => d)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hvalid := valid_eventually (fun _ : ℝ => d) hv
  have herr (ξ : EuclideanSpace ℝ (Fin d)) :
      Tendsto (fun T => validBlockTransform T (fun r => Real.log T / (2 * Real.pi) * ξ r) -
        retainedGapTestAverage T d (g T) (R T) (blockPhase T (roundedBlockFrequencies p T ξ)))
        atTop (𝓝 0) := by
    have hround : Tendsto (fun T => validBlockTransform T (roundedBlockFrequencies p T ξ) -
        validBlockTransform T (fun r => Real.log T / (2 * Real.pi) * ξ r)) atTop (𝓝 0) := by
      have hb := (height_div_validStarts_tendsto d).const_mul ((d : ℝ) * (Real.log (p : ℕ) / 2))
      simp only [mul_zero] at hb
      apply squeeze_zero_norm' _ hb
      filter_upwards [eventually_ge_atTop (0 : ℝ), hvalid] with T hT hN
      simpa only [mul_div_assoc] using rounded_validBlockTransform_error hT (by omega) p ξ
    have hdel := boundedGapTest_deletion_tendsto d g R hg hR
      (fun T => blockPhase T (roundedBlockFrequencies p T ξ)) 1
      (.of_forall fun T j _ => (OrdinateLagPhase.norm_phase ..).le)
    change Tendsto (fun T => validBlockTransform T (roundedBlockFrequencies p T ξ) - _) _ _ at hdel
    have he := hdel.sub hround
    simpa only [sub_sub_sub_cancel_left, sub_zero] using he
  constructor
  · intro hw ξ
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro x hx
    change Tendsto (fun n : ℕ => retainedGapTestAverage (x n) d (g (x n)) (R (x n))
      (blockPhase (x n) (roundedBlockFrequencies p (x n) ξ))) atTop (𝓝 (charFun (μ : Measure _) ξ))
    have hf := (unfoldedBlockLaw_tendsto_iff d x hx μ).mp (hw.comp hx) ξ
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using hf.sub ((herr ξ).comp hx)
  · intro hw
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro x hx
    apply (unfoldedBlockLaw_tendsto_iff d x hx μ).mpr
    intro ξ
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      ((herr ξ).comp hx).add ((hw ξ).comp hx)

#print axioms boundedGapTest_deletion_tendsto
#print axioms unfoldedBlockLaw_iff_retained_prime_characters

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
