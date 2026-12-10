import RiemannResearch.Analysis.PrimeGramUnclippedComparison

/-!
# Bracketing actual signed comparisons on shrinking widths

The strict occurrence count is monotone in width. This lets the arithmetic
cancellation test be made on a multiplicative mesh whose adjacent ratios
tend to one, although the signed detector itself has no monotonicity premise.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPrimeTrace MontgomeryPositiveGap DyadicAnchoredSinePairs

theorem strictOccurrencePairs_monotone (T : ℝ) : Monotone (strictOccurrencePairs T) := by
  classical
  intro u v huv
  unfold strictOccurrencePairs
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases h : 0 < unfoldingScale T * (b.im - a.im) ∧ unfoldingScale T * (b.im - a.im) ≤ u
  · rw [if_pos h, if_pos ⟨h.1, h.2.trans huv⟩]
  · simp only [if_neg h, Nat.zero_le]

/-- Cancellation at the two bounding widths suffices throughout a cell of
asymptotically unit width ratio, on any positive count floor. -/
theorem unclipped_cancellation_of_bracketing {a q b : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : Tendsto a atTop (𝓝 0)) (hpos : ∀ᶠ T in atTop, 0 < a T)
    (hcell : ∀ᶠ T in atTop, a T ≤ q T ∧ q T ≤ b T)
    (hmesh : Tendsto (fun T ↦ b T / a T) atTop (𝓝 1))
    (hfloor : ∀ᶠ T in atTop, δ ≤ mass (block T) * (a T)^3)
    (hleft : Tendsto (fun T ↦ (centeredForwardIncrement T (a T) + primeOnlyHole T (a T)) /
      (a T)^3) atTop (𝓝 0))
    (hright : Tendsto (fun T ↦ (centeredForwardIncrement T (b T) + primeOnlyHole T (b T)) /
      (b T)^3) atTop (𝓝 0)) :
    Tendsto (fun T ↦ (centeredForwardIncrement T (q T) + primeOnlyHole T (q T)) /
      (q T)^3) atTop (𝓝 0) := by
  have hb : Tendsto b atTop (𝓝 0) := by
    have H := hmesh.mul ha
    rw [mul_zero] at H
    exact H.congr' (hpos.mono fun _ h ↦ div_mul_cancel₀ _ h.ne')
  have hq := tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
    (hcell.mono fun _ h ↦ h.1) (hcell.mono fun _ h ↦ h.2)
  have hqp := hpos.and hcell |>.mono fun _ h ↦ h.1.trans_le h.2.1
  have hbp := hqp.and hcell |>.mono fun _ h ↦ h.1.trans_le h.2.2
  have hf {v : ℝ → ℝ} (hv : ∀ᶠ T in atTop, a T ≤ v T) :
      ∀ᶠ T in atTop, δ ≤ mass (block T) * (v T)^3 := by
    filter_upwards [hfloor, hv, hpos, block_mass_pos] with T hFa hl hp hm
    exact hFa.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl 3) hm.le)
  have L := (sharp_pair_law_iff_unclipped_of_count_floor hδ ha hpos hfloor).mpr hleft
  have R := (sharp_pair_law_iff_unclipped_of_count_floor hδ hb hbp
    (hf (hcell.mono fun _ h ↦ h.1.trans h.2))).mpr hright
  have hratio : Tendsto (fun T ↦ q T / a T) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmesh
    · filter_upwards [hpos, hcell] with T hp h
      exact (one_le_div hp).mpr h.1
    · filter_upwards [hpos, hcell] with T hp h
      exact div_le_div_of_nonneg_right h.2 hp.le
  have RB : Tendsto (fun T ↦ forwardMean T (b T) / (a T)^3) atTop (𝓝 (Real.pi^2/9)) := by
    have H := R.mul (hmesh.pow 3)
    simp only [one_pow, mul_one] at H
    apply H.congr'
    filter_upwards [hpos, hbp] with T hA hB
    change _ / _ * (_ / _) ^ 3 = _
    field_simp [hA.ne', hB.ne']
  have P : Tendsto (fun T ↦ forwardMean T (q T) / (a T)^3) atTop (𝓝 (Real.pi^2/9)) := by
    have mono (T : ℝ) (hm : 0 ≤ mass (block T)) {u v : ℝ} (h : u ≤ v) :
        forwardMean T u ≤ forwardMean T v := by
      simp only [forwardMean_eq_nat_count]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (strictOccurrencePairs_monotone T h)) hm
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L RB
    · filter_upwards [hpos, hcell, block_mass_pos] with T ht h hm
      exact div_le_div_of_nonneg_right (mono T hm.le h.1) (pow_nonneg ht.le _)
    · filter_upwards [hpos, hcell, block_mass_pos] with T ht h hm
      exact div_le_div_of_nonneg_right (mono T hm.le h.2) (pow_nonneg ht.le _)
  apply (sharp_pair_law_iff_unclipped_of_count_floor hδ hq hqp (hf (hcell.mono fun _ h ↦ h.1))).mp
  have H := P.div (hratio.pow 3) (by norm_num : (1:ℝ)^3 ≠ 0)
  simp only [one_pow, div_one] at H
  apply H.congr'
  filter_upwards [hpos, hqp] with T hA hQ
  change (forwardMean T (q T) / (a T)^3) / (q T / a T)^3 = forwardMean T (q T) / (q T)^3
  field_simp [hA.ne', hQ.ne']

/-- On growing count scales, signed cancellation forces the actual integer
number of strictly separated occurrence pairs in the dyadic block to diverge. -/
theorem strict_count_grows_of_signed_cancellation {q : ℝ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T)
    (hscale : Tendsto (fun T ↦ mass (block T) * (q T)^3) atTop atTop)
    (hz : Tendsto (fun T ↦ (centeredForwardIncrement T (q T) + primeOnlyHole T (q T)) /
      (q T)^3) atTop (𝓝 0)) :
    Tendsto (fun T ↦ (strictOccurrencePairs T (q T) : ℝ)) atTop atTop := by
  have H := (sharp_pair_law_iff_unclipped_of_count_floor zero_lt_one hq hp
    (hscale.eventually_ge_atTop 1)).mpr hz
  let c := Real.pi^2 / 18
  have hc : 0 < c := by dsimp [c]; positivity
  have hhalf : c < Real.pi^2 / 9 := by dsimp [c]; nlinarith [sq_pos_of_ne_zero Real.pi_ne_zero]
  apply tendsto_atTop.2
  intro D
  filter_upwards [H.eventually_const_lt hhalf, hscale.eventually_ge_atTop (D/c), hp,
    block_mass_pos] with T hcount hsize hq' hm
  have he : (forwardMean T (q T) / (q T)^3) * (mass (block T) * (q T)^3) =
      (strictOccurrencePairs T (q T) : ℝ) := by
    rw [forwardMean_eq_nat_count]
    field_simp [hm.ne', hq'.ne']
  have hs : 0 ≤ mass (block T) * (q T)^3 := by positivity
  rw [← he]
  exact ((div_le_iff₀ hc).mp hsize).trans
    ((mul_comm _ c).le.trans (mul_le_mul_of_nonneg_right hcount.le hs))

/-- On any positive count floor, cancellation produces a genuinely positive
unfolded gap in every sufficiently high dyadic block. -/
theorem positive_dyadic_pair_of_signed_cancellation {q : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T)
    (hf : ∀ᶠ T in atTop, δ ≤ mass (block T) * (q T)^3)
    (hz : Tendsto (fun T ↦ (centeredForwardIncrement T (q T) + primeOnlyHole T (q T)) /
      (q T)^3) atTop (𝓝 0)) :
    ∀ᶠ T in atTop, ∃ a ∈ block T, ∃ b ∈ block T,
      0 < unfoldingScale T * (b.im - a.im) ∧ unfoldingScale T * (b.im - a.im) ≤ q T := by
  classical
  have H := (sharp_pair_law_iff_unclipped_of_count_floor hδ hq hp hf).mpr hz
  filter_upwards [H.eventually_const_lt (show 0 < Real.pi^2/9 by positivity)] with T hT
  by_contra hnone
  have hzero : strictOccurrencePairs T (q T) = 0 := by
    unfold strictOccurrencePairs
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg (fun h ↦ hnone ⟨a, ha, b, hb, h⟩)]
  simp [forwardMean_eq_nat_count, hzero] at hT

end RiemannResearch.Analysis.PrimeGramCurvature
