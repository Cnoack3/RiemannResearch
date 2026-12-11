import RiemannResearch.Analysis.StopLossExteriorPairs
import RiemannResearch.Analysis.SparseFactorialSimplicity
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
import RiemannResearch.Analysis.DyadicInghamPairDeletion
import RiemannResearch.Analysis.ActualDyadicInghamDetectorEquivalence

/-! # What the density and moment estimates give for the omitted collisions

Fujii's third count moment controls the deletion of a small proportion of
occurrence labels, uniformly over the chosen subset. The estimate here is
for the same ordered, multiplicity-weighted distinct-zero pairs as in the
absolute stop-loss criterion.
-/
noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology Asymptotics Classical
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualMontgomeryExceptionalPairs
open GLSSHorizontalThirdMoment ContourWindowExclusion

/-- Indicator of an ordered distinct-root tie touching the excluded set. -/
def omittedPairIndicator (E : Set ℂ) (z t : ℂ) : ℕ :=
  if (z ∈ E ∨ t ∈ E) ∧ z.im = t.im ∧ z ≠ t then 1 else 0

private theorem group_copies (T : ℝ) (f : ℂ → ℕ) :
    (∑ i : Copies T, f i.1.1) = ∑ ρ ∈ cutoff T, zeroMult ρ * f ρ := by
  simp [Copies, Fintype.sum_sigma,
    ← Finset.sum_attach (cutoff T) (fun ρ => zeroMult ρ * f ρ)]

/-- Grouping the occurrence labels recovers the full multiplicity weights. -/
theorem sum_omittedPairIndicator (T : ℝ) (E : Set ℂ) :
    (∑ i : Copies T, ∑ j : Copies T, omittedPairIndicator E i.1.1 j.1.1) = omittedCollisions T E := by
  calc
    _ = ∑ i : Copies T, ∑ t ∈ cutoff T, zeroMult t * omittedPairIndicator E i.1.1 t :=
      Finset.sum_congr rfl (fun i _ => group_copies T _)
    _ = ∑ z ∈ cutoff T, zeroMult z * (∑ t ∈ cutoff T, zeroMult t * omittedPairIndicator E z t) :=
      group_copies T (fun z => ∑ t ∈ cutoff T, zeroMult t * omittedPairIndicator E z t)
    _ = _ := by
      unfold omittedCollisions
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : z ∈ E ∨ t ∈ E <;> by_cases h' : z.im = t.im ∧ z ≠ t <;>
        simp [omittedPairIndicator, distinctZeroPairWeight, h, h']

def omittedLabels (T : ℝ) (E : Set ℂ) : Finset (Copies T) :=
  Finset.univ.filter fun i => i.1.1 ∈ E

private theorem deletion_eq_omitted (T : ℝ) (E : Set ℂ) :
    normalizedPairDeletion T (omittedLabels T E)
      (fun e => (omittedPairIndicator E e.1.1.1 e.2.1.1 : ℝ)) =
      (omittedCollisions T E : ℝ) / (Ncount 0 T : ℝ) := by
  let S : Finset (Copies T) := Finset.univ
  let D := omittedLabels T E
  let f := fun (e : Copies T × Copies T) => (omittedPairIndicator E e.1.1.1 e.2.1.1 : ℝ)
  change ‖(∑ e ∈ S ×ˢ S, f e) - (∑ e ∈ (S \ D) ×ˢ (S \ D), f e)‖ / _ = _
  have hfull : (∑ e ∈ S ×ˢ S, f e) = (omittedCollisions T E : ℝ) := by
    rw [Finset.sum_product]
    dsimp only [S, f]
    exact_mod_cast sum_omittedPairIndicator T E
  have hkeep (i : Copies T) (hi : i ∈ S \ D) : i.1.1 ∉ E := by
    simpa [S, D, omittedLabels] using (Finset.mem_sdiff.mp hi).2
  have hzero : (∑ e ∈ (S \ D) ×ˢ (S \ D), f e) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp he
    simp [f, omittedPairIndicator, hkeep _ hi, hkeep _ hj]
  rw [hfull, hzero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem mask_weight (T : ℝ) (E : Set ℂ) (e : Copies T × Copies T) :
    ‖(omittedPairIndicator E e.1.1.1 e.2.1.1 : ℝ)‖ ≤ 1 * gapWeight T e.1 e.2 := by
  unfold omittedPairIndicator
  split_ifs with h
  · simp [gapWeight, h.2.1]
  · simpa using gapWeight_nonneg T e.1 e.2

/-- A square-root deletion bound for the actual corrected tie statistic.
The constant and starting cutoff are uniform in all marked root sets. -/
theorem omittedCollisions_fujii_bound (hF : FujiiThirdMomentAt 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ E : Set ℂ,
      (omittedCollisions T E : ℝ) / (Ncount 0 T : ℝ) ≤
        B * Real.sqrt (((omittedLabels T E).card : ℝ) / (Ncount 0 T : ℝ)) := by
  obtain ⟨B, hB, hb⟩ := eventually_normalizedPairDeletion_le_of_fujii_dyadic
    (V := ℝ) hF (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hb] with T hT
  intro E
  rw [← deletion_eq_omitted]
  exact hT _ _ (fun e _ => mask_weight T E e)

theorem omittedCollisions_div_count_of_sparse_marks (hF : FujiiThirdMomentAt 2)
    (E : ℝ → Set ℂ)
    (hE : Tendsto (fun T => ((omittedLabels T (E T)).card : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun T => (omittedCollisions T (E T) : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  simpa only [deletion_eq_omitted] using
    (normalizedPairDeletion_tendsto_zero_of_fujii_dyadic hF (by norm_num : (0 : ℝ) ≤ 1)
      (fun T => omittedLabels T (E T))
      (fun T e => (omittedPairIndicator (E T) e.1.1.1 e.2.1.1 : ℝ)) hE
      (Eventually.of_forall fun T e _ => mask_weight T (E T) e))

theorem outside_label_count (T d : ℝ) :
    strictTail T d = ((omittedLabels T (outsideStrip d)).card : ℝ) := by
  unfold strictTail FiniteStrictTail.tail
  rw [← Finset.sum_filter]
  simp [omittedLabels, outsideStrip, copyDisplacement]

/-- Combining the third moment with slope a halves the density exponent.
The constant is uniform in the physical strip width. -/
theorem omittedCollisions_selberg_exponential {a : ℝ} (hD : UniformSelbergDensity a)
    (hF : FujiiThirdMomentAt 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ d ∈ Icc (0 : ℝ) (1 / 2),
      (omittedCollisions T (outsideStrip d) : ℝ) / (Ncount 0 T : ℝ) ≤
        C * Real.exp (-(a / 2) * Real.log T * d) := by
  obtain ⟨B, hB, hb⟩ := omittedCollisions_fujii_bound hF
  obtain ⟨A, hA, ha⟩ := eventually_normalized_strictTail_of_uniformSelberg a hD
  refine ⟨B * Real.sqrt A, by positivity, ?_⟩
  filter_upwards [hb, ha] with T hpair htail
  intro d hd
  have h := hpair (outsideStrip d)
  rw [← outside_label_count] at h
  calc
    _ ≤ B * Real.sqrt (strictTail T d / (Ncount 0 T : ℝ)) := h
    _ ≤ B * Real.sqrt (A * Real.exp (-(a * Real.log T) * d)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (htail d hd)) hB
    _ = _ := by
      rw [Real.sqrt_mul hA, ← Real.exp_half, mul_assoc,
        show -(a * Real.log T) * d / 2 = -(a / 2) * Real.log T * d by ring]

/-- A strip whose width times log T diverges loses o(N) of these ordered
pairs under the stated Selberg density and third-moment inputs. -/
theorem omittedCollisions_div_count_of_selberg_fujii {a : ℝ} (ha : 0 < a)
    (hD : UniformSelbergDensity a) (hF : FujiiThirdMomentAt 2) (d : ℝ → ℝ)
    (hd : ∀ᶠ T : ℝ in atTop, d T ∈ Icc (0 : ℝ) (1 / 2))
    (hlog : Tendsto (fun T => Real.log T * d T) atTop atTop) :
    Tendsto (fun T => (omittedCollisions T (outsideStrip (d T)) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
  apply omittedCollisions_div_count_of_sparse_marks hF
  simpa only [outside_label_count] using SignedOccurrenceSlidingDetector.selberg_exterior_ratio_tendsto
    ha hD d hd hlog

/-- The dyadic Ingham one-log estimate supplies the 4/3 density profile. -/
theorem omittedCollisions_div_count_of_ingham_oneLog (hD : DyadicInghamOneLog)
    (hF : FujiiThirdMomentAt 2) (d : ℝ → ℝ)
    (hd : ∀ᶠ T : ℝ in atTop, d T ∈ Icc (0 : ℝ) (1 / 2))
    (hlog : Tendsto (fun T => Real.log T * d T) atTop atTop) :
    Tendsto (fun T => (omittedCollisions T (outsideStrip (d T)) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) :=
  omittedCollisions_div_count_of_selberg_fujii (by norm_num : 0 < (4 / 3 : ℝ))
    (uniformSelbergDensity_four_thirds_of_dyadic_ingham_one_log hD) hF d hd hlog

/-- A dyadic detector excess estimate can be used in the one-log slot. -/
theorem omittedCollisions_div_count_of_detector (hD : DyadicInghamDetectorExcess)
    (hF : FujiiThirdMomentAt 2) (d : ℝ → ℝ)
    (hd : ∀ᶠ T : ℝ in atTop, d T ∈ Icc (0 : ℝ) (1 / 2))
    (hlog : Tendsto (fun T => Real.log T * d T) atTop atTop) :
    Tendsto (fun T => (omittedCollisions T (outsideStrip (d T)) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) :=
  omittedCollisions_div_count_of_ingham_oneLog
    (DyadicInghamBand.detectorExcess_iff_oneLog_and_cap.mp hD).1 hF d hd hlog

/-- Sparse control of the actual second factorial coefficient gives HMH
and hence the normalized corrected tie limit for any moving strike. -/
theorem correctedTieStopLoss_div_count_of_sparse_second (h : SparseSecondUpper)
    (q : ℝ → ℝ) (hq : ∀ᶠ T in atTop, 0 < q T) :
    Tendsto (fun T => correctedTieStopLoss T (q T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  correctedTieStopLoss_div_count_of_hmh (hmh_and_density_of_sparse_second h).1 q hq

/-- A third-moment bound converts an o(N) count of adjacent ties to HMH.
The resulting stop-loss conclusion still has the occurrence-count denominator. -/
theorem correctedTieStopLoss_div_count_of_fujii_adjacent
    (hF : FujiiThirdMomentAt 2)
    (hA : Tendsto (fun T : ℝ => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (q : ℝ → ℝ) (hq : ∀ᶠ T in atTop, 0 < q T) :
    Tendsto (fun T => correctedTieStopLoss T (q T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  correctedTieStopLoss_div_count_of_hmh (horizontalMultiplicity_iff_excess_ratio.mpr
    ((excess_ratio_zero_iff_ties_of_fujii_dyadic hF).mpr hA)) q hq

/-- On the identical sequence of cutoffs and strips, the relative conclusion
follows from the density and moment inputs while the absolute test is RH. -/
theorem relative_and_absolute_strip_tests {a : ℝ} (ha : 0 < a)
    (hD : UniformSelbergDensity a) (hF : FujiiThirdMomentAt 2)
    (T d : ℕ → ℝ) (hT : Tendsto T atTop atTop) (hd : Tendsto d atTop (𝓝 0))
    (hd0 : ∀ᶠ j in atTop, 0 ≤ d j)
    (hw : Tendsto (fun j => Real.log (T j) * d j) atTop atTop) :
    Tendsto (fun j => (omittedCollisions (T j) (outsideStrip (d j)) : ℝ) /
      (Ncount 0 (T j) : ℝ)) atTop (𝓝 0) ∧
    ((∃ᶠ j in atTop, omittedCollisions (T j) (outsideStrip (d j)) < 2) ↔
      RiemannHypothesis) := by
  refine ⟨?_, frequently_omittedCollisions_lt_two_iff_RH T d hT hd⟩
  obtain ⟨C, _, hbound⟩ := omittedCollisions_selberg_exponential hD hF
  have hr : Tendsto (fun j => (a / 2) * (Real.log (T j) * d j)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hw.eventually_ge_atTop (b / (a / 2))] with j hj
    have hle := (div_le_iff₀ (half_pos ha)).mp hj
    simpa only [mul_comm (a / 2)] using hle
  have hzero := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hr).const_mul C
  simp only [mul_zero] at hzero
  apply squeeze_zero' (Eventually.of_forall fun j => by positivity) _ hzero
  filter_upwards [hT.eventually hbound, hd0,
    hd.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with j h hb hc
  have h' := h (d j) ⟨hb, hc.le⟩
  simpa only [Function.comp_apply, neg_mul, mul_assoc] using h'

end RiemannResearch.Analysis.PrimeCountingWindow
