import RiemannResearch.Analysis.HMHAdjacentShortfall

/-! # Relative shortfall of strictly positive adjacent zero gaps

At twice the requested width the unit-row second moment bounds every labelled pair
by a boundary-free combination of the horizontal multiplicity excess and the positive
adjacent shortfall. The height and width may vary together at any rate.
-/

noncomputable section
open Filter Asymptotics Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryPositiveGap ActualZeroCollisionCertificate
  OrdinateCollisionCertificate AdjacentShortfallPairBound SinePalmGapBlockSieve
  MicroscopicRankCover

local notation "HMH" =>
  ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
    ~[atTop] (fun T => (Ncount 0 T : ℝ)))

/-- Strictly positive adjacent-gap shortfall, per occurrence and per unit strike. -/
def relativePositiveAdjacentShortfall (T r : ℝ) : ℝ :=
  positiveAdjacentShortfall T r / ((Ncount 0 T : ℝ) * r)

private theorem relativePositiveAdjacentShortfall_nonneg (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ relativePositiveAdjacentShortfall T r := by
  unfold relativePositiveAdjacentShortfall positiveAdjacentShortfall
  apply div_nonneg _ (mul_nonneg (Nat.cast_nonneg _) hr)
  refine Finset.sum_nonneg fun i _ => ?_
  split <;> positivity

/-- Boundary-free upper bound for the inclusive all-pairs coefficient. The excess
counts ordered equal-height pairs of distinct labels. -/
theorem firstCoeff_sq_le_excess_add_positiveAdjacent {T q : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hq : 0 < q) (hu : q ≤ 1) :
    firstUnfoldedCoeff T q ^ 2 ≤ unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) *
      ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) +
       positiveAdjacentShortfall T (2*q) / ((Ncount 0 T : ℝ) * q)) := by
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have h := actual_firstCoeff_sq_mul_le_adjacentShortfall hT hu (show q ≤ 2*q by linarith)
  rw [show 2*q-q=q by ring, adjacentShortfall_eq_genuineGapShortfall,
    genuineGapShortfall_split_ties T (by positivity : 0 ≤ 2*q)] at h
  have hties := twice_retainedZeroGapCount_le_orderedExcess T Finset.univ
  rw [retainedZeroGapCount_univ] at hties
  have hties' : 2 * (zeroInteriorGapCount T : ℝ) ≤ (occurrenceExcess (copyOrdinate T) : ℝ) := by
    exact_mod_cast hties
  have hM : 0 ≤ unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) := by
    unfold unitRowSecondMoment; positivity
  calc
    _ ≤ _ := (le_div_iff₀ hq).2 h
    _ = unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) *
        ((2 * (zeroInteriorGapCount T : ℝ)) / (Ncount 0 T : ℝ) +
         positiveAdjacentShortfall T (2*q) / ((Ncount 0 T : ℝ) * q)) := by
        field_simp [hn, hq.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right hties' (Nat.cast_nonneg _)) le_rfl) hM

/-- The positive adjacent put at any positive strike is bounded by the actual
inclusive pair count at the same strike, with no multiplicity hypothesis. -/
theorem relativePositiveAdjacentShortfall_le_firstCoeff {T r : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hr : 0 < r) :
    relativePositiveAdjacentShortfall T r ≤ firstUnfoldedCoeff T r := by
  apply le_trans _ (genuineGapShortfall_div_le_firstCoeff hT hN hr)
  unfold relativePositiveAdjacentShortfall
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [genuineGapShortfall_split_ties T hr.le]
  exact le_add_of_nonneg_left (mul_nonneg hr.le (Nat.cast_nonneg _))

/-- On any positive width schedule, decay of the actual inclusive count gives
strictly positive adjacent shortfall decay at the same strike. -/
theorem positiveAdjacent_tendsto_of_firstCoeff {r : ℝ → ℝ}
    (hr : ∀ᶠ T in atTop, 0 < r T)
    (h : Tendsto (fun T => firstUnfoldedCoeff T (r T)) atTop (𝓝 0)) :
    Tendsto (fun T => relativePositiveAdjacentShortfall T (r T)) atTop (𝓝 0) := by
  apply squeeze_zero' (hr.mono fun T hw => relativePositiveAdjacentShortfall_nonneg T hw.le) _ h
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hr] with T hT hN hw
  exact relativePositiveAdjacentShortfall_le_firstCoeff hT hN hw

/-- Arbitrarily slow normalized positive-adjacent shortfall decay at twice the
requested width suffices under HMH and the fixed-width third moment. -/
theorem firstCoeff_tendsto_of_positiveAdjacent (hm : HMH)
    (hwin : BoundedRankWindowMoment (1 / Real.pi) 1) {q : ℝ → ℝ}
    (hq : ∀ᶠ T in atTop, 0 < q T) (hsmall : Tendsto q atTop (𝓝 0))
    (hp : Tendsto (fun T => relativePositiveAdjacentShortfall T (2 * q T)) atTop (𝓝 0)) :
    Tendsto (fun T => firstUnfoldedCoeff T (q T)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hrow⟩ := bounded_unitRowSecondMoment_of_thirdWindow hwin
  let B := fun T : ℝ => C * ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) +
      2 * relativePositiveAdjacentShortfall T (2 * q T))
  have hb : Tendsto B atTop (𝓝 0) := by
    simpa only [B, mul_zero, add_zero] using
      (((horizontalMultiplicity_iff_excess_ratio.mp hm).add (hp.const_mul 2)).const_mul C)
  have hs : Tendsto (fun T => Real.sqrt (B T)) atTop (𝓝 0) := by simpa using hb.sqrt
  apply squeeze_zero' _ _ hs
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    rw [actual_pairMass T _ hT]; unfold pairMass laterCount; positivity
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hq,
      hsmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1), hrow] with T hT hN hw hu hM
    have hh := firstCoeff_sq_le_excess_add_positiveAdjacent hT hN hw hu.le
    have hN' : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have he : positiveAdjacentShortfall T (2*q T) / ((Ncount 0 T : ℝ) * q T) =
        2 * relativePositiveAdjacentShortfall T (2*q T) := by
      unfold relativePositiveAdjacentShortfall
      field_simp [hN', hw.ne']
    rw [he] at hh
    have ha := relativePositiveAdjacentShortfall_nonneg T (show 0 ≤ 2 * q T by positivity)
    have hh' : firstUnfoldedCoeff T (q T) ^ 2 ≤ B T :=
      hh.trans (mul_le_mul_of_nonneg_right hM (by positivity))
    exact Real.le_sqrt_of_sq_le hh'

/-- Quantification over all positive shrinking widths absorbs the factor of two. -/
theorem allShrinking_firstCoeff_iff_positiveAdjacent (hm : HMH)
    (hwin : BoundedRankWindowMoment (1 / Real.pi) 1) :
    (∀ q : ℝ → ℝ, (∀ᶠ T in atTop, 0 < q T) → Tendsto q atTop (𝓝 0) →
      Tendsto (fun T => firstUnfoldedCoeff T (q T)) atTop (𝓝 0)) ↔
    (∀ q : ℝ → ℝ, (∀ᶠ T in atTop, 0 < q T) → Tendsto q atTop (𝓝 0) →
      Tendsto (fun T => relativePositiveAdjacentShortfall T (q T)) atTop (𝓝 0)) := by
  constructor
  · intro h q hq hs
    exact positiveAdjacent_tendsto_of_firstCoeff hq (h q hq hs)
  · intro h q hq hs
    apply firstCoeff_tendsto_of_positiveAdjacent hm hwin hq hs
    apply h (fun T => 2*q T) (hq.mono fun _ hw => mul_pos (by norm_num) hw)
    simpa only [mul_zero] using hs.const_mul 2

/-- A fixed strike is tested for all sufficiently large heights before the next
smaller strike is selected. The allowed height threshold may depend on the strike. -/
theorem dyadic_firstCoeff_small_iff_positiveAdjacent (hm : HMH)
    (hwin : BoundedRankWindowMoment (1 / Real.pi) 1) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      firstUnfoldedCoeff T ((1/2 : ℝ)^j) ≤ ε) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      relativePositiveAdjacentShortfall T ((1/2 : ℝ)^j) ≤ ε) := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with j hj
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hj] with T ht hn hh
    exact (relativePositiveAdjacentShortfall_le_firstCoeff ht hn (by positivity)).trans hh
  · intro h ε hε
    obtain ⟨C,hC,hrow⟩ := bounded_unitRowSecondMoment_of_thirdWindow hwin
    let δ := ε^2 / (3*(C+1))
    have hd : 0 < δ := by dsimp [δ]; positivity
    have hd' : 3*(C+1)*δ = ε^2 := by
      dsimp [δ]; field_simp [show C+1 ≠ 0 by positivity]
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (h δ hd)
    refine eventually_atTop.mpr ⟨J+1, ?_⟩
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hk : J ≤ k := by omega
    have hE := (horizontalMultiplicity_iff_excess_ratio.mp hm).eventually_lt_const hd
    filter_upwards [hJ k hk, hE, hrow, eventually_gt_atTop (1 : ℝ), eventually_count_pos]
      with T hS hE hr ht hn
    let q := (1/2 : ℝ)^(k+1)
    have hw : 0 < q := by dsimp [q]; positivity
    have hu : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have he : 2 * q = (1/2 : ℝ)^k := by dsimp [q]; rw [pow_succ]; ring
    have hbudget := firstCoeff_sq_le_excess_add_positiveAdjacent ht hn hw hu
    have hN' : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hs : positiveAdjacentShortfall T (2*q) / ((Ncount 0 T : ℝ) * q) =
        2 * relativePositiveAdjacentShortfall T ((1/2 : ℝ)^k) := by
      rw [← he]; unfold relativePositiveAdjacentShortfall
      field_simp [hN', hw.ne']
    rw [hs] at hbudget
    let a := (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) +
      2 * relativePositiveAdjacentShortfall T ((1/2 : ℝ)^k)
    have ha : 0 ≤ a := by
      have := relativePositiveAdjacentShortfall_nonneg T (r := (1/2 : ℝ)^k) (by positivity)
      dsimp [a]; positivity
    have hu' : a ≤ 3*δ := by dsimp [a]; linarith only [hE,hS]
    have hh : firstUnfoldedCoeff T q ^ 2 ≤ C*(3*δ) :=
      hbudget.trans ((mul_le_mul_of_nonneg_right hr ha).trans (mul_le_mul_of_nonneg_left hu' hC))
    change firstUnfoldedCoeff T q ≤ ε
    by_contra! hbad
    have hsq := mul_self_lt_mul_self hε.le hbad
    nlinarith only [hh, hd',hd,hsq]

#print axioms dyadic_firstCoeff_small_iff_positiveAdjacent
#print axioms firstCoeff_sq_le_excess_add_positiveAdjacent
#print axioms allShrinking_firstCoeff_iff_positiveAdjacent

end RiemannResearch.Analysis.PrimeCountingWindow
