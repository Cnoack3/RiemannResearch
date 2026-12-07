import RiemannResearch.Analysis.DyadicHMHContour
import RiemannResearch.Analysis.GLSSHorizontalThirdMoment

/-!
# Closed interval endpoints of the signed zero-pair comparison

All counts use ordered distinct occurrence labels. Joining two closed intervals
duplicates the whole common endpoint. At zero that endpoint includes the self
term of the signed horizontal jump and all tied partners.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SignedPairEndpoints

open DyadicPrimeGapZeroMode ActualZeroCollisionCertificate MicroscopicRankCover
open GLSSPrimeTwoBand GLSSHorizontalThirdMoment

/-- Exact accounting for an endpoint shared by two closed intervals. -/
theorem horizontal_join (T l b r : ℝ) :
    horizontalMean T l b + horizontalMean T b r =
      horizontalMean T l r + horizontalMean T b b := by
  unfold horizontalMean
  rw [← anchorMean_add, ← anchorMean_add]
  apply congrArg (anchorMean T)
  funext x
  ring

/-- Every fixed singleton reads its entire dyadic atom. -/
theorem singleton_identity {T : ℝ} (ht : 2 * Real.pi < T) (hn : (signedRanks T).Nonempty)
    (b : ℝ) :
    horizontalMean T b b = (if b = 0 then 1 else 0) + actualIntervalMean T b b := by
  have he := actual_zeroMode_edge_split (l := b) (r := b) ht le_rfl hn
  have hs : smoothEdgeMean T b b = 0 := by simp [smoothEdgeMean, anchorMean]
  have hw : selfWeight b b = (if b = 0 then 1 else 0) := by
    by_cases hb : b = 0
    · simp [selfWeight, hb]
    · have h : ¬ (b ≤ 0 ∧ 0 ≤ b) := fun hh => hb (le_antisymm hh.1 hh.2)
      simp [selfWeight, hb, h]
  rw [hs, hw] at he
  linarith

theorem actual_nonneg (T l r : ℝ) : 0 ≤ actualIntervalMean T l r := by
  unfold actualIntervalMean
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by unfold weight; split_ifs <;> norm_num

theorem actual_nested (T : ℝ) {a l r b : ℝ} (ha : a ≤ l) (hb : r ≤ b) :
    actualIntervalMean T l r ≤ actualIntervalMean T a b := by
  unfold actualIntervalMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  unfold weight
  split_ifs <;> grind

/-- The positive part of the zero jump is bounded by any fixed interval
containing zero, up to its width and an arbitrarily small error. -/
theorem origin_comparison {l r : ℝ} (hl : l ≤ 0) (hr : 0 ≤ r)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ horizontalMean T 0 0 ∧
      horizontalMean T 0 0 < horizontalMean T l r + (r-l) + η := by
  have h := actual_sub_horizontal_tendsto (hl.trans hr)
  have hlim : (r-l) - selfWeight l r < (r-l)-1+η := by
    simp only [selfWeight, hl, hr, and_self, if_true]
    linarith
  filter_upwards [eventually_gt_atTop (2*Real.pi), eventually_anchor_nonempty,
    h.eventually_lt_const hlim] with T ht hn he
  have hz := singleton_identity ht hn 0
  simp only [if_true] at hz
  have hle := actual_nested T hl hr
  have hp := actual_nonneg T 0 0
  constructor <;> linarith only [hz,hp,hle,he]

/-- Arbitrarily small fixed surrounding intervals with a one-sided upper
estimate suffice to control the origin. The height threshold comes after
the interval is chosen. This premise imposes no sine limit on those intervals. -/
theorem glss_counts_of_small_signed_windows
    (h : ∀ ε : ℝ, 0 < ε → ∃ l r : ℝ, l ≤ 0 ∧ 0 ≤ r ∧ r-l < ε ∧
      ∀ᶠ T : ℝ in atTop, horizontalMean T l r ≤ 1+ε) : GLSSCountAsymptotics := by
  apply glss_counts_of_horizontal_multiplicity
  apply DyadicHMHContour.hmh_iff_signed_jump.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨l,r,hl,hr,hw,hu⟩ := h (ε/3) (by positivity)
  filter_upwards [hu, origin_comparison hl hr (show 0 < ε/3 by positivity)] with T hT hc
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1)]
  linarith only [hT,hc.2,hw]

/-- The origin test alone is exactly the earlier prime-two gap obligation
once Fujii's fixed third count moment is supplied. -/
theorem origin_limit_iff_prime_two (hw : BoundedRankWindowMoment (1 / Real.pi) 1)
    (g : ℝ → ℝ) (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    Tendsto (fun T : ℝ => horizontalMean T 0 0) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
        bandScore T (g T) H / (Ncount 0 T : ℝ) < ε := by
  rw [← glss_counts_iff_bandScore_of_thirdWindow hw g hg, ← DyadicHMHContour.hmh_iff_signed_jump]
  exact ⟨glss_counts_of_horizontal_multiplicity, fun h => h.horizontal⟩

end RiemannResearch.Analysis.SignedPairEndpoints


/-! # A countable family of signed horizontal comparisons -/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicPrimeGapZeroMode

open MontgomeryPositiveGap

private theorem intervalTarget (a b : ℝ) :
    (∫ u in a..b, DyadicAnchoredSinePairs.sineDensity u) = sineGapMass b - sineGapMass a := by
  have h : Continuous DyadicAnchoredSinePairs.sineDensity := by
    unfold DyadicAnchoredSinePairs.sineDensity
    fun_prop
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (h.intervalIntegrable 0 a) (h.intervalIntegrable a b)
  change sineGapMass a + _ = sineGapMass b at hs
  linarith

private theorem meanLaw_iff_signed {l r : ℝ} (lr : l ≤ r) :
    Tendsto (fun T => actualIntervalMean T l r) atTop (𝓝 (sineGapMass r - sineGapMass l)) ↔
      Tendsto (fun T => horizontalMean T l r) atTop
        (𝓝 (selfWeight l r - ∫ u in l..r, Real.sinc (Real.pi*u)^2)) := by
  have he := zeroMode_sine_iff_horizontal_argument (fun _ => 2) (fun _ => 3) lr
  simp only [phaseMoment_zero, intervalTarget] at he
  constructor
  · intro ht
    exact he.mp ((Complex.continuous_ofReal.tendsto _).comp ht)
  · intro ht
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (he.mpr ht)

private theorem mean_join (T : ℝ) {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r) :
    actualIntervalMean T l m + actualIntervalMean T m r =
      actualIntervalMean T l r + actualIntervalMean T m m := by
  unfold actualIntervalMean
  rw [← add_div, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  unfold weight
  split_ifs <;> grind

private theorem mass_neg (x : ℝ) : sineGapMass (-x) = -sineGapMass x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    DyadicAnchoredSinePairs.sineDensity
  have he (u : ℝ) : DyadicAnchoredSinePairs.sineDensity (-u) = DyadicAnchoredSinePairs.sineDensity u := by
    simp [DyadicAnchoredSinePairs.sineDensity]
  simp only [he, neg_zero] at h
  change (∫ u in (0:ℝ)..(-x), DyadicAnchoredSinePairs.sineDensity u) =
    - (∫ u in (0:ℝ)..x, DyadicAnchoredSinePairs.sineDensity u)
  rw [h, intervalIntegral.integral_symm (a := -x) (b := 0)]

private theorem mass_zero : sineGapMass 0 = 0 := by simp [sineGapMass]

private theorem forward_all_of_rational
    (h : ∀ q : ℚ, 0 < q → Tendsto (fun T => actualIntervalMean T 0 (q:ℝ))
      atTop (𝓝 (sineGapMass q))) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => actualIntervalMean T 0 r) atTop (𝓝 (sineGapMass r)) := by
  apply tendsto_order.2
  constructor
  · intro v hv
    rcases eq_or_lt_of_le hr with he | hp
    · subst r
      rw [mass_zero] at hv
      exact Eventually.of_forall fun T => hv.trans_le (SignedPairEndpoints.actual_nonneg T 0 0)
    · let a := max 0 (r - (sineGapMass r - v)/2)
      have ha : a < r := max_lt_iff.mpr ⟨hp, by linarith⟩
      obtain ⟨q,hq,hqr⟩ := exists_rat_btwn ha
      have hqp : 0 < (q:ℝ) := (le_max_left _ _).trans_lt hq
      have hnear := (le_max_right 0 (r - (sineGapMass r-v)/2)).trans hq.le
      have hstep := (sineGapMass_increment_bounds hqr.le).2
      have hu : v < sineGapMass q := by linarith
      exact ((h q (by exact_mod_cast hqp)).eventually_const_lt hu).mono fun T hT =>
        hT.trans_le (SignedPairEndpoints.actual_nested T le_rfl hqr.le)
  · intro v hv
    obtain ⟨q,hq,hqb⟩ := exists_rat_btwn (show r < r + (v-sineGapMass r)/2 by linarith)
    have hqp : 0 < (q:ℝ) := hr.trans_lt hq
    have hstep := (sineGapMass_increment_bounds hq.le).2
    have hu : sineGapMass q < v := by linarith
    exact ((h q (by exact_mod_cast hqp)).eventually_lt_const hu).mono fun T hT =>
      (SignedPairEndpoints.actual_nested T le_rfl hq.le).trans_lt hT

/-- A single ray of tests suffices: rational positive gaps with the lower endpoint zero.
The counts include all equal-ordinate partners other than the specified self. -/
theorem signed_all_of_rational_forward
    (h : ∀ q : ℚ, 0 < q → Tendsto (fun T => horizontalMean T 0 q) atTop
      (𝓝 (selfWeight 0 q - ∫ u in (0:ℝ)..(q:ℝ), Real.sinc (Real.pi*u)^2)))
    {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => horizontalMean T l r) atTop
      (𝓝 (selfWeight l r - ∫ u in l..r, Real.sinc (Real.pi*u)^2)) := by
  have hf (q : ℝ) (hq : 0 ≤ q) : Tendsto (fun T => actualIntervalMean T 0 q) atTop
      (𝓝 (sineGapMass q)) := by
    apply forward_all_of_rational _ hq
    intro x hx
    have hx' : (0:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx.le
    simpa only [mass_zero, sub_zero] using (meanLaw_iff_signed hx').mpr (h x hx)
  have hd (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun T => actualIntervalMean T a a) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le ha with h0 | hp
    · subst a
      simpa only [mass_zero] using hf 0 le_rfl
    apply tendsto_order.2
    refine ⟨fun v hv => Eventually.of_forall fun T => hv.trans_le (SignedPairEndpoints.actual_nonneg T a a), ?_⟩
    intro v hv
    let b := max 0 (a-v/2)
    have hb : b < a := max_lt_iff.mpr ⟨hp, by linarith⟩
    have hnear : a - v/2 ≤ b := le_max_right _ _
    have hs := (sineGapMass_increment_bounds hb.le).2
    have hu : sineGapMass a - sineGapMass b < v := by linarith
    filter_upwards [((hf a ha).sub (hf b (le_max_left _ _))).eventually_lt_const hu] with T hT
    have hle : actualIntervalMean T a a + actualIntervalMean T 0 b ≤ actualIntervalMean T 0 a := by
      unfold actualIntervalMean
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      unfold weight
      split_ifs <;> grind
    change actualIntervalMean T 0 a - actualIntervalMean T 0 b < v at hT
    linarith
  have hpos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      Tendsto (fun T => actualIntervalMean T a b) atTop (𝓝 (sineGapMass b - sineGapMass a)) := by
    have ht := ((hf b (ha.trans hab)).sub (hf a ha)).add (hd a ha)
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards with T
    change actualIntervalMean T 0 b - actualIntervalMean T 0 a + actualIntervalMean T a a = _
    linarith only [mean_join T ha hab]
  apply (meanLaw_iff_signed hlr).mp
  by_cases h0 : 0 ≤ l
  · exact hpos h0 hlr
  by_cases hr : r ≤ 0
  · have ht := hpos (neg_nonneg.mpr hr) (neg_le_neg hlr)
    simpa only [actualIntervalMean_reflect, mass_neg, neg_sub_neg] using ht
  · have hn := hpos (a := 0) (b := -l) le_rfl (neg_nonneg.mpr (le_of_not_ge h0))
    have hn' : Tendsto (fun T => actualIntervalMean T l 0) atTop (𝓝 (-sineGapMass l)) := by
      have he (T : ℝ) : actualIntervalMean T l 0 = actualIntervalMean T 0 (-l) := by
        simpa only [neg_neg, neg_zero] using actualIntervalMean_reflect T 0 (-l)
      simpa only [he, mass_neg, mass_zero, sub_zero] using hn
    have ht := (hn'.add (hf r (le_of_not_ge hr))).sub (hd 0 le_rfl)
    rw [sub_zero, neg_add_eq_sub] at ht
    apply ht.congr'
    filter_upwards with T
    change actualIntervalMean T l 0 + actualIntervalMean T 0 r - actualIntervalMean T 0 0 = _
    linarith only [mean_join T (le_of_not_ge h0) (le_of_not_ge hr)]

/-- Testing one centered closed interval at each strictly positive rational radius
is necessary and sufficient. Small radii enforce the singleton limit. -/
theorem signed_all_iff_centered_rational :
    (∀ l r : ℝ, l ≤ r → Tendsto (fun T => horizontalMean T l r) atTop
      (𝓝 (selfWeight l r - ∫ u in l..r, Real.sinc (Real.pi*u)^2))) ↔
    (∀ q : ℚ, 0 < q → Tendsto (fun T => horizontalMean T (-(q:ℝ)) q) atTop
      (𝓝 (selfWeight (-(q:ℝ)) q - ∫ u in (-(q:ℝ))..(q:ℝ), Real.sinc (Real.pi*u)^2))) := by
  constructor
  · intro h q hq
    apply h
    have hp : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
    linarith
  · intro h
    have hs (q : ℚ) (hq : 0 < q) :
        Tendsto (fun T => actualIntervalMean T (-(q:ℝ)) q) atTop (𝓝 (2 * sineGapMass q)) := by
      have hp : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
      have ht := (meanLaw_iff_signed (l := -(q:ℝ)) (r := (q:ℝ)) (by linarith)).mpr (h q hq)
      rw [mass_neg, sub_neg_eq_add, ← two_mul] at ht
      exact ht
    have hzero : Tendsto (fun T => actualIntervalMean T 0 0) atTop (𝓝 0) := by
      apply tendsto_order.2
      refine ⟨fun v hv => Eventually.of_forall fun T => hv.trans_le (SignedPairEndpoints.actual_nonneg T 0 0), ?_⟩
      intro v hv
      obtain ⟨q,hq,hqv⟩ := exists_rat_btwn (show (0:ℝ) < v/2 by linarith)
      have hmass := (sineGapMass_increment_bounds hq.le).2
      rw [mass_zero, sub_zero, sub_zero] at hmass
      have hb : 2 * sineGapMass (q:ℝ) < v := by linarith
      exact ((hs q (by exact_mod_cast hq)).eventually_lt_const hb).mono fun T hT =>
        (SignedPairEndpoints.actual_nested T (neg_nonpos.mpr hq.le) hq.le).trans_lt hT
    intro l r lr
    apply signed_all_of_rational_forward _ lr
    intro q hq
    have hp : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
    apply (meanLaw_iff_signed hp.le).mp
    rw [mass_zero, sub_zero]
    have ht := ((hs q hq).add hzero).div_const 2
    have hv : (2*sineGapMass (q:ℝ)+0)/2 = sineGapMass q := by ring
    rw [hv] at ht
    apply ht.congr'
    filter_upwards with T
    have he := mean_join (T := T) (l := -(q:ℝ)) (m := 0) (r := (q:ℝ))
      (neg_nonpos.mpr hp.le) hp.le
    have hr : actualIntervalMean T (-(q:ℝ)) 0 = actualIntervalMean T 0 q := by
      simpa only [neg_zero] using actualIntervalMean_reflect T 0 (q:ℝ)
    rw [hr] at he
    change (actualIntervalMean T (-(q:ℝ)) q + actualIntervalMean T 0 0) / 2 = _
    linarith only [he]

end RiemannResearch.Analysis.DyadicPrimeGapZeroMode
