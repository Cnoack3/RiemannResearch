import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicAnchoredPairTransfer
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.DyadicPrimeGapHorizontalLimit
import RiemannResearch.Analysis.PrimeOnlyPairMass
import RiemannResearch.Analysis.BandContourSplit
import RiemannResearch.Analysis.SampledHorizontalArgument
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict positive dyadic pair counts from the signed contour

Both occurrence labels belong to (T,2T] and the gap interval is (0,s].
The unfolding uses log(T)/(2π). We keep the inclusive endpoints of the
signed prime contour, the exact loss of width at 2T, and the normalized
pure-prime pair sum in the comparison with the sine two-point prediction.
The sampled horizontal argument still requires an arithmetic estimate.

Goldston, Lee, Schettler and Suriajaya, https://arxiv.org/abs/2503.15449,
motivate the strictly positive pair count. The normalization here uses the
number of occurrences in a dyadic block. -/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicAnchoredSinePairs
open ActualZeroOrdinate MontgomeryPositiveGap PrimeCountingWindow ActualZeroReciprocalConstant
open MontgomeryPrimeTrace

private theorem block_height {T : ℝ} {z : ℂ} (hz : z ∈ block T) :
    T < z.im ∧ z.im ≤ 2*T := by
  rcases Finset.mem_sdiff.mp hz with ⟨hu, hl⟩
  obtain ⟨h, hp, hb⟩ := mem_cutoff.mp hu
  exact ⟨lt_of_not_ge (fun he => hl (mem_cutoff.mpr ⟨h, hp, he⟩)), hb⟩

/-- The upper endpoint for a forward partner, including the dyadic boundary. -/
def partnerEndpoint (T s t : ℝ) : ℝ := min (2*T) (t + s / unfoldingScale T)

private theorem partner_sum {T s : ℝ} (hT : 1 < T) (hs : 0 ≤ s)
    {t : ℝ} (ht : T ≤ t) (ht' : t ≤ 2 * T) :
    (∑ y ∈ block T, (zeroMult y : ℝ) *
      (if 0 < unfoldingScale T * (y.im - t) ∧
        unfoldingScale T * (y.im - t) ≤ s then 1 else 0)) =
    (Ncount t (partnerEndpoint T s t) : ℝ) := by
  classical
  have hL := scale_pos hT
  have hz0 : 0 ≤ t := by linarith
  have hzb : t ≤ partnerEndpoint T s t :=
    le_min ht' (le_add_of_nonneg_right (div_nonneg hs hL.le))
  let test := fun y : ℂ => 0 < unfoldingScale T * (y.im-t) ∧
    unfoldingScale T * (y.im-t) ≤ s
  have htest (y : ℂ) : test y ↔ t < y.im ∧ y.im ≤ t + s / unfoldingScale T := by
    dsimp [test]
    rw [mul_pos_iff_of_pos_left hL, ← sub_pos (b := t) (a := y.im)]
    constructor
    · rintro ⟨hp,hu⟩
      have := (le_div_iff₀ hL).mpr (by simpa [mul_comm] using hu : (y.im-t)*unfoldingScale T ≤ s)
      exact ⟨hp,by linarith⟩
    · rintro ⟨hp,hu⟩
      have := (le_div_iff₀ hL).mp (show y.im-t ≤ s/unfoldingScale T by linarith)
      exact ⟨hp,by simpa [mul_comm] using this⟩
  have hset : (block T).filter test = cutoff (partnerEndpoint T s t) \ cutoff t := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hy,hf⟩
      obtain ⟨hh,hp,h2⟩ := mem_cutoff.mp (Finset.mem_sdiff.mp hy).1
      obtain ⟨hl,hu⟩ := (htest y).mp hf
      exact ⟨mem_cutoff.mpr ⟨hh,hp,le_min h2 hu⟩,fun hn => hl.not_ge (mem_cutoff.mp hn).2.2⟩
    · rintro ⟨hy,hn⟩
      obtain ⟨hh,hp,hu⟩ := mem_cutoff.mp hy
      have hl : t < y.im := lt_of_not_ge fun h => hn (mem_cutoff.mpr ⟨hh,hp,h⟩)
      exact ⟨Finset.mem_sdiff.mpr ⟨mem_cutoff.mpr ⟨hh,hp,hu.trans (min_le_left _ _)⟩,
        fun h => (ht.trans_lt hl).not_ge (mem_cutoff.mp h).2.2⟩,
        (htest y).mpr ⟨hl, hu.trans (min_le_right _ _)⟩⟩
  rw [← mass_sdiff hz0 hzb, ← hset, mass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  change (zeroMult y : ℝ) * (if test y then 1 else 0) = (if test y then (zeroMult y : ℝ) else 0)
  by_cases h : test y <;> simp [h]

/-- The strict dyadic pair count uses the inclusive contour at both heights.
Subtracting at the root removes every equal-ordinate partner. -/
theorem forwardMean_eq_clipped_contour {T s : ℝ} (hT : 1 < T) (hs : 0 ≤ s) :
    forwardMean T s =
      (∑ z ∈ block T, (zeroMult z : ℝ) *
        (primePrefix 1 (partnerEndpoint T s z.im) - primePrefix 1 z.im)) / mass (block T) := by
  classical
  simp only [forwardMean, anchoredTest, lt_self_iff_false, false_and, ite_false, mul_zero, sub_zero]
  congr 1
  unfold pairSum
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  have hz0 : 0 ≤ z.im := by linarith [(block_height hz).1]
  have hzb : z.im ≤ partnerEndpoint T s z.im := le_min (block_height hz).2
    (le_add_of_nonneg_right (div_nonneg hs (scale_pos hT).le))
  have hn := Ncount_add hz0 hzb
  rw [primePrefix_eq_count zero_lt_one cutoff_one_empty,
    primePrefix_eq_count zero_lt_one cutoff_one_empty, hn, Nat.cast_add, add_sub_cancel_left]
  rw [partner_sum hT hs (block_height hz).1.le (block_height hz).2]

/-- Signed zero-mode contour after subtracting the local counting slope. -/
def centeredPrefix (T t : ℝ) : ℝ := primePrefix 1 t - unfoldingScale T * t

/-- Mean centered contour increment at the actual occurrence anchors. -/
def centeredForwardIncrement (T s : ℝ) : ℝ :=
  (∑ z ∈ block T, (zeroMult z : ℝ) *
    (centeredPrefix T (partnerEndpoint T s z.im) - centeredPrefix T z.im)) / mass (block T)

/-- Mean unfolded length clipped off by the dyadic upper boundary. -/
def clippedWidthLoss (T s : ℝ) : ℝ :=
  (∑ z ∈ block T, (zeroMult z : ℝ) *
    (s - unfoldingScale T * (partnerEndpoint T s z.im - z.im))) / mass (block T)

theorem forwardMean_centered_identity {T s : ℝ} (hT : 1 < T) (hs : 0 ≤ s)
    (hm : 0 < mass (block T)) :
    forwardMean T s = s + centeredForwardIncrement T s - clippedWidthLoss T s := by
  rw [forwardMean_eq_clipped_contour hT hs]
  unfold centeredForwardIncrement clippedWidthLoss
  field_simp [hm.ne']
  rw [show mass (block T) * s = ∑ z ∈ block T, (zeroMult z:ℝ)*s by
    simp only [mass, Finset.sum_mul]]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  unfold centeredPrefix
  ring

/-- Only roots in the final physical unit can lose width when the search radius
is at most one. Every lost length is bounded by the unfolded width. -/
theorem clippedWidthLoss_bounds {T s : ℝ} (hT : 1 < T) (hs : 0 ≤ s)
    (hw : s ≤ unfoldingScale T) :
    0 ≤ clippedWidthLoss T s ∧
      clippedWidthLoss T s ≤ s * (Ncount (2*T-1) (2*T) : ℝ) / mass (block T) := by
  classical
  let L := unfoldingScale T
  have hL : 0 < L := scale_pos hT
  have hwindow : s/L ≤ 1 := (div_le_one hL).mpr hw
  let tail := fun z : ℂ => 0 < L*(z.im-(2*T-1)) ∧ L*(z.im-(2*T-1)) ≤ L
  have countTail :
      (∑ z ∈ block T, (zeroMult z : ℝ) * (if tail z then 1 else 0)) =
      (Ncount (2*T-1) (2*T) : ℝ) := by
    have hend : partnerEndpoint T L (2*T-1) = 2*T := by
      simp [partnerEndpoint,L,div_self hL.ne',sub_add_cancel]
    simpa only [hend] using
      (partner_sum (s := L) (t := 2*T-1) hT hL.le (by linarith) (by linarith))
  have lossBound (z : ℂ) (hz : z ∈ block T) :
      0 ≤ s-L*(partnerEndpoint T s z.im-z.im) ∧
      s-L*(partnerEndpoint T s z.im-z.im) ≤ (if tail z then 1 else 0)*s := by
    have hz2 := (block_height hz).2
    by_cases hb : z.im+s/L ≤ 2*T
    · have hd : partnerEndpoint T s z.im = z.im+s/L := min_eq_right hb
      rw [hd]
      have he : s-L*(z.im+s/L-z.im) = 0 := by field_simp; ring
      rw [he]
      by_cases ht : tail z <;> simp [ht,hs]
    · have hu : 2*T-z.im < s/L := by linarith [lt_of_not_ge hb]
      have hu' := (lt_div_iff₀ hL).mp hu
      have htail : tail z := by
        refine ⟨mul_pos hL (by linarith), ?_⟩
        calc
          L*(z.im-(2*T-1)) ≤ L*1 := mul_le_mul_of_nonneg_left (by linarith) hL.le
          _ = L := mul_one L
      rw [if_pos htail,one_mul]
      have hd : partnerEndpoint T s z.im = 2*T := min_eq_left (lt_of_not_ge hb).le
      rw [hd]
      constructor
      · linarith [show (2*T-z.im)*L = L*(2*T-z.im) by ring]
      · linarith [mul_nonneg hL.le (sub_nonneg.mpr hz2)]
  unfold clippedWidthLoss
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun z hz =>
      mul_nonneg (by positivity) (lossBound z hz).1) (mass_nonneg _)
  · apply div_le_div_of_nonneg_right _ (mass_nonneg _)
    rw [← countTail, mul_comm s, Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (lossBound z hz).2 (Nat.cast_nonneg (zeroMult z))

/-- The clipped width has order at most s/T uniformly up to physical radius one. -/
theorem clippedWidthLoss_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ unfoldingScale T →
      0 ≤ clippedWidthLoss T s ∧ clippedWidthLoss T s ≤ C*s/T := by
  obtain ⟨A,hA,hcount⟩ := local_zero_count
  have hA0 : 0 < A := by linarith
  refine ⟨8*Real.pi*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ), block_mass_pos,
    anchor_intensity_one.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num)] with T hT hm hmass
  have ht : 1 < T := by linarith
  have ht0 : 0 < T := by linarith
  have hl := scale_pos ht
  have hlower := (le_div_iff₀ (mul_pos ht0 hl)).mp hmass.le
  have hlocal := hcount (2*T-1)
  rw [sub_add_cancel,abs_of_nonneg (by linarith : 0 ≤ 2*T-1)] at hlocal
  have hlog : Real.log (2*T-1+3) ≤ 2*Real.log T := by
    calc
      _ ≤ Real.log (T^2) := Real.log_le_log (by linarith) (by nlinarith [sq_nonneg (T-3)])
      _ = _ := by rw [Real.log_pow]; norm_num
  intro s hs hw
  have hab := clippedWidthLoss_bounds ht hs hw
  refine ⟨hab.1,hab.2.trans ((div_le_iff₀ hm).mpr ?_)⟩
  calc
    _ ≤ s * (A * (2*Real.log T)) :=
      mul_le_mul_of_nonneg_left (hlocal.trans (mul_le_mul_of_nonneg_left hlog hA0.le)) hs
    _ = (8*Real.pi*A*s/T) * ((1/2)*(T*unfoldingScale T)) := by
      unfold unfoldingScale
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)

theorem clippedWidthLoss_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => clippedWidthLoss T s) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := clippedWidthLoss_rate
  have hb := h.and (scale_grow.eventually_ge_atTop s)
  exact squeeze_zero' (hb.mono fun _ ht => (ht.1 s hs ht.2).1)
    (hb.mono fun _ ht => (ht.1 s hs ht.2).2)
    ((tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop).const_div_atTop (C*s))

/-- The signed horizontal argument is evaluated inclusively at each anchor and
at its clipped upper endpoint. -/
def horizontalForwardIncrement (T s : ℝ) : ℝ :=
  (∑ z ∈ block T, (zeroMult z : ℝ) *
    (inclusiveHorizontalArgument (partnerEndpoint T s z.im) -
      inclusiveHorizontalArgument z.im)) / mass (block T)

theorem centered_sub_horizontal_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T s : ℝ}, 1 < T → 0 ≤ s → 0 < mass (block T) →
      |centeredForwardIncrement T s - horizontalForwardIncrement T s| ≤ K*(s/unfoldingScale T) := by
  obtain ⟨K,hK,hbound⟩ := DyadicPrimeGapZeroMode.bulkPrimitive_dyadic_increment
  refine ⟨K,hK,?_⟩
  intro T s hT hs hm
  have hL := scale_pos hT
  have hpoint (z : ℂ) (hz : z ∈ block T) :
      |(centeredPrefix T (partnerEndpoint T s z.im) - centeredPrefix T z.im) -
        (inclusiveHorizontalArgument (partnerEndpoint T s z.im) -
          inclusiveHorizontalArgument z.im)| ≤
          K*(s/unfoldingScale T) := by
    let b := partnerEndpoint T s z.im
    obtain ⟨ht,h2⟩ := block_height hz
    have hzb : z.im ≤ b := le_min h2 (le_add_of_nonneg_right (div_nonneg hs hL.le))
    have hz1 : 1 ≤ z.im := (hT.trans ht).le
    have hb2 : b ≤ 2*T := min_le_left _ _
    have hbz : b-z.im ≤ s/unfoldingScale T := by
      have : b ≤ z.im+s/unfoldingScale T := min_le_right _ _
      linarith
    have hx := primePrefix_sub_bulk hz1
    have hy := primePrefix_sub_bulk (hz1.trans hzb)
    change |(centeredPrefix T b-centeredPrefix T z.im) -
      (inclusiveHorizontalArgument b-inclusiveHorizontalArgument z.im)| ≤ _
    rw [show (centeredPrefix T b-centeredPrefix T z.im) -
          (inclusiveHorizontalArgument b-inclusiveHorizontalArgument z.im) =
        bandBulkPrimitive b-bandBulkPrimitive z.im-unfoldingScale T*(b-z.im) by
      dsimp only [centeredPrefix]
      linarith only [hx,hy, mul_sub (unfoldingScale T) b z.im]]
    exact (hbound hT.le ht.le hzb hb2).trans (mul_le_mul_of_nonneg_left hbz hK)
  unfold centeredForwardIncrement horizontalForwardIncrement
  rw [← sub_div, abs_div, abs_of_pos hm, ← Finset.sum_sub_distrib]
  apply (div_le_iff₀ hm).mpr
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ block T, (zeroMult z : ℝ)*(K*(s/unfoldingScale T)) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← mul_sub, abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hpoint z hz) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,mul_comm]; rfl

/-- Uniform error for the actual strict count after removing the signed horizontal
increment. The two terms come from the smooth density and the clipped upper edge. -/
theorem forwardMean_sub_horizontal_error :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ unfoldingScale T →
      |forwardMean T s - (s + horizontalForwardIncrement T s)| ≤
        K*(s/unfoldingScale T) + C*s/T := by
  obtain ⟨K,hK,hbulk⟩ := centered_sub_horizontal_bound
  obtain ⟨C,hC,hclip⟩ := clippedWidthLoss_rate
  refine ⟨K,C,hK,hC,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos,hclip] with T hT hm he
  intro s hs hw
  have hb := he s hs hw
  rw [forwardMean_centered_identity hT hs hm,
    show s + centeredForwardIncrement T s - clippedWidthLoss T s -
          (s + horizontalForwardIncrement T s) =
        (centeredForwardIncrement T s-horizontalForwardIncrement T s)-clippedWidthLoss T s by ring]
  refine (abs_sub _ _).trans (add_le_add (hbulk hT hs hm) ?_)
  simpa only [abs_of_nonneg hb.1] using hb.2

theorem centered_sub_horizontal_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => centeredForwardIncrement T s - horizontalForwardIncrement T s)
      atTop (𝓝 0) := by
  obtain ⟨K,_,hb⟩ := centered_sub_horizontal_bound
  apply squeeze_zero_norm' _ (by simpa using (scale_grow.const_div_atTop s).const_mul K)
  filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos] with T ht hm
  exact hb ht hs hm

/-- Exact difference between the strict dyadic count and the mass of the
diagonal-normalized prime-pair determinant. -/
theorem forwardMean_sub_primePairMass {T s : ℝ} (hT : 1 < T) (hs : 0 ≤ s)
    (hm : 0 < mass (block T)) :
    forwardMean T s - (s - primeOnlyHole T s) =
      centeredForwardIncrement T s + primeOnlyHole T s - clippedWidthLoss T s := by
  rw [forwardMean_centered_identity hT hs hm]
  ring

/-- At fixed width only the mean signed contour increment together with the
explicit pure-prime sinc sum remains. Its vanishing is the arithmetic input. -/
theorem forwardMean_tendsto_iff_signed_prime_pairs {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => forwardMean T s) atTop (𝓝 (sineGapMass s)) ↔
    Tendsto (fun T => centeredForwardIncrement T s + primeOnlyHole T s) atTop (𝓝 0) := by
  have hmodel : Tendsto (fun T => s - primeOnlyHole T s) atTop (𝓝 (sineGapMass s)) := by
    simpa only [sub_sub_cancel] using
      (tendsto_const_nhds (x := s)).sub (primeOnlyHole_tendsto hs)
  have hedge := clippedWidthLoss_tendsto hs
  constructor
  · intro h
    have hd := (h.sub hmodel).add hedge
    simp only [sub_self,zero_add] at hd
    apply hd.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos] with T ht hm
    rw [forwardMean_sub_primePairMass ht hs hm]
    ring
  · intro h
    have hd := (h.sub hedge).add hmodel
    simp only [sub_zero,zero_add] at hd
    apply hd.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos] with T ht hm
    rw [← forwardMean_sub_primePairMass ht hs hm]
    ring

/-- At a positive width the only unchecked term is the sampled horizontal
argument increment plus the normalized finite prime-pair sum. -/
theorem forwardMean_tendsto_iff_horizontal_prime_pairs {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => forwardMean T s) atTop (𝓝 (sineGapMass s)) ↔
    Tendsto (fun T => horizontalForwardIncrement T s + primeOnlyHole T s) atTop (𝓝 0) := by
  rw [forwardMean_tendsto_iff_signed_prime_pairs hs]
  have hdiff := centered_sub_horizontal_tendsto hs
  constructor
  · intro h
    have hh := h.sub hdiff
    rw [sub_zero] at hh
    apply hh.congr' (Eventually.of_forall fun T => ?_)
    ring
  · intro h
    have hh := h.add hdiff
    rw [add_zero] at hh
    apply hh.congr' (Eventually.of_forall fun T => ?_)
    ring

/-- Replacing the sampled horizontal increment by zero is inconsistent
with the sine two-point limit at every positive width. -/
theorem zero_horizontal_increment_excludes_sine {s : ℝ} (hs : 0 < s)
    (hzero : Tendsto (fun T => horizontalForwardIncrement T s) atTop (𝓝 0)) :
    ¬ Tendsto (fun T => forwardMean T s) atTop (𝓝 (sineGapMass s)) := by
  intro h
  have hc := (forwardMean_tendsto_iff_horizontal_prime_pairs hs.le).mp h
  have hh := hzero.add (primeOnlyHole_tendsto hs.le)
  have he := tendsto_nhds_unique hh hc
  linarith [sineGapMass_lt_width hs]

/-- The countable dyadic signed contour limits are equivalent to Montgomery's
strictly positive pair correlation for the cumulative zero list. -/
theorem positiveGapPCC_iff_rational_horizontal_prime_pairs :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q → Tendsto
      (fun T : ℝ => horizontalForwardIncrement T q + primeOnlyHole T q) atTop (𝓝 0) := by
  constructor
  · intro h q hq
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    exact (forwardMean_tendsto_iff_horizontal_prime_pairs hq'.le).mp
      (dyadic_forward_limit_of_positiveGapPCC h hq')
  · intro h
    apply positiveGapPCC_of_dyadic_rational_forward_limits
    intro q hq
    have hq' : 0 ≤ (q:ℝ) := by exact_mod_cast hq.le
    exact (forwardMean_tendsto_iff_horizontal_prime_pairs hq').mpr (h q hq)

#print axioms forwardMean_tendsto_iff_horizontal_prime_pairs
#print axioms positiveGapPCC_iff_rational_horizontal_prime_pairs
#print axioms clippedWidthLoss_rate

end RiemannResearch.Analysis.DyadicAnchoredSinePairs
