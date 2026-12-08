import RiemannResearch.Analysis.DyadicAnchoredPairTransfer
import RiemannResearch.Analysis.DyadicHMHContour
import RiemannResearch.Analysis.DyadicPrimeGapEdgeDecomposition
import RiemannResearch.Analysis.ProjectedOrdinateMultiplicity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height averages of the signed horizontal jump

The frequency and gap width are zero. The two moving blocks (u/2,u] and
(u,2u] cover (T,2T] for every T ≤ u ≤ 2T. Counting distinct-label ties
gives a height-average test with an exact nonnegative endpoint remainder.
The open input is an upper estimate on one macroscopic mean of the signed
contour. Goldston, Lee, Schettler and Suriajaya, §7,
<https://arxiv.org/abs/2503.15449>, use the horizontal multiplicity convention.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology Interval
namespace RiemannResearch.Analysis.DyadicHMHContour
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open DyadicAnchoredSinePairs DyadicPrimeGapZeroMode

/-- Total ordered distinct-label ties up to the cutoff, in real counting units. -/
abbrev prefixTies (T : ℝ) : ℝ := (occurrenceExcess (copyOrdinate T) : ℝ)
private abbrev blockCount (T : ℝ) : ℝ := mass (block T)

private def fibreWeight (U t : ℝ) : ℝ :=
  (actualOrdinateMultiplicity U t * (actualOrdinateMultiplicity U t - 1) : ℕ)

private theorem prefix_eq_sum (v : ℝ) :
    prefixTies v = ∑ t ∈ actualOrdinateSupport v, fibreWeight v t := by
  rw [prefixTies, occurrenceExcess_eq_multiplicityExcess, multiplicityExcess, Nat.cast_sum]
  rfl

private theorem prefix_eq_cut {v U : ℝ} (hv : v ≤ U) :
    prefixTies v = ∑ t ∈ actualOrdinateSupport U, if t ≤ v then fibreWeight U t else 0 := by
  classical
  have hs : (actualOrdinateSupport U).filter (fun t => t ≤ v) = actualOrdinateSupport v := by
    ext t
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hm, ht⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have him : i.1.1.im = t := hi
      obtain ⟨hz, hp, _⟩ := mem_cutoff.mp i.1.2
      have hroot := mem_cutoff.mpr ⟨hz, hp, him.trans_le ht⟩
      exact Finset.mem_image.mpr ⟨⟨⟨i.1.1, hroot⟩, i.2⟩, Finset.mem_univ _, hi⟩
    · intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have him : i.1.1.im = t := hi
      exact ⟨Finset.mem_image.mpr ⟨⟨⟨i.1.1, subcut hv i.1.2⟩, i.2⟩, Finset.mem_univ _, hi⟩,
        him ▸ (mem_cutoff.mp i.1.2).2.2⟩
  rw [← Finset.sum_filter, hs, prefix_eq_sum]
  apply Finset.sum_congr rfl
  intro t hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  have ht : t ≤ v := (show i.1.1.im = t from hi) ▸ (mem_cutoff.mp i.1.2).2.2
  have hm' : actualOrdinateMultiplicity v t = actualOrdinateMultiplicity U t := by
    rw [actualOrdinateMultiplicity_eq_height_sum, actualOrdinateMultiplicity_eq_height_sum]
    apply Finset.sum_subset (subcut hv)
    intro ρ hz hnot
    split_ifs with he
    · exact False.elim (hnot (mem_cutoff.mpr
        ⟨(mem_cutoff.mp hz).1, (mem_cutoff.mp hz).2.1, he.trans_le ht⟩))
    · rfl
  simp only [fibreWeight, hm']

/-- The prefix difference is the complete ordered excess on (l,r], with
multiplicities read at any common upper cutoff. -/
theorem prefixTies_sub_eq_sum {l r U : ℝ} (hl : l ≤ r) (hr : r ≤ U) :
    prefixTies r - prefixTies l =
      ∑ t ∈ actualOrdinateSupport U, if l < t ∧ t ≤ r then
        ((actualOrdinateMultiplicity U t * (actualOrdinateMultiplicity U t - 1) : ℕ) : ℝ) else 0 := by
  rw [prefix_eq_cut hr, prefix_eq_cut (hl.trans hr), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t ≤ l
  · simp [h, h.trans hl, not_lt.mpr h]
  · simp [h, lt_of_not_ge h, fibreWeight]

/-- Increasing the height cutoff keeps every existing distinct-label tie. -/
theorem monotone_prefix_ties : Monotone (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ)) := by
  intro a b hab
  change prefixTies a ≤ prefixTies b
  rw [prefix_eq_cut hab, prefix_eq_sum b]
  apply Finset.sum_le_sum
  intro t _
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

/-- Unnormalized height average of the signed jump after deleting the self-label. -/
def averagedJumpCount (T : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..2, (horizontalMean (s*T) 0 0 - 1) * mass (block (s*T))

private theorem prefix_integrable {T : ℝ} (ht : 0 ≤ T) :
    IntervalIntegrable (fun s : ℝ => prefixTies (s*T)) volume 1 2 :=
  (show Monotone (fun s : ℝ => prefixTies (s*T)) from
    fun _ _ h => monotone_prefix_ties (mul_le_mul_of_nonneg_right h ht)).intervalIntegrable

/-- The averaged contour counts a difference of two cumulative tie counts,
with the same smoothing variable at both cutoffs. -/
theorem eventually_averagedJumpCount_eq :
    ∀ᶠ T : ℝ in atTop, averagedJumpCount T =
      ∫ s in (1 : ℝ)..2, (prefixTies (s*(2*T)) - prefixTies (s*T)) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 eventually_jump_difference
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0 : ℝ)] with T hT hpos
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (1 : ℝ) 2 := by simpa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs
  have h := hb (s*T) (hT.trans (le_mul_of_one_le_left hpos hs'.1))
  change _ = prefixTies (s*(2*T)) - prefixTies (s*T)
  rw [show s*(2*T) = 2*(s*T) by ring]
  exact h

/-- Fraction of start heights s ∈ [1,2] for which s < x ≤ 2s. -/
def jumpWeight (x : ℝ) : ℝ := max 0 (min 2 x - max 1 (x/2))

private theorem interval_weight (x c : ℝ) :
    (∫ s in (1 : ℝ)..2, (Ico (x/2) x).indicator (fun _ => c) s) = jumpWeight x * c := by
  have he : (Ioc (1 : ℝ) 2 ∩ Ico (x/2) x : Set ℝ) =ᵐ[volume]
      (Ioc 1 2 ∩ Ioc (x/2) x : Set ℝ) :=
    (Filter.EventuallyEq.rfl : (Ioc (1 : ℝ) 2) =ᵐ[volume] Ioc 1 2).inter Ico_ae_eq_Ioc
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ico,
    setIntegral_const, measureReal_def, measure_congr he, Ioc_inter_Ioc, Real.volume_Ioc,
    ENNReal.toReal_ofReal', smul_eq_mul]
  simp [jumpWeight, max_comm]

/-- Every actual ordinate contributes its full ordered excess with an
explicit triangular height weight. The peak is at height 2T. -/
theorem eventually_averagedJumpCount_eq_weighted_ties :
    ∀ᶠ T : ℝ in atTop, averagedJumpCount T =
      ∑ t ∈ actualOrdinateSupport (4*T), jumpWeight (t/T) *
        (actualOrdinateMultiplicity (4*T) t * (actualOrdinateMultiplicity (4*T) t - 1) : ℕ) := by
  classical
  filter_upwards [eventually_averagedJumpCount_eq, eventually_gt_atTop (0 : ℝ)] with T he ht
  let w := fibreWeight (4*T)
  let f := fun t : ℝ => (Ico ((t/T)/2) (t/T)).indicator (fun _ : ℝ => w t)
  have hi (t : ℝ) : IntervalIntegrable (f t) volume 1 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact (intervalIntegrable_const (c := w t) (μ := volume) (a := (1:ℝ)) (b := 2)).1.indicator
      measurableSet_Ico
  rw [he]
  calc
    _ = ∫ s in (1 : ℝ)..2, ∑ t ∈ actualOrdinateSupport (4*T), f t s := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hwin : s ∈ Icc (1:ℝ) 2 := by
        simpa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs
      have hlo : s*T ≤ s*(2*T) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [hwin.1])
      have hhi : s*(2*T) ≤ 4*T := by
        nlinarith only [mul_le_mul_of_nonneg_right hwin.2 (show 0 ≤ 2*T by linarith)]
      change prefixTies (s*(2*T)) - prefixTies (s*T) = _
      rw [prefix_eq_cut hhi, prefix_eq_cut (hlo.trans hhi), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      have hupper : (t/T)/2 ≤ s ↔ t ≤ s*(2*T) := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ ht]
        ring_nf
      have hlower : s < t/T ↔ s*T < t := lt_div_iff₀ ht
      simp only [f, Set.indicator_apply, mem_Ico, hupper, hlower, w]
      by_cases h0 : t ≤ s*T
      · simp [h0, h0.trans hlo, not_lt.mpr h0]
      · simp [h0, lt_of_not_ge h0]
    _ = ∑ t ∈ actualOrdinateSupport (4*T), ∫ s in (1 : ℝ)..2, f t s :=
      intervalIntegral.integral_finsetSum (fun t _ => hi t)
    _ = _ := Finset.sum_congr rfl fun t _ => interval_weight (t/T) (w t)

private theorem half_tends : Tendsto (fun T : ℝ => T/2) atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (2*b)).mono fun T h => by linarith

private theorem double_tends : Tendsto (fun T : ℝ => 2*T) atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (b/2)).mono fun T h => by linarith

private theorem excess_on_block :
    ∀ᶠ T : ℝ in atTop, tieMean T * blockCount T = prefixTies (2*T) - prefixTies T := by
  filter_upwards [eventually_ties_eq_horizontal, eventually_jump_difference] with T ht hj
  simpa only [ht] using hj

/-- A single average at T assigns weight at least one half to every tie
in the full dyadic block (3T/2,3T]. -/
theorem eventually_blockTies_le_twice_averagedJumpCount :
    ∀ᶠ T : ℝ in atTop, tieMean (3*T/2) * mass (block (3*T/2)) ≤ 2 * averagedJumpCount T := by
  have hg : Tendsto (fun T : ℝ => 3*T/2) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop (2*b/3)).mono fun T h => by linarith
  filter_upwards [hg.eventually excess_on_block, eventually_averagedJumpCount_eq_weighted_ties,
    eventually_gt_atTop (0 : ℝ)] with T he ha ht
  rw [he, ha, show 2*(3*T/2) = 3*T by ring]
  rw [prefix_eq_cut (show 3*T ≤ 4*T by linarith),
    prefix_eq_cut (show 3*T/2 ≤ 4*T by linarith), ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hm : 0 ≤ fibreWeight (4*T) t := Nat.cast_nonneg _
  have hn : 0 ≤ 2 * (jumpWeight (t/T) * fibreWeight (4*T) t) :=
    mul_nonneg (by norm_num) (mul_nonneg (le_max_left _ _) hm)
  change (if t ≤ 3*T then fibreWeight (4*T) t else 0) -
      (if t ≤ 3*T/2 then fibreWeight (4*T) t else 0) ≤
        2 * (jumpWeight (t/T) * fibreWeight (4*T) t)
  by_cases htop : t ≤ 3*T
  · by_cases hbase : t ≤ 3*T/2
    · simpa only [if_pos htop, if_pos hbase, sub_self] using hn
    · have hlo : 3/2 ≤ t/T := (le_div_iff₀ ht).mpr (by linarith)
      have hhi : t/T ≤ 3 := (div_le_iff₀ ht).mpr htop
      have hw : 1/2 ≤ jumpWeight (t/T) := by
        apply le_trans _ (le_max_right _ _)
        by_cases h : t/T ≤ 2
        · rw [min_eq_right h, max_eq_left (by linarith : t/T/2 ≤ 1)]
          linarith
        · rw [min_eq_left (by linarith : 2 ≤ t/T), max_eq_right (by linarith : 1 ≤ t/T/2)]
          linarith
      simp only [if_pos htop, if_neg hbase, sub_zero]
      change fibreWeight (4*T) t ≤ 2 * (jumpWeight (t/T) * fibreWeight (4*T) t)
      nlinarith only [mul_le_mul_of_nonneg_right hw hm]
  · have hbase : ¬ t ≤ 3*T/2 := by linarith
    simpa only [if_neg htop, if_neg hbase, sub_self] using hn

private theorem remainder_nonneg {T s : ℝ} (ht : 0 ≤ T) (hs : s ∈ Icc (1 : ℝ) 2) :
    0 ≤ (prefixTies (s*(2*T)) - prefixTies (2*T)) +
      (prefixTies T - prefixTies (s*(T/2))) := by
  have ha : 2*T ≤ s*(2*T) := le_mul_of_one_le_left (by linarith) hs.1
  have hb : s*(T/2) ≤ T := by
    nlinarith only [mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ T/2 by linarith)]
  exact add_nonneg (sub_nonneg.mpr (monotone_prefix_ties ha))
    (sub_nonneg.mpr (monotone_prefix_ties hb))

/-- Two adjacent height averages contain the entire block. The two terms in
the remainder count the exterior ties above and below it. -/
theorem eventually_averagedJumpCount_overlap :
    ∀ᶠ T : ℝ in atTop,
      averagedJumpCount (T/2) + averagedJumpCount T =
        tieMean T * mass (block T) +
          ∫ s in (1 : ℝ)..2, ((prefixTies (s*(2*T)) - prefixTies (2*T)) +
            (prefixTies T - prefixTies (s*(T/2)))) := by
  filter_upwards [eventually_averagedJumpCount_eq,
    half_tends.eventually eventually_averagedJumpCount_eq, excess_on_block,
    eventually_ge_atTop (0 : ℝ)] with T ha hb he ht
  rw [ha, hb, he, show 2*(T/2) = T by ring]
  have hsmall := prefix_integrable (show 0 ≤ T/2 by linarith)
  have hmid := prefix_integrable ht
  have hbig := prefix_integrable (show 0 ≤ 2*T by linarith)
  have hR : IntervalIntegrable (fun s : ℝ => (prefixTies (s*(2*T)) - prefixTies (2*T)) +
      (prefixTies T - prefixTies (s*(T/2)))) volume 1 2 :=
    (hbig.sub intervalIntegrable_const).add (intervalIntegrable_const.sub hsmall)
  rw [← intervalIntegral.integral_add (hmid.sub hsmall) (hbig.sub hmid)]
  calc
    _ = ∫ s in (1 : ℝ)..2, ((prefixTies (2*T) - prefixTies T) +
          ((prefixTies (s*(2*T)) - prefixTies (2*T)) +
            (prefixTies T - prefixTies (s*(T/2))))) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hR,
        intervalIntegral.integral_const]
      norm_num

private theorem count_bounds :
    ∀ᶠ T : ℝ in atTop, 0 ≤ averagedJumpCount T ∧
      averagedJumpCount T ≤ prefixTies (4*T) - prefixTies T := by
  filter_upwards [eventually_averagedJumpCount_eq, eventually_ge_atTop (0 : ℝ)] with T he ht
  rw [he]
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) ?_, ?_⟩
  · intro s hs
    exact sub_nonneg.mpr (monotone_prefix_ties
      (mul_le_mul_of_nonneg_left (show T ≤ 2*T by linarith) (by linarith [hs.1])))
  · have hu := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
        ((prefix_integrable (show 0 ≤ 2*T by linarith)).sub (prefix_integrable ht))
        (g := fun _ : ℝ => prefixTies (4*T) - prefixTies T) intervalIntegrable_const
        (fun s hs => sub_le_sub
          (monotone_prefix_ties (show s*(2*T) ≤ 4*T by
            nlinarith only [mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ 2*T by linarith)]))
          (monotone_prefix_ties (le_mul_of_one_le_left ht hs.1)))
    norm_num [intervalIntegral.integral_const] at hu
    exact hu

private theorem block_double_ratio :
    Tendsto (fun T : ℝ => blockCount (2*T) / blockCount T) atTop (𝓝 2) := by
  have h2 : Tendsto (fun T : ℝ => (Ncount 0 (2*T) : ℝ) / blockCount T) atTop (𝓝 2) := by
    apply total_count_div_dyadic_count.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T ht
    rw [blockCount, block_mass ht]
  have h1 : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / blockCount T) atTop (𝓝 1) := by
    have h := h2.sub_const 1
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ), block_mass_pos] with T ht hm
    rw [Ncount_add (a := 0) (b := T) ht (by linarith : T ≤ 2*T), Nat.cast_add,
      ← block_mass ht, add_div, div_self hm.ne']
    ring
  have h := h2.div (h1.comp double_tends) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [block_mass_pos, double_tends.eventually block_mass_pos,
    double_tends.eventually eventually_count_pos] with T hm hm' hn
  have hn' : (Ncount 0 (2*T) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (Ncount 0 (2*T) : ℝ) / blockCount T / ((Ncount 0 (2*T) : ℝ) / blockCount (2*T)) = _
  field_simp [hn', hm.ne', hm'.ne']

/-- The checked Ingham estimate bounds the contribution allowed by the two
outer contour errors. Both central counts keep their own prefix strip. -/
theorem averagedJumpCount_central_upper :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      averagedJumpCount T / mass (block T) ≤
        (centralExcess (4*T) - centralExcess T) / mass (block T) + K / Real.log T := by
  obtain ⟨C, hC, hstrip⟩ := signed_jump_central_error
  refine ⟨4*C, by positivity, ?_⟩
  have point : ∀ᶠ t : ℝ in atTop, prefixTies (2*t) - prefixTies t ≤
      (centralExcess (2*t) - centralExcess t) + (C / Real.log t) * blockCount t := by
    filter_upwards [hstrip, eventually_jump_difference, block_mass_pos] with t hs hj hm
    have hu := (le_abs_self _).trans hs
    have hmul := mul_le_mul_of_nonneg_right hu hm.le
    rw [sub_mul, hj, div_mul_cancel₀ _ hm.ne'] at hmul
    linarith only [hmul]
  filter_upwards [count_bounds, point, double_tends.eventually point, block_mass_pos,
    block_double_ratio.eventually_lt_const (show (2 : ℝ) < 3 by norm_num),
    eventually_gt_atTop (1 : ℝ)] with T hb h1 h2 hd hratio hT
  rw [show 2*(2*T) = 4*T by ring] at h2
  have hlog := Real.log_pos hT
  have hlog₂ : Real.log T ≤ Real.log (2*T) :=
    Real.log_le_log (by linarith) (by linarith)
  have hrate := div_le_div_of_nonneg_left hC hlog hlog₂
  have hmass := (div_lt_iff₀ hd).mp hratio
  have hscale : (C / Real.log (2*T)) * blockCount (2*T) ≤
      (C / Real.log T) * (3 * blockCount T) :=
    mul_le_mul hrate hmass.le (mass_nonneg _) (div_nonneg hC hlog.le)
  have hu : averagedJumpCount T ≤ centralExcess (4*T) - centralExcess T +
      (4*C / Real.log T) * blockCount T := by
    have heq : (4*C / Real.log T) * blockCount T =
        (C / Real.log T) * blockCount T + (C / Real.log T) * (3 * blockCount T) := by ring
    rw [heq]
    linarith only [hb.2, h1, h2, hscale]
  apply (div_le_iff₀ hd).mpr
  rwa [add_mul, div_mul_cancel₀ _ hd.ne']

private theorem block_half_ratio :
    Tendsto (fun T : ℝ => blockCount (T/2) / blockCount T) atTop (𝓝 (2:ℝ)⁻¹) := by
  have h := (block_double_ratio.comp half_tends).inv₀ (by norm_num)
  apply h.congr
  intro T
  change (blockCount (2*(T/2)) / blockCount (T/2))⁻¹ = _
  rw [inv_div, show 2*(T/2) = T by ring]

/-- The signed contour averaged over height has vanishing normalized excess
exactly when the original, unaveraged dyadic tie mass tends to zero. -/
theorem ties_vanish_iff_averagedJump :
    Tendsto tieMean atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => averagedJumpCount T / mass (block T)) atTop (𝓝 0) := by
  constructor
  · intro hz
    have hu := hz.add ((hz.comp double_tends).mul block_double_ratio)
    simp only [zero_mul, add_zero] at hu
    apply squeeze_zero' _ _ hu
    · filter_upwards [count_bounds, block_mass_pos] with T hb hd
      exact div_nonneg hb.1 hd.le
    · filter_upwards [count_bounds, excess_on_block, double_tends.eventually excess_on_block,
        block_mass_pos] with T hb h1 h2 hd
      have he : prefixTies (4*T) - prefixTies T =
          tieMean T * blockCount T + tieMean (2*T) * blockCount (2*T) := by
        rw [h1, h2, show 2*(2*T) = 4*T by ring]
        ring
      calc
        _ ≤ (prefixTies (4*T) - prefixTies T) / blockCount T :=
          div_le_div_of_nonneg_right hb.2 hd.le
        _ = _ := by
          rw [he]
          dsimp only [Function.comp_apply]
          field_simp [hd.ne']
  · intro ha
    have hu := ((ha.comp half_tends).mul block_half_ratio).add ha
    simp only [zero_mul, add_zero] at hu
    apply squeeze_zero' (Eventually.of_forall tieMean_nonneg) _ hu
    filter_upwards [eventually_averagedJumpCount_overlap, eventually_ge_atTop (0 : ℝ),
      block_mass_pos, half_tends.eventually block_mass_pos] with T he ht hd hh
    have hR := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
      (fun s hs => remainder_nonneg ht hs)
    have hlo : tieMean T * blockCount T ≤ averagedJumpCount (T/2) + averagedJumpCount T :=
      by rw [he]; exact le_add_of_nonneg_right hR
    calc
      _ ≤ (averagedJumpCount (T/2) + averagedJumpCount T) / blockCount T :=
        (le_div_iff₀ hd).mpr hlo
      _ = _ := by
        dsimp only [Function.comp_apply]
        field_simp [hd.ne', hh.ne']

/-- It suffices to upper-bound the mean signed jump excess, with arbitrarily
small slack relative to the number of dyadic occurrences. -/
theorem simpleCritical_density_of_averagedJump_upper
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      averagedJumpCount T ≤ ε * mass (block T)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2*T) : ℝ)) atTop (𝓝 1) := by
  apply simpleCritical_of_dyadic_ties
  apply ties_vanish_iff_averagedJump.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε), count_bounds, block_mass_pos] with T hu hb hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hb.1 hm.le)]
  exact ((div_le_iff₀ hm).mpr hu).trans_lt (half_lt_self hε)

#print axioms monotone_prefix_ties
#print axioms eventually_averagedJumpCount_eq_weighted_ties
#print axioms eventually_blockTies_le_twice_averagedJumpCount
#print axioms eventually_averagedJumpCount_overlap
#print axioms averagedJumpCount_central_upper
#print axioms ties_vanish_iff_averagedJump
#print axioms simpleCritical_density_of_averagedJump_upper

end RiemannResearch.Analysis.DyadicHMHContour
