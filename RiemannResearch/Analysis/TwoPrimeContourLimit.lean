import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import RiemannResearch.Analysis.TwoPrimeContourProfile
import RiemannResearch.Analysis.TwoPrimeContourLine
import RiemannResearch.Analysis.TwoPrimeContourSections
import RiemannResearch.Analysis.TwoPrimeContourGerm
import RiemannResearch.Analysis.TwoPrimeContourArea
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import RiemannResearch.Analysis.TwoPrimeContour
import RiemannResearch.Analysis.TwoPrimeMesh
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Finiteness
import Lean.Elab.Tactic.Omega
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.ThmE.Statement
import RiemannResearch.RH.WeilExplicitFormula.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The exact area law for the level-six two-shift contour

Source: user-provided local rescaling argument. Use the project's strip_locate
to cover the negative set by disjoint pieces for all sufficiently small h.
After dilation an indicator converges off a polynomial null set and is bounded
by a fixed integrable indicator. Taking the local limits in the stated order
also gives separate area tests for RH and simplicity. The arithmetic estimates
needed to satisfy those tests remain open.
-/

noncomputable section
open Filter Metric MeasureTheory Zeta23 Zeta23.ThmE
open scoped Topology ENNReal Pointwise
namespace RiemannResearch.Analysis.TwoPrimeContour
open TwoPrimeMesh

/-- Distinct zeros in the closed right half-box, counted once each. -/
def areaZeros (R b : ℝ) : Finset ℂ := by
  classical
  exact (zetaSeam.finite_window (-R - 1) R).toFinset.filter (· ∈ box R b)

@[simp] theorem mem_areaZeros {R b : ℝ} {s : ℂ} :
    s ∈ areaZeros R b ↔ s ∈ box R b ∧ IsNontrivialZero s := by
  classical
  rw [areaZeros, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => ⟨h.2,h.1.1⟩, fun ⟨hs,hz⟩ => by
    have hi := abs_le.mp ((Complex.abs_im_le_norm s).trans hs.1)
    exact ⟨⟨hz,by linarith,hi.2⟩,hs⟩⟩

/-- No restriction is imposed on zeros on the left edge. -/
def ClearOuter (R b : ℝ) : Prop :=
  ∀ s ∈ areaZeros R b, ‖s‖ < R ∧ s.re < b

theorem profile_measurable (line : Prop) [Decidable line] (m : ℕ) :
    MeasurableSet (profileRegion line m) := by
  have hc := continuous_areaProfile line m
  change MeasurableSet ({w : ℂ | line → 0 ≤ w.re} ∩ {w | areaProfile line m w < 0})
  refine MeasurableSet.inter ?_ (measurableSet_lt hc.measurable measurable_const)
  by_cases hl : line
  · simp only [hl, true_implies]
    exact measurableSet_le measurable_const Complex.continuous_re.measurable
  · simp [hl]

theorem negative_measurable {R b : ℝ} (hb : b < 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, MeasurableSet (negativeSet R b h) := by
  classical
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < (1 - b) / 6 by linarith))]
    with h hp hq
  change 0 < h at hp
  change h < (1 - b) / 6 at hq
  have hc (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3 * h) :
      ContinuousOn (fun z => stripSample z x) (box R b) := by
    apply ContinuousOn.congr (f := fun z => F (z + (x : ℂ)))
    · intro z hz
      have h0 : 0 < (z + (x : ℂ)).re := by
        rw [Complex.add_re, Complex.ofReal_re]
        linarith [hz.2.1]
      have h1 : (z + (x : ℂ)).re < 1 := by
        rw [Complex.add_re, Complex.ofReal_re]
        linarith [hz.2.2]
      have hf := (orders h0 h1).1.continuousAt
      have hshift : ContinuousAt (fun t : ℂ => t + (x : ℂ)) z := by fun_prop
      apply ContinuousAt.continuousWithinAt
      exact hf.tendsto.comp hshift.tendsto
    · intro z hz
      exact strip_cauchy hz.2.1 (hz.2.2.trans_lt hb) hx (by linarith [hz.2.2])
  have hsc : ContinuousOn (fun z => stripContrast z h) (box R b) := by
    have h2 := hc (2*h) (by positivity) (by linarith)
    have h3 := hc (3*h) (by positivity) le_rfl
    unfold stripContrast
    fun_prop
  have hm := hsc.measurable_piecewise (g := fun _ => 0) continuousOn_const
    (compact_box R b).measurableSet
  convert measurableSet_lt hm (show Measurable (fun _ : ℂ => (0 : ℝ)) from measurable_const) using 1
  ext z
  by_cases hz : z ∈ box R b <;> simp [negativeSet, Set.piecewise, hz]

private def areaRadius (s : ℂ) : ℝ := 24 * (zeroMult s : ℝ) + 2

private def piece (R b h : ℝ) (s : ℂ) : Set ℂ :=
  negativeSet R b h ∩ closedBall s (areaRadius s * h)

private def zoom (R b : ℝ) (s : ℂ) (h : ℝ) : Set ℂ :=
  (fun w : ℂ => s + h • w) ⁻¹' piece R b h s

private theorem zoom_bound {R b h : ℝ} (hp : 0 < h) (s : ℂ) :
    zoom R b s h ⊆ closedBall (0 : ℂ) (areaRadius s) := by
  intro w hw
  have ht : s + h • w ∈ closedBall s (areaRadius s * h) := hw.2
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hp.le, mul_comm (areaRadius s)] at ht
  rw [mem_closedBall, dist_zero_right]
  exact le_of_mul_le_mul_left ht hp

private theorem zoom_real {R b h : ℝ} (hp : 0 < h) (s : ℂ) :
    volume.real (zoom R b s h) = volume.real (piece R b h s) / h ^ 2 := by
  rw [measureReal_def, measureReal_def]
  change (volume ((h • ·) ⁻¹' ((s + ·) ⁻¹' piece R b h s))).toReal = _
  rw [Measure.addHaar_preimage_smul volume hp.ne', measure_preimage_add,
    Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (by positivity), mul_comm, div_eq_mul_inv]

private theorem apart (s t : ℂ) (hne : s ≠ t) (r : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, r * h + areaRadius t * h < dist s t := by
  have hc : ContinuousAt (fun h : ℝ => r * h + areaRadius t * h) 0 := by fun_prop
  exact mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds (by
    simpa using dist_pos.mpr hne)))

/-- The cutoff causes no loss. At each fixed w all the other localization
balls eventually miss the dilated sample, even for w outside the cutoff. -/
private theorem zoom_germ {R b : ℝ} (hb : b < 1)
    {s : ℂ} (hs : s ∈ areaZeros R b) (hr : ‖s‖ < R) (hu : s.re < b) {w : ℂ}
    (hne : areaProfile (s.re = 1 / 2) (zeroMult s) w ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (w ∈ zoom R b s h ↔
      w ∈ profileRegion (s.re = 1 / 2) (zeroMult s)) := by
  have haway : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ areaZeros R b,
      s ≠ t → ‖w‖ * h + areaRadius t * h < dist s t := by
    refine (eventually_all_finset _).mpr fun t _ => ?_
    by_cases he : s = t
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    exact (apart s t he ‖w‖).mono fun _ hh _ => hh
  have hl := (mem_areaZeros.mp hs).1.2.1
  filter_upwards [haway, germ_negative_iff hb hl hu hr w hne,
    strip_locate (R := R) hb, self_mem_nhdsWithin] with h ha hg hf hp
  change 0 < h at hp
  refine ⟨fun hw => hg.mp hw.1, fun hw => ?_⟩
  have hz := hg.mpr hw
  refine ⟨hz, ?_⟩
  obtain ⟨t,ht,hzt,_,hd⟩ := hf _ hz.1 hz.2.le
  have heq : s = t := by
    by_contra hn
    apply (ha t (mem_areaZeros.mpr ⟨ht,hzt⟩) hn).not_ge
    apply (dist_triangle s (s + h • w) t).trans
    rw [dist_comm s, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hp.le, mul_comm h, dist_eq_norm]
    exact add_le_add le_rfl hd
  rw [mem_closedBall, heq, dist_eq_norm]
  subst t
  exact hd

/-- Area convergence for one localization ball. -/
theorem local_area_limit {R b : ℝ} (hb : b < 1)
    {s : ℂ} (hs : s ∈ areaZeros R b) (hr : ‖s‖ < R) (hu : s.re < b) :
    Tendsto (fun h : ℝ => volume.real (negativeSet R b h ∩
        closedBall s ((24 * (zeroMult s : ℝ) + 2) * h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 (profileArea (s.re = 1 / 2) (zeroMult s))) := by
  classical
  let D := closedBall (0 : ℂ) (areaRadius s)
  let A := profileRegion (s.re = 1 / 2) (zeroMult s)
  have hm : ∀ᶠ h : ℝ in 𝓝[>] 0, MeasurableSet (zoom R b s h) := by
    filter_upwards [negative_measurable (R := R) hb] with h hh
    exact (hh.inter measurableSet_closedBall).preimage
      (show Continuous (fun w : ℂ => s + h • w) by fun_prop).measurable
  have hlim : Tendsto (fun h : ℝ => ∫ w, (zoom R b s h).indicator (1 : ℂ → ℝ) w)
      (𝓝[>] 0) (𝓝 (∫ w, A.indicator (1 : ℂ → ℝ) w)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (D.indicator (1 : ℂ → ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [hm] with h hh
      exact (measurable_const.indicator hh).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hp
      apply Eventually.of_forall
      intro w
      by_cases hw : w ∈ zoom R b s h
      · have hd : w ∈ D := zoom_bound hp s hw
        simp [Set.indicator_of_mem hw, Set.indicator_of_mem hd]
      · by_cases hd : w ∈ D <;> simp [hw, hd]
    · apply (integrable_indicator_iff measurableSet_closedBall).mpr
      exact integrableOn_const (measure_closedBall_lt_top.ne)
    · have hmul := zetaSeam.one_le_mult s (mem_areaZeros.mp hs).2
      filter_upwards [areaProfile_ae_ne (s.re = 1 / 2) hmul] with w hw
      apply tendsto_const_nhds.congr'
      filter_upwards [zoom_germ hb hs hr hu hw] with h hh
      change (w ∈ zoom R b s h ↔ w ∈ A) at hh
      by_cases ha : w ∈ A
      · simp [ha, hh.mpr ha]
      · simp [ha, mt hh.mp ha]
  rw [integral_indicator_one (show MeasurableSet A from profile_measurable _ _)] at hlim
  apply hlim.congr'
  filter_upwards [hm, self_mem_nhdsWithin] with h hh hp
  rw [integral_indicator_one hh]
  exact zoom_real hp s

/-- Exact additive planar area limit using the actual signed contour.
No hypothesis on the locations or orders of the interior zeros. -/
theorem negative_area_limit {R b : ℝ} (hb : b < 1) (hclear : ClearOuter R b) :
    Tendsto (fun h : ℝ => volume.real (negativeSet R b h) / h ^ 2)
      (𝓝[>] 0) (𝓝 (∑ s ∈ areaZeros R b, profileArea (s.re = 1 / 2) (zeroMult s))) := by
  classical
  have hd : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s ∈ areaZeros R b, ∀ t ∈ areaZeros R b,
      s ≠ t → areaRadius s * h + areaRadius t * h < dist s t := by
    refine (eventually_all_finset _).mpr fun s _ => (eventually_all_finset _).mpr fun t _ => ?_
    by_cases he : s = t
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    exact (apart s t he (areaRadius s)).mono fun _ hh _ => hh
  apply (tendsto_finsetSum (f := fun s h => volume.real (piece R b h s) / h ^ 2)
    (a := fun s => profileArea (s.re = 1 / 2) (zeroMult s))
    (areaZeros R b) (fun s hs => local_area_limit hb hs (hclear s hs).1 (hclear s hs).2)).congr'
  filter_upwards [hd, strip_locate (R := R) hb, negative_measurable (R := R) hb] with h ha hf hm
  have he : negativeSet R b h = ⋃ s ∈ areaZeros R b, piece R b h s := by
    ext z
    rw [Set.mem_iUnion₂]
    constructor
    · intro hz
      obtain ⟨s,hs,hzs,_,hr⟩ := hf z hz.1 hz.2.le
      exact ⟨s,mem_areaZeros.mpr ⟨hs,hzs⟩, hz, by
        rw [mem_closedBall,dist_eq_norm]; exact hr⟩
    · rintro ⟨s,_,hz⟩
      exact hz.1
  have hd' : (areaZeros R b : Set ℂ).PairwiseDisjoint (piece R b h) := by
    intro s hs t ht hne
    apply Set.disjoint_left.mpr
    intro z hzs hzt
    apply (ha s hs t ht hne).not_ge
    apply (dist_triangle s z t).trans
    rw [dist_comm s]
    exact add_le_add (mem_closedBall.mp hzs.2) (mem_closedBall.mp hzt.2)
  have hfin (s : ℂ) (_ : s ∈ areaZeros R b) : volume (piece R b h s) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_closedBall_lt_top)
  rw [he, measureReal_biUnion_finset hd' (fun _ _ => hm.inter measurableSet_closedBall) hfin,
    Finset.sum_div]


/-- The area with spatial resolution r, computed solely from the contour. -/
def spotArea (p : ℂ) (r h : ℝ) : ℝ :=
  volume.real (negativeSet (‖p‖+1) ((p.re+1)/2) h ∩ closedBall p r) / h^2

/-- The spatial scale tends to zero after the contour scale. -/
def areaAtom (p : ℂ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => limUnder (𝓝[>] (0 : ℝ)) (spotArea p r)

open scoped Classical in
private theorem isolate_piece {R b : ℝ} (hb : b < 1) (p : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      negativeSet R b h ∩ closedBall p r =
        if p ∈ areaZeros R b then piece R b h p else ∅ := by
  classical
  have hsep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ s ∈ areaZeros R b,
      p ≠ s → r + r < dist p s := by
    refine (eventually_all_finset _).mpr fun s _ => ?_
    by_cases he : p = s
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc : ContinuousAt (fun r : ℝ => r + r) 0 := by fun_prop
    have ht : ∀ᶠ r : ℝ in 𝓝 0, r + r < dist p s :=
      hc.eventually (gt_mem_nhds (by simpa using dist_pos.mpr he))
    exact mem_nhdsWithin_of_mem_nhds (ht.mono fun _ hr _ => hr)
  filter_upwards [hsep, self_mem_nhdsWithin] with r hsep' hr
  change 0 < r at hr
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s ∈ areaZeros R b, areaRadius s * h < r := by
    refine (eventually_all_finset _).mpr fun s _ => ?_
    have hc : ContinuousAt (fun h : ℝ => areaRadius s * h) 0 := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds (by simpa using hr)))
  filter_upwards [hsmall, strip_locate (R := R) hb] with h hsm hf
  ext z
  constructor
  · rintro ⟨hz,hzp⟩
    obtain ⟨s,hs,hzs,_,hd⟩ := hf z hz.1 hz.2.le
    have hmem := mem_areaZeros.mpr ⟨hs,hzs⟩
    have he : p = s := by
      by_contra hn
      apply (hsep' s hmem hn).not_ge
      apply (dist_triangle p z s).trans
      rw [dist_comm p, dist_eq_norm z s]
      exact add_le_add (mem_closedBall.mp hzp) (hd.trans (hsm s hmem).le)
    subst s
    rw [if_pos hmem]
    exact ⟨hz, by rw [mem_closedBall, dist_eq_norm]; exact hd⟩
  · split
    · rename_i hp
      intro hz
      exact ⟨hz.1, mem_closedBall.mpr ((mem_closedBall.mp hz.2).trans (hsm p hp).le)⟩
    · exact fun hz => (Set.notMem_empty _ hz).elim

open scoped Classical in
theorem areaAtom_eq {p : ℂ} (hl : 1 / 2 ≤ p.re) (hu : p.re < 1) :
    areaAtom p =
      if IsNontrivialZero p then profileArea (p.re = 1 / 2) (zeroMult p) else 0 := by
  classical
  let R := ‖p‖ + 1
  let b := (p.re+1)/2
  have hb : b < 1 := by unfold b; linarith
  have hr : ‖p‖ < R := by unfold R; linarith
  have hu' : p.re < b := by unfold b; linarith
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [isolate_piece (R := R) hb p] with r he
  symm
  apply Tendsto.limUnder_eq
  by_cases hz : IsNontrivialZero p
  · have hm : p ∈ areaZeros R b := mem_areaZeros.mpr ⟨⟨hr.le,hl,hu'.le⟩,hz⟩
    rw [if_pos hz]
    apply (local_area_limit hb hm hr hu').congr'
    filter_upwards [he] with h hh
    rw [if_pos hm] at hh
    change volume.real (piece R b h p) / h ^ 2 = volume.real
      (negativeSet R b h ∩ closedBall p r) / h ^ 2
    rw [hh]
  · have hm : p ∉ areaZeros R b := fun h => hz (mem_areaZeros.mp h).2
    rw [if_neg hz]
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with h hh
    rw [if_neg hm] at hh
    change 0 = volume.real (negativeSet R b h ∩ closedBall p r) / h ^ 2
    simp [hh]

private theorem profile_congr {p q : Prop} [Decidable p] [Decidable q] (he : p ↔ q) (m : ℕ) :
    profileArea p m = profileArea q m := by
  have h := propext he
  subst q
  exact congrArg (fun d => @profileArea p d m) (Subsingleton.elim _ _)

private theorem profile_increases (line : Prop) [Decidable line] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) : profileArea line m < profileArea line n := by
  by_cases h : line
  · rw [profile_congr (iff_true_intro h), profile_congr (iff_true_intro h)]
    exact line_profile_strict hm hmn
  · rw [profile_congr (iff_false_intro h), profile_congr (iff_false_intro h)]
    exact off_profile_strict hm hmn

open TiltedPrimeOrdinate UnifiedPrimeOrdinate

/-- The first off-line area threshold tests RH alone. -/
theorem rh_iff_areaAtom :
    RiemannHypothesis ↔ ∀ p : ℂ, 1 / 2 < p.re → p.re < 1 → areaAtom p < 12 * Real.pi := by
  constructor
  · intro rh p hl hu
    have hn : ¬ IsNontrivialZero p := fun hz => hl.ne' (RH_implies_on_line rh hz)
    rw [areaAtom_eq hl.le hu, if_neg hn]
    positivity
  · intro h
    have hright (p : ℂ) (hz : IsNontrivialZero p) : p.re ≤ 1 / 2 := by
      by_contra! hl
      have ht := h p hl hz.2.2
      rw [areaAtom_eq hl.le hz.2.2, if_pos hz,
        profile_congr (iff_false_intro hl.ne')] at ht
      exact ht.not_ge (off_profile_lower (zetaSeam.one_le_mult p hz))
    apply RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line.mpr
    intro p hz h0 h1
    have hp : IsNontrivialZero p := ⟨hz,h0,h1⟩
    have hm := hright (reflect p) (zetaSeam.reflect_zero p hp)
    rw [reflect_re] at hm
    exact le_antisymm (hright p hp) (by linarith)

/-- The second threshold tests simplicity even when RH is not assumed. -/
theorem simple_iff_areaAtom :
    Silent.SimpleZeros ↔ ∀ p : ℂ, 1 / 2 ≤ p.re → p.re < 1 →
      areaAtom p < profileArea (p.re = 1 / 2) 2 := by
  constructor
  · intro h p hl hu
    rw [areaAtom_eq hl hu]
    have ht := profile_increases (p.re = 1 / 2) le_rfl (by decide : 1 < 2)
    split
    · rename_i hz
      rw [h p hz]
      exact ht
    · exact (show 0 ≤ profileArea (p.re = 1 / 2) 1 from ENNReal.toReal_nonneg).trans_lt ht
  · intro h
    have hright (p : ℂ) (hz : IsNontrivialZero p) (hl : 1 / 2 ≤ p.re) :
        zeroMult p = 1 := by
      have ht := h p hl hz.2.2
      rw [areaAtom_eq hl hz.2.2, if_pos hz] at ht
      have h1 := zetaSeam.one_le_mult p hz
      have h2 : zeroMult p < 2 := by
        by_contra! he
        rcases he.eq_or_lt with he | he
        · rw [← he] at ht
          exact lt_irrefl _ ht
        · exact (profile_increases (p.re = 1 / 2) (by decide : 1 ≤ 2) he).not_ge ht.le
      omega
    intro p hz
    rcases le_total (1 / 2) p.re with hl | hl
    · exact hright p hz hl
    rw [← zetaSeam.mult_reflect p hz]
    exact hright _ (zetaSeam.reflect_zero p hz) (by rw [reflect_re]; linarith)

/-- The sum after evaluating both types of coefficient. The real square
root contributes zero outside the positive vertical sections. -/
theorem negative_area_explicit {R b : ℝ} (hb : b < 1) (hclear : ClearOuter R b) :
    Tendsto (fun h : ℝ => volume.real (negativeSet R b h) / h ^ 2) (𝓝[>] 0)
      (𝓝 (∑ s ∈ areaZeros R b, if s.re = 1 / 2 then
        (∫ u in Set.Ici (0 : ℝ), 2 * Real.sqrt (lineRadicand (zeroMult s) u))
        else Real.pi * diskRatio (zeroMult s) / (diskRatio (zeroMult s) - 1)^2)) := by
  convert negative_area_limit hb hclear using 2
  refine Finset.sum_congr rfl fun s hs => ?_
  have hm := zetaSeam.one_le_mult s (mem_areaZeros.mp hs).2
  by_cases he : s.re = 1 / 2
  · rw [if_pos he, profile_congr (iff_true_intro he), line_profile_area hm]
  · rw [if_neg he, profile_congr (iff_false_intro he), off_profile_eq hm]

open scoped ComplexConjugate in
/-- Conjugate zeros have equal weights. On this symmetric box a positive
limit is at least twice the weight of a double zero on the line. -/
theorem signedBox_iff_limit_lt {R b : ℝ} (hb : b < 1) (hclear : ClearOuter R b) :
    SignedBox R b ↔
      limUnder (𝓝[>] (0 : ℝ)) (fun h => volume.real (negativeSet R b h) / h ^ 2) <
        2 * profileArea True 2 := by
  rw [(negative_area_limit hb hclear).limUnder_eq, signedBox_iff hb, escapes_iff hb]
  have hc := line_profile_bounds (m := 1) le_rfl
  constructor
  · intro h
    have hz (s : ℂ) (hs : s ∈ areaZeros R b) :
        profileArea (s.re = 1 / 2) (zeroMult s) = 0 := by
      obtain ⟨hbox,hz⟩ := mem_areaZeros.mp hs
      obtain ⟨he,hm⟩ := h s hbox hz
      rw [profile_congr (iff_true_intro he), le_antisymm hm (zetaSeam.one_le_mult s hz)]
      exact line_profile_one
    rw [Finset.sum_eq_zero hz]
    exact mul_pos (by norm_num) hc.1
  · intro h s hbox hz
    by_cases him : s.im = 0
    · obtain ⟨hm,hl⟩ := PrimeRuns.simple_critical_through_22467_div_1000
        (⟨s,hz⟩ : ActualZeroHorizontalEnergy.ActualZero) (by
          change |s.im| ≤ _
          rw [him]
          norm_num)
      exact ⟨hl,hm.le⟩
    have hs1 : s ≠ 1 := by
      intro he
      exact him (by rw [he, Complex.one_im])
    have hne : s ≠ conj s := by
      intro he
      have hi := congrArg Complex.im he
      rw [Complex.conj_im] at hi
      exact him (by linarith)
    have hconj : conj s ∈ areaZeros R b := by
      apply mem_areaZeros.mpr
      refine ⟨⟨?_,hbox.2⟩,?_,hz.2⟩
      · rw [Complex.norm_conj]
        exact hbox.1
      · rw [Zeta23.riemannZeta_conj hs1, hz.1, map_zero]
    have hm : zeroMult (conj s) = zeroMult s := by
      unfold zeroMult
      rw [analyticOrderAt_zeta_conj hs1]
    let f := fun t : ℂ => profileArea (t.re = 1 / 2) (zeroMult t)
    have hsub : ({s, conj s} : Finset ℂ) ⊆ areaZeros R b := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht <;> subst t
      · exact mem_areaZeros.mpr ⟨hbox,hz⟩
      · exact hconj
    have hp : ∑ t ∈ ({s, conj s} : Finset ℂ), f t < 2 * profileArea True 2 :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub
        (fun _ _ _ => ENNReal.toReal_nonneg)) h
    have hf : f (conj s) = f s := by
      change profileArea (s.re = 1 / 2) (zeroMult (conj s)) =
        profileArea (s.re = 1 / 2) (zeroMult s)
      rw [hm]
    rw [Finset.sum_pair hne, hf] at hp
    have hsingle : profileArea (s.re = 1 / 2) (zeroMult s) < profileArea True 2 := by
      change f s < _
      linarith only [hp]
    have he : s.re = 1 / 2 := by
      by_contra hn
      rw [profile_congr (iff_false_intro hn)] at hsingle
      have ho := hc.2
      rw [off_profile_one] at ho
      exact hsingle.not_ge (ho.le.trans (off_profile_lower (zetaSeam.one_le_mult s hz)))
    rw [profile_congr (iff_true_intro he)] at hsingle
    refine ⟨he, ?_⟩
    by_contra! hn
    rcases (show 2 ≤ zeroMult s by omega).eq_or_lt with hm | hm
    · rw [← hm] at hsingle
      exact lt_irrefl _ hsingle
    · exact (line_profile_strict (by decide : 1 ≤ 2) hm).not_ge hsingle.le

run_cmd do
  for decl in [``negative_area_limit, ``local_area_limit,
      ``areaAtom_eq, ``rh_iff_areaAtom, ``simple_iff_areaAtom,
      ``negative_area_explicit, ``signedBox_iff_limit_lt] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {ax}"

end RiemannResearch.Analysis.TwoPrimeContour
