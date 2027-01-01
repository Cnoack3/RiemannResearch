import RiemannResearch.Analysis.TwoPrimeContour
import RiemannResearch.Analysis.TwoPrimeMesh
import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.ThmE.Statement
import RiemannResearch.RH.WeilExplicitFormula.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Area of the negative set of the signed level-six contour test

We use planar outer volume. The upper estimate is quadratic in h.
One exceptional zero would force the same power, with a universal lower
coefficient on a slightly larger box. The strict improvement in this
coefficient remains open on general boxes.

Source for the test: the signed contour proposal and the existing
level-six mesh in this project. RunEdgeHeight supplies the finite interval.
-/

noncomputable section
open Filter Metric MeasureTheory Zeta23 Zeta23.ThmE
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.TwoPrimeContour
open TwoPrimeMesh ActualZeroHorizontalEnergy

/-- The height certificate applies on this slightly larger disk because
the real coordinate uses at least 1/4 of the squared norm. -/
theorem signedBox_initial {R b : ℝ} (hb : b < 1) (hR : R ≤ 22472 / 1000) :
    SignedBox R b := by
  apply (signedBox_iff hb).mpr
  apply (escapes_iff hb 1).mpr
  intro s hs hz
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hs.1.trans hR) 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  have hre := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2) hs.2.1 2
  have hi : |s.im| ≤ 22467 / 1000 := by
    by_contra! he
    have h := pow_lt_pow_left₀ he (by norm_num) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at h
    linarith only [h,hsq,hre]
  obtain ⟨hm,hl⟩ := PrimeRuns.simple_critical_through_22467_div_1000
    (⟨s,hz⟩ : ActualZero) hi
  exact ⟨hl,hm.le⟩

/-- The sign holds throughout the certified box at every sufficiently small scale. -/
theorem strip_initial {R b : ℝ} (hb : b < 1) (hR : R ≤ 22472 / 1000) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ box R b, 0 < stripContrast z h :=
  strip_uniform hb ((signedBox_iff hb).mp (signedBox_initial hb hR))

def negativeSet (R b h : ℝ) : Set ℂ := {z ∈ box R b | stripContrast z h < 0}

/-- The area coefficient is independent of h and of the right edge b. -/
theorem negative_area_upper (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ b : ℝ, b < 1 →
      ∀ᶠ h : ℝ in 𝓝[>] 0, volume (negativeSet R b h) ≤ C * (ENNReal.ofReal h) ^ 2 := by
  classical
  let S := (zetaSeam.finite_window (-R - 1) R).toFinset
  let r := fun s : ℂ => 24 * (zeroMult s : ℝ) + 2
  let w := fun s : ℂ => (ENNReal.ofReal (r s)) ^ 2 * (NNReal.pi : ℝ≥0∞)
  refine ⟨∑ s ∈ S, w s, ?_, ?_⟩
  · apply ENNReal.sum_ne_top.mpr
    intro s _
    unfold w
    finiteness
  intro b hb
  filter_upwards [strip_locate (R := R) hb] with h hf
  have hsub : negativeSet R b h ⊆ ⋃ s ∈ S, closedBall s (r s * h) := by
    intro z hz
    obtain ⟨s,hs,hz',_,hr⟩ := hf z hz.1 hz.2.le
    have hi := (Complex.abs_im_le_norm s).trans hs.1
    have hm : s ∈ S := (zetaSeam.finite_window (-R - 1) R).mem_toFinset.mpr
      ⟨hz',by linarith [(abs_le.mp hi).1],(abs_le.mp hi).2⟩
    exact Set.mem_iUnion₂.mpr ⟨s,hm,by rw [mem_closedBall,dist_eq_norm]; exact hr⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le S
    (fun s => closedBall s (r s * h))).trans ?_)
  rw [Finset.sum_mul]
  apply le_of_eq
  refine Finset.sum_congr rfl fun s _ => ?_
  have hr : 0 ≤ r s := by unfold r; positivity
  rw [Complex.volume_closedBall, ENNReal.ofReal_mul hr, mul_pow]
  unfold w
  ac_rfl

/-- The right shift by h/8 puts a whole disk in the box, even at a line zero. -/
theorem negative_area_lower {s : ℂ} {R b : ℝ} (hs : IsNontrivialZero s)
    (hl : 1 / 2 ≤ s.re) (hu : s.re < b) (hb : b < 1) (hr : ‖s‖ < R)
    (hbad : ¬ (s.re = 1 / 2 ∧ zeroMult s ≤ 1)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, volume (ball (0 : ℂ) (h / 8)) ≤ volume (negativeSet R b h) := by
  have hm : s ∈ box R b := ⟨hr.le,hl,hu.le⟩
  filter_upwards [strip_detect hb hm hs hbad,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hr)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hu))] with h hf hp hd he
  change 0 < h at hp
  change h < R - ‖s‖ at hd
  change h < b - s.re at he
  let a := s + ((h / 8 : ℝ) : ℂ)
  have hsub : ball a (h / 8) ⊆ negativeSet R b h := by
    intro z hz
    rw [mem_ball,dist_eq_norm] at hz
    have ha : ‖a - s‖ = h / 8 := by
      unfold a
      rw [add_sub_cancel_left,Complex.norm_of_nonneg (by positivity)]
    have hnear : ‖z - s‖ < h / 4 := by
      have hh := norm_add_le (z - a) (a - s)
      rw [sub_add_sub_cancel] at hh
      linarith only [hh,hz,ha]
    have hre := Complex.abs_re_le_norm (z - a)
    rw [Complex.sub_re,abs_le] at hre
    have har : a.re = s.re + h / 8 := by simp [a]
    have hzm : z ∈ box R b := by
      refine ⟨?_,by linarith,by linarith⟩
      have htri := norm_add_le (z - s) s
      rw [sub_add_cancel] at htri
      linarith
    exact ⟨hzm,hf z hzm hnear⟩
  have hvol := measure_mono (μ := volume) hsub
  rwa [Complex.volume_ball] at hvol ⊢

/-- Arbitrarily small scales below one disk of negative area suffice. -/
theorem signedStrip_iff_area :
    SignedStrip ↔ ∀ R b : ℝ, 1 / 2 < b → b < 1 →
      ∃ᶠ h : ℝ in 𝓝[>] 0, volume (negativeSet R b h) < volume (ball (0 : ℂ) (h / 8)) := by
  constructor
  · intro hg R b hl hb
    apply Eventually.frequently
    filter_upwards [strip_uniform hb ((signedBox_iff hb).mp (hg R b hl.le hb)),
      self_mem_nhdsWithin] with h hu hp
    change 0 < h at hp
    have hem : negativeSet R b h = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun z hz => (hu z hz.1).asymm hz.2
    rw [hem,measure_empty]
    exact Metric.measure_ball_pos volume _ (by positivity)
  · intro h R b _ hb
    apply (signedBox_iff hb).mpr
    apply (escapes_iff hb 1).mpr
    intro s hs hz
    by_contra hn
    have hu : s.re < (s.re + 1) / 2 := by linarith [hz.2.2]
    have hv : (s.re + 1) / 2 < 1 := by linarith [hz.2.2]
    have hr : ‖s‖ < R + 1 := by linarith [hs.1]
    obtain ⟨_,hlt,hle⟩ := ((h (R+1) _ (hs.2.1.trans_lt hu) hv).and_eventually
      (negative_area_lower hz hs.2.1 hu hv hr hn)).exists
    exact hlt.not_ge hle

run_cmd do
  for decl in [``signedBox_initial, ``strip_initial, ``negative_area_upper,
      ``negative_area_lower, ``signedStrip_iff_area] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {ax}"

end RiemannResearch.Analysis.TwoPrimeContour
