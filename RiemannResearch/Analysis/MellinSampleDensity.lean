import RiemannResearch.Analysis.MellinSampleAveraging
import RiemannResearch.Analysis.MellinSampleGrid
import RiemannResearch.Analysis.MellinSampleEndpoints
import RiemannResearch.Analysis.MellinSampleBoxes
import RiemannResearch.Analysis.MellinSampleTransfer
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.MellinSampleEntire
import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.MellinSamplePositiveApplication
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The one-sided rigidity theorem under RH

Source: *Mellin sampling at zeta ordinates*, pp. 6–7. We use a half-period
grid and average over its offset. This avoids choosing a branch of the
argument of the complex transform. Attainment of the density threshold
by the actual discrepancy is a separate question.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open MellinSampleTransfer PoissonWindow
open RiemannResearch.Probability.OrderedPalm

theorem sign_length {P Q : Law} (hn : P ≠ Q) :
    ∀ᶠ R : ℝ in atTop, 0.499999811402 ≤ lengthRatio (gap P Q) R := by
  have he (t : ℝ) : probe (-t) = probe t := by
    ext y
    simp [probe, neg_mul]
  refine MellinSampleRows.length_lower (continuous_real_gap P Q).measurable
    ?_ (div_pos Real.pi_pos (carrier_bound MellinSampleGaussian.shift_bounds.1).1)
    (grid_bound hn)
  intro t
  simp only [gap,sample,he]

theorem positive_transfer (rh : RiemannHypothesis) {P Q : Law} (hn : P ≠ Q) :
    Tendsto (fun R => fraction (fun u => 0 < gap P Q u) R - lengthRatio (gap P Q) R)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hf⟩ := sign_boundary hn
  apply variable_boundary_limit_of_boxes (actual_small_boxes rh) (fun _ u => 0 < gap P Q u) hC
  filter_upwards [hf] with R hR
  exact ⟨measurableSet_lt measurable_const (continuous_real_gap P Q).measurable, hR⟩

theorem different_laws_bound (rh : RiemannHypothesis) {P Q : Law} (hn : P ≠ Q)
    (p : ℝ → Prop) {c : ℝ} (hc : 0 < c)
    (hp : ∀ u, p u → gap P Q u ≤ Real.exp (-c * u)) :
    limsup (fraction p) atTop ≤ 0.5000001886 := by
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (fraction_nonneg p)) ?_
  filter_upwards [sign_length hn,
    (positive_transfer rh hn).eventually (lt_mem_nhds (show (-0.000000000001 : ℝ) < 0 by norm_num)),
    (small_values rh hn c hc).eventually (gt_mem_nhds (show (0:ℝ) < 0.000000000001 by norm_num))]
    with R hlen htrans hthin
  have hcount := count_cover p (gap P Q) (fun u => Real.exp (-c * u)) hp R
  change -0.000000000001 < fraction (fun u => 0 < (gap P Q) u) R - lengthRatio (gap P Q) R at htrans
  change fraction (fun u => |(gap P Q) u| ≤ Real.exp (-c * u)) R < 0.000000000001 at hthin
  linarith only [hcount, htrans, hthin, hlen]

theorem law_of_density (rh : RiemannHypothesis) {s : Finset Center}
    {c : ℝ} (hc : 0 < c) (hd : 0.50000019 ≤ limsup (fraction (pass s c)) atTop) :
    Tendsto (actualLaw s) atTop (𝓝 (target s)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro P hP
  by_contra hne
  have hu := different_laws_bound rh hne (pass s c) hc (by
    intro u h
    have hl : MapClusterPt (gap P (target s) u) atTop (fun T => discrepancy s T u) :=
      hP.continuousAt_comp (continuous_gap (target s) u).continuousAt
    have hb : ∀ᶠ T in atTop, discrepancy s T u ≤ 2 :=
      Eventually.of_forall fun T => (le_abs_self _).trans (gap_bound _ _ _)
    exact (hl.le_limsup (isBoundedUnder_of_eventually_le hb)).trans h)
  linarith only [hd, hu]

/-- C with no extra sign or level hypothesis. -/
theorem one_sided_iff (rh : RiemannHypothesis) :
    (UnitLimit ordinarySine ↔ criterion) ∧ (UnitLimit ordinarySine ↔ criterion503) := by
  have forward : criterion → UnitLimit ordinarySine := by
    intro h
    apply unit_of_laws rh
    intro s
    obtain ⟨_,hc,hd⟩ := h s
    exact law_of_density rh hc hd
  exact ⟨⟨criterion_of_unit rh,forward⟩,
    ⟨criterion503_of_unit rh,fun h => forward (criterion_of_503 h)⟩⟩

end RiemannResearch.Analysis.UnitProbe.MellinSampling
