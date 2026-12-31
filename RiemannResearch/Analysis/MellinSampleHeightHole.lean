import RiemannResearch.Analysis.MellinSampleHeightLabels
import RiemannResearch.Analysis.MellinSampleHeightShift
import RiemannResearch.Analysis.MellinSampleTails
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.XiPoissonJoint

/-!
# The dyadic hole probability from a uniform centered second moment

For each fixed large dilation it suffices to bound the centered second
moment on the dyadic measure. This step uses all analytic copies before
the shifts by the centers.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow

/-- A weighted second moment for the actual unshifted copied labels, with
no simplicity or limiting point process assumption. -/
def unshifted (T t : ℝ) (j : HeightCopy) := (actual T).x t j.1

theorem height_hole_eq (s : Finset Center) (T D : ℝ) :
    heightHoles s T D = MellinSampleTails.shiftedHole (unshifted T) (s.image loc) D := by
  ext t
  constructor
  · intro ht j q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    by_contra! h
    have h' : |(actual T).x t j.1 - loc p| ≤ D := h
    rw [abs_le] at h'
    exact ht j.1 (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,by
      exact ⟨by linarith [h'.1],by linarith [h'.2]⟩⟩⟩)
  · intro ht ρ hρ
    simp only [mem_iUnion] at hρ
    obtain ⟨q,hq,h⟩ := hρ
    have hm : 1 ≤ (zeroMult ρ.val : ℝ) := (actual T).one_le ρ
    have hm' : 1 ≤ zeroMult ρ.val := by exact_mod_cast hm
    have := ht ⟨ρ,⟨0,hm'⟩⟩ (loc q) (Finset.mem_image_of_mem loc hq)
    change D < |(actual T).x t ρ - loc q| at this
    exact this.not_ge (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)

open MellinSampleTails

theorem height_hole_bound {s : Finset Center} (hs : s.Nonempty)
    {m V : ℝ} (hm : 0 < m) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hV : ∀ᶠ d : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      Integrable (moment (unshifted T) (fun _ => 1) g m d) (heightMeasure T) ∧
      (∫ t, moment (unshifted T) (fun _ => 1) g m d t ∂heightMeasure T) ≤ V) :
    ∀ᶠ D : ℝ in atTop, limsup (fun T => (heightMeasure T).real (heightHoles s T D))
      atTop ≤ (4*V/m^2) * (D^2)⁻¹ := by
  obtain ⟨q,hq⟩ := hs
  have ht : Tendsto (fun D : ℝ => D/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually hV, eventually_ge_atTop (2*|loc q|),
    eventually_gt_atTop (0:ℝ)] with D hd hD hp
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun T => measureReal_nonneg))
  filter_upwards [hd, eventually_gt_atTop (0:ℝ)] with T h ht
  letI : IsProbabilityMeasure (heightMeasure T) := heightMeasure_probability ht
  have hE : MeasurableSet (univ ∩ shiftedHole (unshifted T) (s.image loc) D) := by
    rw [univ_inter, ← height_hole_eq]
    exact height_measurableHole s T D
  have hh := hole_chebyshev (measure_ne_top _ _) hE (Finset.mem_image_of_mem loc hq)
    hD hp hg hm (show (0:ℝ) < 1 by norm_num) (fun _ => zero_le_one)
    (fun _ _ => le_rfl) h.1
  rw [univ_inter, ← height_hole_eq] at hh
  apply (mul_le_mul_iff_left₀ (show 0 < 1 * (D/2*m)^2 by positivity)).mp
  refine (hh.trans h.2).trans_eq ?_
  field_simp
  <;> ring

theorem heightHole_of_moment {s : Finset Center} (hs : s.Nonempty)
    {m V : ℝ} (hm : 0 < m) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hV : ∀ᶠ d : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      Integrable (moment (unshifted T) (fun _ => 1) g m d) (heightMeasure T) ∧
      (∫ t, moment (unshifted T) (fun _ => 1) g m d t ∂heightMeasure T) ≤ V) :
    HeightHole s := by
  refine ⟨max 1 (4*V/m^2), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [height_hole_bound hs hm hg hV] with D hD
  exact hD.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end RiemannResearch.Analysis.UnitProbe.MellinSampling
