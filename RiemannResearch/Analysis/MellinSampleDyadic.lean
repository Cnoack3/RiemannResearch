import RiemannResearch.Analysis.MellinSampleRodgers
import RiemannResearch.Analysis.MellinSampleHeightHole
import RiemannResearch.Analysis.MellinSampleHeightShift
import RiemannResearch.Analysis.MellinSampleHeightLabels
import RiemannResearch.Analysis.MellinSampleTails
import RiemannResearch.Analysis.AriasRodgersHeightCondition

/-!
# The published dyadic normalizations for the two height estimates

The uniform crowd input uses the closed physical interval and an inclusive
threshold. The smooth second moment is over the whole real line with a
weight evaluated at (t−T)/T. A lower bound on that weight over the unit
interval allows the use of Chebyshev on the original dyadic interval.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow MellinSampleTails

/-- Normalization of the unshifted crowd estimate of Rodgers. -/
def UniformCrowd : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ K T : ℝ, 2 ≤ K → 2 ≤ T →
    volume.real {t | t ∈ Icc T (2*T) ∧ K ≤ rodgersLoad T t} / T ≤
      C * Real.exp (-a * (K * Real.log K))

/-- The smoothed second-moment input from Hughes–Rudnick. The height
threshold may depend on the fixed dilation, while V is independent of it. -/
def SmoothMoment : Prop :=
  ∃ (w g : ℝ → ℝ) (m c V : ℝ), 0 < m ∧ 0 < c ∧ (∀ x, 0 ≤ g x) ∧
    (∀ x, 0 ≤ w x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, c ≤ w x) ∧
    ∀ᶠ d : ℝ in atTop,
      (∀ᶠ T : ℝ in atTop,
        Integrable (moment (unshifted T) (fun t => w ((t-T)/T)) g m d) volume) ∧
      Tendsto (fun T => (∫ t, moment (unshifted T) (fun u => w ((u-T)/T)) g m d t) / T)
        atTop (𝓝 V)

private theorem dyadic_volume {T : ℝ} (ht : 0 < T) (E : Set ℝ) :
    (heightMeasure T).real E = volume.real (Ioo T (2*T) ∩ E) / T := by
  rw [measureReal_def, heightMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le), inter_comm, div_eq_inv_mul]
  rfl

theorem rodgersTail_of_uniform (h : UniformCrowd) : RodgersTail := by
  obtain ⟨C,a,hC,ha,h⟩ := h
  refine ⟨C,a,hC,ha,?_⟩
  intro K hK
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun T => measureReal_nonneg))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T ht
  have ht' : 0 < T := by linarith
  rw [dyadic_volume ht']
  refine le_trans ?_ (h K T hK ht)
  apply div_le_div_of_nonneg_right _ ht'.le
  exact measureReal_mono
    (fun t ht => ⟨⟨ht.1.1.le, ht.1.2.le⟩, le_of_lt ht.2⟩)
    (measure_ne_top_of_subset (fun _ h => h.1 : {t | t ∈ Icc T (2*T) ∧ K ≤ rodgersLoad T t} ⊆
      Icc T (2*T)) (by simp))

theorem heightHole_of_smooth {s : Finset Center} (hs : s.Nonempty) (hm : SmoothMoment) :
    HeightHole s := by
  obtain ⟨w,g,m,c,V,hm,hc,hg,hw,hl,hM⟩ := hm
  obtain ⟨q,hq⟩ := hs
  let B := 4 * (|V|+1) / (c * m^2)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,?_⟩
  have ht : Tendsto (fun D : ℝ => D/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually hM, eventually_ge_atTop (2*|loc q|),
    eventually_gt_atTop (0:ℝ)] with D hd hD hp
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun T => measureReal_nonneg))
  filter_upwards [hd.1, hd.2.eventually
    (gt_mem_nhds (show V < |V|+1 by linarith [le_abs_self V])),
    eventually_gt_atTop (0:ℝ)] with T hi hv ht'
  have hE : MeasurableSet (Ioo T (2*T) ∩ shiftedHole (unshifted T) (s.image loc) D) := by
    rw [← height_hole_eq]
    exact measurableSet_Ioo.inter (height_measurableHole s T D)
  have hw' (t : ℝ) (ht : t ∈ Ioo T (2*T)) : c ≤ w ((t-T)/T) :=
    hl _ ⟨div_nonneg (sub_nonneg.mpr ht.1.le) ht'.le,
      (div_le_one ht').mpr (by linarith [ht.2])⟩
  have hh := hole_chebyshev (μ := volume) (by simp) hE (Finset.mem_image_of_mem loc hq)
    hD hp hg hm hc (fun _ => hw _) hw' hi
  rw [← height_hole_eq] at hh
  rw [dyadic_volume ht']
  apply (mul_le_mul_iff_left₀ (show 0 < c * (D/2*m)^2 by positivity)).mp
  rw [div_mul_eq_mul_div]
  refine ((div_le_div_of_nonneg_right hh ht'.le).trans hv.le).trans_eq ?_
  unfold B
  field_simp
  <;> ring

end RiemannResearch.Analysis.UnitProbe.MellinSampling
