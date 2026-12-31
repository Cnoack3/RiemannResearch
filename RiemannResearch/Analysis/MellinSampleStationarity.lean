import RiemannResearch.Probability.OrderedPalmPositions
import RiemannResearch.Probability.SinePalmWindowLaw
import RiemannResearch.Probability.SineWindowUnion
import RiemannResearch.Analysis.SineVoidInterval
import RiemannResearch.Analysis.SineWindowClustering
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

/-!
# Changing the origin of an ordered sine configuration

The void law determines the ordered configuration. Translating every
integration variable in each Fredholm minor therefore gives invariance
under every nonnegative real shift, including noninteger shifts.
-/
noncomputable section
open Set MeasureTheory
namespace RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint RiemannResearch.Analysis.PrimeCountingWindow

def Window.offset (W : Window) (v : ℝ) : Window where
  carrier := (fun t : ℝ => t-v) ⁻¹' W.carrier
  measurable := (measurable_id.sub_const v) W.measurable
  bounded := by
    obtain ⟨a,b,h⟩ := W.bounded
    exact ⟨a+v,b+v,fun t ht => ⟨(le_sub_iff_add_le.mp (h ht).1),
      (sub_le_iff_le_add.mp (h ht).2)⟩⟩

theorem Window.offset_series (W : Window) (v : ℝ) :
    windowSeries (W.offset v).uniform (W.offset v).length = windowSeries W.uniform W.length := by
  classical
  rw [windowSeries_eq_integral, windowSeries_eq_integral]
  apply tsum_congr
  intro k
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => (W.offset v).measurable),
    ← integral_indicator (MeasurableSet.univ_pi fun _ => W.measurable),
    ← integral_add_right_eq_self _ (fun _ : Fin k => v)]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  have hm : x + (fun _ : Fin k => v) ∈ univ.pi (fun _ => (W.offset v).carrier) ↔
      x ∈ univ.pi (fun _ => W.carrier) := by
    simp [Window.offset]
  have hg : stationarySineGram (x + (fun _ : Fin k => v)) = stationarySineGram x := by
    ext i j
    simp [stationarySineGram]
  simp only [indicator_apply,hm,hg]

private theorem eventually_right (v : ℝ) (x : Config) : ∃ n : ℕ, v < pos x ((n : ℤ)+1) := by
  obtain ⟨k,hk⟩ := x.property.2.2.2.1 v
  exact ⟨k.toNat, hk.trans_le (x.property.1.monotone (by omega))⟩

def offsetCount (v : ℝ) (x : Config) := Nat.find (eventually_right v x)

theorem offsetCount_spec {v : ℝ} (hv : 0 ≤ v) (x : Config) :
    pos x (offsetCount v x) ≤ v ∧ v < pos x ((offsetCount v x : ℤ) + 1) := by
  refine ⟨?_, Nat.find_spec (eventually_right v x)⟩
  cases hn : offsetCount v x with
  | zero => simpa [pos] using x.property.2.1.trans hv
  | succ n =>
    have hn' : n < Nat.find (eventually_right v x) := by change n < offsetCount v x; omega
    exact_mod_cast le_of_not_gt (Nat.find_min (eventually_right v x) hn')

def reorigin {v : ℝ} (hv : 0 ≤ v) (x : Config) : Config := by
  refine ⟨fun k => pos x ((offsetCount v x : ℤ) + k) - v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact sub_lt_sub_right (x.property.1 (show (offsetCount v x : ℤ) + i < (offsetCount v x : ℤ) + j by omega)) v
  · simpa using sub_nonpos.mpr (offsetCount_spec hv x).1
  · exact sub_pos.mpr (offsetCount_spec hv x).2
  · intro t
    obtain ⟨j, hj⟩ := x.property.2.2.2.1 (t + v)
    refine ⟨j - offsetCount v x, ?_⟩
    simpa [add_sub_cancel_left, add_sub_cancel_right, add_sub_cancel, add_comm] using
      (lt_sub_iff_add_lt.mpr hj : t < pos x j - v)
  · intro t
    obtain ⟨j, hj⟩ := x.property.2.2.2.2 (t + v)
    refine ⟨j - offsetCount v x, ?_⟩
    simpa [add_comm] using (sub_lt_iff_lt_add.mpr hj : pos x j - v < t)

theorem reorigin_void {v : ℝ} (hv : 0 ≤ v) (W : Window) :
    reorigin hv ⁻¹' void W.carrier = void (W.offset v).carrier := by
  ext x
  change (∀ i : ℤ, pos x ((offsetCount v x:ℤ)+i) - v ∉ W.carrier) ↔
    ∀ i : ℤ, pos x i - v ∉ W.carrier
  constructor
  · intro h i
    simpa [add_comm] using h (i-(offsetCount v x:ℤ))
  · exact fun h i => h _

theorem measurable_reorigin {v : ℝ} (hv : 0 ≤ v) : Measurable (reorigin hv) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro k
  have h : Measurable (fun p : Config × ℕ => pos p.1 ((p.2 : ℤ) + k) - v) :=
    measurable_from_prod_countable_left fun n => (measurable_pos ((n : ℤ) + k)).sub_const _
  have hc : Measurable (offsetCount v) := measurable_find (eventually_right v)
    (fun n => measurableSet_lt measurable_const (measurable_pos ((n : ℤ) + 1)))
  exact h.comp (measurable_id.prodMk hc)

theorem SineVoidLaw.reorigin_preserving {P : Measure Config} [IsProbabilityMeasure P]
    (h : SineVoidLaw P) {v : ℝ} (hv : 0 ≤ v) : MeasurePreserving (reorigin hv) P P := by
  have hm := measurable_reorigin hv
  refine ⟨hm, ?_⟩
  letI := Measure.isProbabilityMeasure_map hm.aemeasurable (μ := P)
  refine SineVoidLaw.unique (Janossy.voidLaw_of_single ?_) h
  intro W
  rw [Measure.real,Measure.map_apply hm (measurableSet_void W.measurable),reorigin_void]
  exact (h.single (W.offset v)).trans (W.offset_series v)

end RiemannResearch.Probability.OrderedPalm
