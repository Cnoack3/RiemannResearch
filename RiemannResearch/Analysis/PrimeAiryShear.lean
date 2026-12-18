import RiemannResearch.Analysis.PrimeAiryNoise
import RiemannResearch.Analysis.PrimeAiryTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Oscillation from shear alone for an ordered sheet

The shear convention is KSZ.Work.IN02.moveEnds_corrected at times
0 and 1 with the first endpoint fixed. See the AI-generated lattice
work prompted by B. Kołodziejek, E. Sorensen and X. Zeng at
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/blob/73720f858a73670f0093dbc481926fa3c3893da9/Lean/KSZ/Work/IN02.lean .
The order property is the quadrangle inequality of Dauvergne, Ortmann
and Virág, The directed landscape, Lemma 9.1. We bound the probability
of the difference at the two endpoints by truncation. This needs neither
local constancy of the difference profile nor a moment assumption.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open RiemannResearch.Analysis.PrimeAiryCorrection

def trim (n : ℕ) (x : ℝ) := max (-(n : ℝ)) (min x (n : ℝ))

theorem trim_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (h : Measurable X) (n : ℕ) :
    Integrable (fun ω => trim n (X ω)) μ := by
  have hm : Measurable (fun ω => trim n (X ω)) :=
    measurable_const.max (h.min measurable_const)
  apply (integrable_const (μ := μ) (n : ℝ)).mono' hm.aestronglyMeasurable
  refine ae_of_all μ fun ω => ?_
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_right _ _)⟩

theorem trim_back (x : ℝ) : ∀ᶠ n : ℕ in atTop, trim n x = x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n h
  rw [trim,min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem ordered_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (p : MeasurePreserving T μ μ)
    {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (ord : ∀ᵐ ω ∂μ, X ω ≤ Y ω) {d : ℝ} (hd : 0 ≤ d)
    (move : ∀ ω, Y ω = X (T ω) + d) (δ : ℝ) :
    δ * μ.real {ω | δ ≤ Y ω - X ω} ≤ d := by
  let A (n : ℕ) (ω : Ω) := trim n (Y ω) - trim n (X ω)
  let E (n : ℕ) := {ω | δ ≤ A n ω}
  have bound (n : ℕ) : δ * μ.real (E n) ≤ d := by
    have nonneg : 0 ≤ᵐ[μ] A n := by
      filter_upwards [ord] with ω h
      exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min h le_rfl))
    have hm : (∫ ω, trim n (X (T ω)) ∂μ) = ∫ ω, trim n (X ω) ∂μ := by
      have ht : Measurable (fun ω => trim n (X ω)) :=
        measurable_const.max (hx.min measurable_const)
      rw [← integral_map p.measurable.aemeasurable ht.aestronglyMeasurable,p.map_eq]
    refine (mul_meas_ge_le_integral_of_nonneg nonneg
      ((trim_int hy n).sub (trim_int hx n)) δ).trans ?_
    change (∫ ω, trim n (Y ω) - trim n (X ω) ∂μ) ≤ d
    have ht : (∫ ω, trim n (Y ω) ∂μ) ≤ ∫ ω, trim n (X (T ω)) + d ∂μ := by
      apply integral_mono (trim_int hy n)
        ((trim_int (hx.comp p.measurable) n).add (integrable_const _))
      intro ω
      change trim n (Y ω) ≤ trim n (X (T ω)) + d
      rw [move]
      simp only [trim,max_def,min_def]
      split_ifs <;> linarith
    have ht' : Integrable (fun ω => trim n (X (T ω))) μ := trim_int (hx.comp p.measurable) n
    rw [integral_add ht' (integrable_const d),
      integral_const,probReal_univ,one_smul] at ht
    rw [integral_sub (trim_int hy n) (trim_int hx n)]
    linarith
  have hm (n : ℕ) : MeasurableSet (E n) := by
    have h : Measurable (A n) :=
      (measurable_const.max (hy.min measurable_const)).sub
        (measurable_const.max (hx.min measurable_const))
    exact measurableSet_le measurable_const h
  have lim : Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real {ω | δ ≤ Y ω - X ω})) := by
    refine replace_event hm (t := fun _ => {ω | δ ≤ Y ω - X ω})
      (fun _ => measurableSet_le measurable_const (hy.sub hx)) ?_ tendsto_const_nhds
    refine ae_of_all μ fun ω => ?_
    filter_upwards [trim_back (X ω),trim_back (Y ω)] with n hn hn'
    change (δ ≤ trim n (Y ω) - trim n (X ω)) ↔ _
    rw [hn,hn']
  exact le_of_tendsto (lim.const_mul δ) (Eventually.of_forall bound)

def shear (d : ℝ) (S : Sheet) : Sheet :=
  ⟨fun p => S (p.1,p.2 + d) + (p.1 - (p.2 + d)) ^ 2 - (p.1 - p.2) ^ 2, by fun_prop⟩

def Ordered (S : Sheet) : Prop :=
  ∀ x : ℝ, 0 ≤ x → Monotone (fun y : ℝ => S (x,y) - S (0,y))

def signal (k : ℕ) (y : ℝ) (S : Sheet) :=
  scale k * (S (((k : ℝ) + 1)⁻¹,y) - S (0,y))

theorem signal_cont (k : ℕ) (y : ℝ) : Continuous (signal k y) :=
  continuous_const.mul ((continuous_eval_const _).sub (continuous_eval_const _))

def span (K : ℝ) (k : ℕ) (S : Sheet) := signal k K S - signal k (-K) S

theorem signal_order {S : Sheet} (hs : Ordered S) (k : ℕ) {x y : ℝ} (h : x ≤ y) :
    signal k x S ≤ signal k y S :=
  mul_le_mul_of_nonneg_left (hs _ (by positivity) h) (Real.sqrt_nonneg _)

theorem signal_shear (K : ℝ) (k : ℕ) (S : Sheet) :
    signal k K S = signal k (-K) (shear (2 * K) S) + 4 * K / scale k := by
  have hs : 0 < scale k := by unfold scale; positivity
  have hq : scale k ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  simp only [signal,shear,ContinuousMap.coe_mk,show -K + 2 * K = K by ring]
  have hn : 0 < (k : ℝ) + 1 := by positivity
  field_simp
  ring_nf
  nlinarith [congrArg (fun x => x * K) hq]

theorem span_tail {μ : Measure Sheet} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (shift : MeasurePreserving (shear (2 * K)) μ μ) (ord : ∀ᵐ S ∂μ, Ordered S)
    (k : ℕ) (δ : ℝ) :
    δ * μ.real {S | δ ≤ span K k S} ≤ 4 * K / scale k := by
  exact ordered_shift shift (signal_cont k (-K)).measurable (signal_cont k K).measurable
    (ord.mono fun _ h => signal_order h k (by linarith)) (by unfold scale; positivity)
    (signal_shear K k) δ

theorem bound_small {μ : Measure Sheet} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (shift : MeasurePreserving (shear (2 * K)) μ μ) (ord : ∀ᵐ S ∂μ, Ordered S)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, μ.real {S | δ ≤ span K k S} < δ / 2 := by
  have h : Tendsto scale atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have he := (tendsto_const_nhds (x := 4 * K)).div_atTop h
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < δ * (δ / 2) by positivity))] with k hk
  exact lt_of_mul_lt_mul_left ((span_tail hK shift ord k δ).trans_lt hk) hd.le

/-- The continuous error on a short sheet. p.1 records the observed
source separation and the multiplier, including lattice rounding. -/
def deviation (K : ℝ) (k : ℕ) (p : (ℝ × ℝ) × Sheet) : C(Icc (-K) K, ℝ) :=
  ⟨fun y => p.1.2 * (p.2 (p.1.1,y.val) - p.2 (0,y.val)) - signal k 0 p.2, by fun_prop⟩

theorem deviation_cont (K : ℝ) (k : ℕ) : Continuous (deviation K k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ((ℝ × ℝ) × Sheet) × Icc (-K) K =>
    p.1.1.2 * (p.1.2 (p.1.1.1,p.2.val) - p.1.2 (0,p.2.val)) - signal k 0 p.1.2)
  refine Continuous.sub ?_ ((signal_cont k 0).comp continuous_fst.snd)
  fun_prop

def parameters (k : ℕ) := (((k : ℝ) + 1)⁻¹,scale k)

theorem deviation_le {K : ℝ} (hk : 0 ≤ K) (k : ℕ) {S : Sheet} (hs : Ordered S) :
    ‖deviation K k (parameters k,S)‖ ≤ span K k S := by
  have h : -K ≤ 0 := by linarith
  have hn := sub_nonneg.mpr (signal_order hs k (h.trans hk))
  apply (ContinuousMap.norm_le _ hn).mpr
  intro y
  change ‖signal k y.val S - signal k 0 S‖ ≤ signal k K S - signal k (-K) S
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [signal_order hs k h, signal_order hs k hk,
    signal_order hs k y.property.1,signal_order hs k y.property.2]

local instance : MetricSpace Sheet := TopologicalSpace.metrizableSpaceMetric Sheet
open RiemannResearch.Analysis.PrimeAirySlab

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem map_law {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {X : Ω → A} (hx : Measurable X) {f : A → B} (hf : Measurable f) :
    (lawOf μ hx).map hf.aemeasurable = lawOf μ (hf.comp hx) :=
  Subtype.ext (Measure.map_map hf hx)

theorem moving {U : ℕ → Ω → Sheet} (hu : ∀ n, Measurable (U n))
    {Q : ProbabilityMeasure Sheet} (law : Tendsto (fun n => lawOf μ (hu n)) atTop (𝓝 Q))
    {p : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (hp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => lawOf μ ((show Measurable (fun _ : Ω => p n) from measurable_const).prodMk (hu n)))
      atTop (𝓝 (Q.map ((show Continuous (fun _ : Sheet => q) from continuous_const).prodMk continuous_id).measurable.aemeasurable)) := by
  have fixed : Tendsto (fun n => lawOf μ ((show Measurable (fun _ : Ω => q) from measurable_const).prodMk (hu n)))
      atTop (𝓝 (Q.map ((show Continuous (fun _ : Sheet => q) from continuous_const).prodMk continuous_id).measurable.aemeasurable)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ law
      ((show Continuous (fun _ : Sheet => q) from continuous_const).prodMk continuous_id)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact map_law (hu n) (measurable_const.prodMk measurable_id)
  refine replace_close (μ := μ) (fun n => realizes_law
    ((show Measurable (fun _ : Ω => p n) from measurable_const).prodMk (hu n)))
    (fun n => realizes_law
    ((show Measurable (fun _ : Ω => q) from measurable_const).prodMk (hu n))) fixed ?_
  intro δ hd
  filter_upwards [Metric.tendsto_nhds.mp hp δ hd] with n hn
  refine ⟨∅,MeasurableSet.empty,by simpa using hd.le,fun ω _ => ?_⟩
  rw [Prod.dist_eq]
  exact max_le hn.le (by simp [hd.le])

/-- No input convergence of an oscillation statistic is needed. Weak
convergence of the short kernel with rounded deterministic arguments
suffices, using the closed event of a sup-norm deviation. -/
theorem oscillation_small {Q : ProbabilityMeasure Sheet}
    {U : ℕ → ℕ → Ω → Sheet} (hu : ∀ n k, Measurable (U n k))
    (law : ∀ k, Tendsto (fun n => lawOf μ (hu n k)) atTop (𝓝 Q))
    {p : ℕ → ℕ → ℝ × ℝ} (hp : ∀ k, Tendsto (fun n => p n k) atTop (𝓝 (parameters k)))
    {K : ℝ} (hk : 0 ≤ K)
    (shift : MeasurePreserving (shear (2 * K)) (Q : Measure Sheet) (Q : Measure Sheet))
    (ord : ∀ᵐ S ∂(Q : Measure Sheet), Ordered S) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      μ.real {ω | δ ≤ ‖deviation K k (p n k,U n k ω)‖} < δ / 2 := by
  filter_upwards [bound_small hk shift ord hd] with k h
  let F := {q : (ℝ × ℝ) × Sheet | δ ≤ ‖deviation K k q‖}
  have cf : IsClosed F := isClosed_le continuous_const (deviation_cont K k).norm
  let g (S : Sheet) := (parameters k,S)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have small : (Q.map hg.measurable.aemeasurable : Measure ((ℝ × ℝ) × Sheet)).real F < δ / 2 := by
    rw [ProbabilityMeasure.toMeasure_map,map_measureReal_apply hg.measurable cf.measurableSet]
    refine lt_of_le_of_lt ?_ h
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ord] with S hs
    exact fun hS => le_trans (show δ ≤ ‖deviation K k (parameters k,S)‖ from hS)
      (deviation_le hk k hs)
  have mov := moving (μ := μ) (fun n => hu n k) (law k) (hp k)
  filter_upwards [closed_cost mov cf small] with n hn
  change (μ.map (fun ω => (p n k,U n k ω))).real F < δ / 2 at hn
  rw [map_measureReal_apply (measurable_const.prodMk (hu n k)) cf.measurableSet] at hn
  exact hn

end RiemannResearch.Analysis.PrimeAiryLattice
