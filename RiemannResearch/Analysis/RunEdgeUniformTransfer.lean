import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.PrimePassageTracyWidom
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.RunEdgePrefactor
import RiemannResearch.Analysis.RunEdgeQuantitative
import RiemannResearch.Analysis.RunEdgeSurvivors
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Uniform marked prefactors from dense ordinary tests

Fixed ordinary CDF readings on a dense set suffice for qualitative compact
uniformity. The proof brackets a whole neighborhood by two fixed readings
before extracting a finite cover. No rate is inferred from pointwise limits.
The finite bounds also allow arbitrary moving sets with shrinking CDF floors.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- The same height, level and error certificate serve all real tilts. -/
def EdgeReadings (T s f η c : ℝ) : Prop :=
  ∀ τ : ℝ,
    let A := edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ)
    let P := tiltedOriginCDF .decreasing (rows T) T τ s
    |A * P - f| ≤ η ∧ 0 < P ∧
      |(-Real.log P - Real.log A) + Real.log f| ≤ 2 * η / c

theorem edgeReadings_of_error {T s f η c : ℝ}
    (hn : 0 < rows T) (hN : 0 < Ncount 0 T)
    (hs : s ≤ passageEdgeThreshold (rows T) 0)
    (hc : 0 < c) (hf : c ≤ f)
    (he : |markedEdgeCDF T s - f| ≤ η) (hh : η ≤ c / 2) :
    EdgeReadings T s f η c := by
  intro τ
  obtain ⟨hp,hl⟩ := tiltedOriginCDF_centered_log_error hn hN hs (hc.trans_le hf)
    he (hh.trans (by gcongr)) τ
  refine ⟨?_, hp, hl.trans (div_le_div_of_nonneg_left ?_ hc hf)⟩
  · rwa [tiltedOriginCDF_prefactor_eq hn hN hs]
  · exact mul_nonneg (by norm_num) ((abs_nonneg _).trans he)

/-- Finite uniform estimate on any set of levels. Only the two translated
sets require ordinary error control. The floor c may vary with height. -/
theorem edgeReadings_uniform {K : Set ℝ} {F : ℝ → ℝ} {T cut B E ε ω c : ℝ}
    (hn : 0 < rows T) (hN : 0 < Ncount 0 T)
    (hgood : ∀ z : ℂ, |z.re - 1/2| ≤ cut →
      |markedOriginScore .decreasing (rows T) z - originScore T z.im| ≤ B)
    (htail : strictTail T cut / (Ncount 0 T : ℝ) ≤ E)
    (hc : 0 < c) (hh : ε + E + ω ≤ c / 2)
    (hcap : ∀ s ∈ K, s ≤ passageEdgeThreshold (rows T) 0)
    (hfloor : ∀ s ∈ K, c ≤ F s)
    (hbase : ∀ s ∈ K, OrdinaryEdgeError F T s B ε)
    (hmod : ∀ s ∈ K, edgeCDFModulus F s B ≤ ω) :
    ∀ s ∈ K, EdgeReadings T s (F s) (ε + E + ω) c := by
  intro s hs
  apply edgeReadings_of_error hn hN (hcap s hs) hc (hfloor s hs) _ hh
  exact (markedEdgeCDF_error hgood htail (hbase s hs)).trans
    (add_le_add le_rfl (hmod s hs))

/-- Two fixed ordinary tests bracket all marked readings in an open
neighborhood. The thresholds themselves never move with T. -/
private theorem marked_local_bracket {D : Set ℝ} (hd : Dense D)
    {F : ℝ → ℝ} (hF : Continuous F)
    (hb : ∀ r ∈ D, Tendsto (fun T => occurrenceCDF T r) atTop (𝓝 (F r)))
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ T : ℝ in atTop, ∀ y ∈ U, |markedEdgeCDF T y - F y| ≤ ε := by
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := x))
    (ε/4) (by positivity)
  obtain ⟨l,hl,hlo,hlx⟩ := hd.exists_between (show x-δ < x by linarith)
  obtain ⟨r,hr,hxr,hhi⟩ := hd.exists_between (show x < x+δ by linarith)
  have hnear (y : ℝ) (h1 : x-δ < y) (h2 : y < x+δ) : |F y - F x| < ε/4 := by
    rw [← Real.dist_eq]
    apply hf
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have fl := (abs_lt.mp (hnear l hlo (by linarith))).1
  have fr := (abs_lt.mp (hnear r (by linarith) hhi)).2
  refine ⟨Ioo ((l+x)/2) ((x+r)/2), isOpen_Ioo, ⟨by linarith,by linarith⟩, ?_⟩
  have ltend := (hb l hl).sub exceptional_fraction
  have rtend := (hb r hr).add exceptional_fraction
  rw [sub_zero] at ltend
  rw [add_zero] at rtend
  filter_upwards [eventually_markedEdgeCDF_bounds,
    fieldBudget_tendsto.eventually_le_const (show 0 < (x-l)/2 by linarith),
    fieldBudget_tendsto.eventually_le_const (show 0 < (r-x)/2 by linarith),
    ltend.eventually_const_lt (show F l - ε/4 < F l by linarith),
    rtend.eventually_lt_const (show F r < F r + ε/4 by linarith)] with T hbl h1 h2 gl gr y hy
  have fy := abs_lt.mp (hnear y (by linarith [hy.1]) (by linarith [hy.2]))
  have ml := (hbl l y (by linarith [hy.1])).1
  have mr := (hbl y r (by linarith [hy.2])).2
  rw [abs_le]
  constructor
  · linarith only [gl, ml, fl, fy.2, hε]
  · linarith only [gr, mr, fr, fy.1, hε]

/-- Uniform convergence on each compact set from a dense set of fixed
ordinary readings. This conclusion also holds where F vanishes. -/
theorem markedEdgeCDF_compact_of_dense {D K : Set ℝ} (hd : Dense D) (hk : IsCompact K)
    {F : ℝ → ℝ} (hF : Continuous F)
    (hb : ∀ r ∈ D, Tendsto (fun T => occurrenceCDF T r) atTop (𝓝 (F r)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ s ∈ K, |markedEdgeCDF T s - F s| ≤ ε := by
  choose U ho hx hU using marked_local_bracket hd hF hb hε
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  filter_upwards [(Filter.eventually_all_finset t).mpr (fun i _ => hU i)] with T h s hs
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (ht hs)
  exact h i hi s hm

/-- One compact positive floor gives a uniform relative and logarithmic
estimate. The cap constraint becomes automatic on the whole compact set. -/
theorem edgeReadings_compact_of_dense {D K : Set ℝ} (hd : Dense D) (hk : IsCompact K)
    {F : ℝ → ℝ} (hF : Continuous F) (hp : ∀ s ∈ K, 0 < F s)
    (hb : ∀ r ∈ D, Tendsto (fun T => occurrenceCDF T r) atTop (𝓝 (F r))) :
    ∃ c : ℝ, 0 < c ∧ (∀ s ∈ K, c ≤ F s) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ c / 2 →
      ∀ᶠ T : ℝ in atTop, ∀ s ∈ K, EdgeReadings T s (F s) ε c := by
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne hF.continuousOn
    obtain ⟨b,hb'⟩ := hk.bddAbove
    have hn := cubic_schedule_limits.rows_atTop
    refine ⟨F x, hp x hx, fun _ hs => hmin hs, ?_⟩
    intro ε hε hh
    filter_upwards [markedEdgeCDF_compact_of_dense hd hk hF hb hε,
      hn.eventually_gt_atTop 0, eventually_count_pos,
      (passageEdgeThreshold_atTop.comp hn).eventually_ge_atTop b]
      with T he hrow hN hcap s hs
    exact edgeReadings_of_error hrow hN ((hb' hs).trans hcap) (hp x hx) (hmin hs) (he s hs) hh
  · refine ⟨1, one_pos, fun s hs => (hne ⟨s,hs⟩).elim, fun _ _ _ => ?_⟩
    exact Eventually.of_forall fun _ s hs => (hne ⟨s,hs⟩).elim

#print axioms edgeReadings_uniform
#print axioms markedEdgeCDF_compact_of_dense
#print axioms edgeReadings_compact_of_dense

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
