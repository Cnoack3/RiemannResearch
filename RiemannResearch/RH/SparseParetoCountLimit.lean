import RiemannResearch.RH.SparseParetoCountTransport
import RiemannResearch.RH.SparseParetoMellinFredholm
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.IdentDistrib

/-!
# One common coupling for all sparse counts in a fixed window

Source: the common-quantile argument for ordered scalar distributions.
For each fixed window, the sequence of coupled counts stabilizes almost surely.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators Topology ENNReal

namespace RiemannResearch.RH.Pareto.SparseMellin
open ProbabilityTheory.ContinuousProjectionDPP (windowCount measurable_windowCount windowCount_le)

def countCDF (B : Set ℝ) (N k : ℕ) : I :=
  ⟨(finiteLaw N).real {x | windowCount B x ≤ k}, measureReal_nonneg, measureReal_le_one⟩

def coupledCount (B : Set ℝ) (N : ℕ) (u : I) : ℕ :=
  sInf {k : ℕ | u ≤ countCDF B N k}

private theorem cdf_full (B : Set ℝ) (N : ℕ) (u : I) : u ≤ countCDF B N N := by
  have he : {x : Fin N → ℝ | windowCount B x ≤ N} = Set.univ :=
    Set.eq_univ_of_forall (windowCount_le B)
  change (u : ℝ) ≤ (finiteLaw N).real {x | windowCount B x ≤ N}
  rw [he, probReal_univ]
  exact u.property.2

theorem coupledCount_le (B : Set ℝ) (N : ℕ) (u : I) (k : ℕ) :
    coupledCount B N u ≤ k ↔ u ≤ countCDF B N k := by
  refine ⟨fun h => ?_, fun h => Nat.sInf_le (s := {j | u ≤ countCDF B N j}) h⟩
  have hm : u ≤ countCDF B N (coupledCount B N u) :=
    Nat.sInf_mem (s := {j | u ≤ countCDF B N j}) ⟨N,cdf_full B N u⟩
  apply hm.trans
  change (finiteLaw N).real {x | windowCount B x ≤ coupledCount B N u} ≤
    (finiteLaw N).real {x | windowCount B x ≤ k}
  exact measureReal_mono (fun _ hx => le_trans hx h) (measure_ne_top _ _)

private theorem quantile_preimage (B : Set ℝ) (N k : ℕ) :
    coupledCount B N ⁻¹' Set.Iic k = Set.Iic (countCDF B N k) := by
  ext u
  exact coupledCount_le B N u k

theorem measurable_coupledCount (B : Set ℝ) (N : ℕ) : Measurable (coupledCount B N) := by
  apply measurable_of_Iic
  intro k
  rw [quantile_preimage]
  exact measurableSet_Iic

theorem coupledCount_law {B : Set ℝ} (hB : MeasurableSet B) (N : ℕ) :
    volume.map (coupledCount B N) = (finiteLaw N).map (windowCount B) := by
  apply Measure.ext_of_Iic
  intro k
  rw [Measure.map_apply (measurable_coupledCount B N) measurableSet_Iic,
    Measure.map_apply (measurable_windowCount hB) measurableSet_Iic, quantile_preimage,
    unitInterval.volume_Iic]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem coupledCount_mono {B : Set ℝ} (hB : MeasurableSet B) (u : I) :
    Monotone (fun n => coupledCount B n u) := by
  intro n m hnm
  obtain ⟨_,_,U,V,hU,hV,h1,h2,hUV⟩ := sparse_count_coupling hB hnm
  have hc (k : ℕ) : countCDF B m k ≤ countCDF B n k := by
    change ((finiteLaw m) (windowCount B ⁻¹' Set.Iic k)).toReal ≤
      ((finiteLaw n) (windowCount B ⁻¹' Set.Iic k)).toReal
    rw [← Measure.map_apply (measurable_windowCount hB) measurableSet_Iic,
      ← Measure.map_apply (measurable_windowCount hB) measurableSet_Iic,
      h1, h2, Measure.map_apply hU measurableSet_Iic, Measure.map_apply hV measurableSet_Iic]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun x hx => (hUV x).trans hx)
  exact (coupledCount_le _ _ _ _).2 (((coupledCount_le B m u _).1 le_rfl).trans (hc _))

theorem coupledCount_integrable (B : Set ℝ) (N : ℕ) :
    Integrable (fun u => (coupledCount B N u : ℝ)) volume := by
  apply (integrable_const (N : ℝ)).mono'
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_coupledCount B N)).aestronglyMeasurable
  refine Eventually.of_forall fun u => ?_
  change ‖(coupledCount B N u : ℝ)‖ ≤ (N : ℝ)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr ((coupledCount_le B N u N).2 (cdf_full B N u))

theorem coupledCount_mean {B : Set ℝ} (hB : MeasurableSet B) (N : ℕ) :
    (∫ u, (coupledCount B N u : ℝ)) = ∑ j ∈ Finset.range N, mass B j := by
  have hid : IdentDistrib (coupledCount B N) (windowCount B) volume (finiteLaw N) :=
    ⟨(measurable_coupledCount B N).aemeasurable, (measurable_windowCount hB).aemeasurable,
      coupledCount_law hB N⟩
  exact (hid.comp (measurable_of_countable (fun k : ℕ => (k : ℝ)))).integral_eq.trans
    (sparse_count_coupling hB (le_refl N)).1

def limitSize (B : Set ℝ) (u : I) : ℝ≥0∞ := ⨆ n, (coupledCount B n u : ℝ≥0∞)

def limitCount (B : Set ℝ) (u : I) : ℕ := ⌊(limitSize B u).toReal⌋₊

theorem measurable_limitSize (B : Set ℝ) : Measurable (limitSize B) :=
  Measurable.iSup fun n => (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
    (measurable_coupledCount B n)

theorem measurable_limitCount (B : Set ℝ) : Measurable (limitCount B) :=
  (measurable_limitSize B).ennreal_toReal.nat_floor

theorem limitSize_mean {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B) :
    (∫⁻ u, limitSize B u) = ENNReal.ofReal (∑' j, mass B j) := by
  let f : ℕ → I → ℝ≥0∞ := fun n u => (coupledCount B n u : ℝ≥0∞)
  have hm : Monotone f := fun _ _ h u => Nat.cast_le.mpr (coupledCount_mono hB u h)
  have he (n : ℕ) : (∫⁻ u, f n u) = ENNReal.ofReal (∑ j ∈ Finset.range n, mass B j) := by
    rw [← coupledCount_mean hB, ofReal_integral_eq_lintegral_ofReal (coupledCount_integrable B n)
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
    simp [f]
  unfold limitSize
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_coupledCount B n)
  rw [lintegral_iSup (f := f) hf hm]
  have hlim := tendsto_atTop_iSup (show Monotone (fun n => ∫⁻ u, f n u) from
    fun _ _ h => lintegral_mono (hm h))
  apply tendsto_nhds_unique hlim
  simp_rw [he]
  exact (ENNReal.continuous_ofReal.tendsto _).comp (mass_summable hb).hasSum.tendsto_sum_nat

private theorem size_finite {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B) :
    ∀ᵐ u ∂volume, limitSize B u < ∞ :=
  ae_lt_top (measurable_limitSize B) (by rw [limitSize_mean hb hB]; exact ENNReal.ofReal_ne_top)

theorem coupledCount_stabilizes {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B) :
    ∀ᵐ u ∂volume, ∀ᶠ n in atTop, coupledCount B n u = limitCount B u := by
  filter_upwards [size_finite hb hB] with u hu
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hu.ne
  let f (n : ℕ) := coupledCount B n u
  have hf : BddAbove (Set.range f) := by
    refine ⟨k, ?_⟩
    rintro _ ⟨n,rfl⟩
    have h : (f n : ℝ≥0∞) ≤ limitSize B u := le_iSup (fun j => (f j : ℝ≥0∞)) n
    exact Nat.cast_le.mp (h.trans hk.le)
  obtain ⟨n,hn⟩ := Nat.sSup_mem (Set.range_nonempty f) hf
  have hmax (j : ℕ) : f j ≤ f n := by rw [hn]; exact le_csSup hf (Set.mem_range_self j)
  have he : limitSize B u = (f n : ℝ≥0∞) :=
    le_antisymm (iSup_le fun j => Nat.cast_le.mpr (hmax j))
      (le_iSup (fun j => (f j : ℝ≥0∞)) n)
  filter_upwards [eventually_ge_atTop n] with j hj
  rw [limitCount, he, ENNReal.toReal_natCast, Nat.floor_natCast]
  exact le_antisymm (hmax j) (coupledCount_mono hB u hj)

private theorem size_eq_count_ae {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B) :
    (fun u => (limitSize B u).toReal) =ᵐ[volume] fun u => (limitCount B u : ℝ) := by
  filter_upwards [coupledCount_stabilizes hb hB] with u hu
  obtain ⟨k,hk⟩ := eventually_atTop.1 hu
  have he : limitSize B u = (limitCount B u : ℝ≥0∞) := by
    apply le_antisymm
    · apply iSup_le
      intro j
      exact Nat.cast_le.mpr ((coupledCount_mono hB u (le_max_left j k)).trans_eq
        (hk _ (le_max_right j k)))
    · rw [← hk k le_rfl]
      exact le_iSup (fun j => (coupledCount B j u : ℝ≥0∞)) k
  rw [he, ENNReal.toReal_natCast]

theorem limitCount_integrable {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B) :
    Integrable (fun u => (limitCount B u : ℝ)) volume :=
  (integrable_toReal_of_lintegral_ne_top (measurable_limitSize B).aemeasurable
    (by rw [limitSize_mean hb hB]; exact ENNReal.ofReal_ne_top)).congr (size_eq_count_ae hb hB)

theorem limitCount_mean {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B) :
    (∫ u, (limitCount B u : ℝ)) = ∑' j, mass B j := by
  rw [← integral_congr_ae (size_eq_count_ae hb hB),
    integral_toReal (measurable_limitSize B).aemeasurable (size_finite hb hB),
    limitSize_mean hb hB, ENNReal.toReal_ofReal (tsum_nonneg (mass_nonneg B))]

/-- The omitted local mass is the exact absolute transport cost. -/
theorem count_transport_cost {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B)
    (N : ℕ) :
    (∫ u, |(limitCount B u : ℝ) - coupledCount B N u|) = ∑' j, mass B (j + N) := by
  have he : (fun u => |(limitCount B u : ℝ) - coupledCount B N u|) =ᵐ[volume]
      fun u => (limitCount B u : ℝ) - coupledCount B N u := by
    filter_upwards [coupledCount_stabilizes hb hB] with u hu
    obtain ⟨j,hj,heq⟩ := ((eventually_ge_atTop N).and hu).exists
    exact abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr
      ((coupledCount_mono hB u hj).trans_eq heq)))
  rw [integral_congr_ae he, integral_sub (limitCount_integrable hb hB)
    (coupledCount_integrable B N), limitCount_mean hb hB, coupledCount_mean hB,
    ← (mass_summable hb).sum_add_tsum_nat_add N, add_sub_cancel_left]

/-- Every coupling with the same two marginals costs at least the omitted
mass. Together with `count_transport_cost` this computes the 1-Wasserstein value. -/
theorem count_transport_optimal {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B)
    (N : ℕ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℕ} (hX : IdentDistrib X (windowCount B) μ (finiteLaw N))
    (hY : IdentDistrib Y (limitCount B) μ volume) :
    (∑' j, mass B (j + N)) ≤ ∫ x, |(Y x : ℝ) - X x| ∂μ := by
  have hc : IdentDistrib (coupledCount B N) (windowCount B) volume (finiteLaw N) :=
    ⟨(measurable_coupledCount B N).aemeasurable, (measurable_windowCount hB).aemeasurable,
      coupledCount_law hB N⟩
  have hx := (hX.trans hc.symm).comp (measurable_of_countable (fun k : ℕ => (k : ℝ)))
  have hy := hY.comp (measurable_of_countable (fun k : ℕ => (k : ℝ)))
  have h1 : Integrable (fun x => (X x : ℝ)) μ :=
    hx.integrable_iff.mpr (coupledCount_integrable B N)
  have h2 : Integrable (fun x => (Y x : ℝ)) μ :=
    hy.integrable_iff.mpr (limitCount_integrable hb hB)
  have bound := integral_mono (h2.sub h1) (h2.sub h1).abs (fun x => le_abs_self _)
  simp only [Pi.sub_apply] at bound
  rw [integral_sub h2 h1] at bound
  have ex : (∫ x, (X x : ℝ) ∂μ) = ∑ j ∈ Finset.range N, mass B j :=
    hx.integral_eq.trans (coupledCount_mean hB N)
  have ey : (∫ x, (Y x : ℝ) ∂μ) = ∑' j, mass B j :=
    hy.integral_eq.trans (limitCount_mean hb hB)
  rw [ex, ey, ← (mass_summable hb).sum_add_tsum_nat_add N, add_sub_cancel_left] at bound
  exact bound

/-- Uniform event total-variation bound on the natural-number count laws. -/
theorem count_event_bound {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B)
    (N : ℕ) (A : Set ℕ) :
    |((finiteLaw N).map (windowCount B)).real A - (volume.map (limitCount B)).real A| ≤
      ∑' j, mass B (j + N) := by
  have hA := (Set.to_countable A).measurableSet
  have h1 := hA.preimage (measurable_coupledCount B N)
  have h2 := hA.preimage (measurable_limitCount B)
  rw [← coupledCount_law hB, map_measureReal_apply (measurable_coupledCount B N) hA,
    map_measureReal_apply (measurable_limitCount B) hA,
    ← integral_indicator_one h1, ← integral_indicator_one h2,
    ← integral_sub ((integrable_const _).indicator h1) ((integrable_const _).indicator h2),
    ← count_transport_cost hb hB N]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (((integrable_const _).indicator h1).sub
    ((integrable_const _).indicator h2)).abs
    ((limitCount_integrable hb hB).sub (coupledCount_integrable B N)).abs
  intro u
  have hne (h : limitCount B u ≠ coupledCount B N u) :
      1 ≤ |(limitCount B u : ℝ) - coupledCount B N u| := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hh : (limitCount B u : ℝ) + 1 ≤ coupledCount B N u := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact (show (1 : ℝ) ≤ -((limitCount B u : ℝ) - coupledCount B N u) by linarith).trans
        (neg_le_abs _)
    · have hh : (coupledCount B N u : ℝ) + 1 ≤ limitCount B u := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      exact (show (1 : ℝ) ≤ (limitCount B u : ℝ) - coupledCount B N u by linarith).trans
        (le_abs_self _)
  change |(coupledCount B N ⁻¹' A).indicator (fun _ => (1 : ℝ)) u -
      (limitCount B ⁻¹' A).indicator (fun _ => (1 : ℝ)) u| ≤
      |(limitCount B u : ℝ) - coupledCount B N u|
  classical
  have hi (f : I → ℕ) : (f ⁻¹' A).indicator (fun _ => (1 : ℝ)) u =
      if f u ∈ A then 1 else 0 := by
    by_cases hu : f u ∈ A
    · rw [if_pos hu]
      exact Set.indicator_of_mem (show u ∈ f ⁻¹' A from hu) _
    · rw [if_neg hu]
      exact Set.indicator_of_notMem (show u ∉ f ⁻¹' A from hu) _
  rw [hi, hi]
  by_cases he : limitCount B u = coupledCount B N u
  · simp [he]
  · have hbnd := hne he
    by_cases hL : limitCount B u ∈ A <;> by_cases hN : coupledCount B N u ∈ A <;>
      simp [hL, hN, hbnd, abs_nonneg]

private theorem coupledCount_pgf_tendsto {B : Set ℝ} {R : ℕ}
    (hb : B ⊆ box R) (hB : MeasurableSet B) (z : ℂ) :
    Tendsto (fun n => ∫ u, z ^ coupledCount B n u) atTop (𝓝 (localFredholm B (z - 1))) := by
  have eqn (n : ℕ) : (∫ u, z ^ coupledCount B n u) = ∫ x, z ^ windowCount B x ∂finiteLaw n := by
    have hid : IdentDistrib (coupledCount B n) (windowCount B) volume (finiteLaw n) :=
      ⟨(measurable_coupledCount B n).aemeasurable, (measurable_windowCount hB).aemeasurable,
        coupledCount_law hB n⟩
    exact (hid.comp (measurable_of_countable (fun k : ℕ => z ^ k))).integral_eq
  simp_rw [eqn]
  exact count_pgf_tendsto hb hB z

theorem limitCount_power_integrable {B : Set ℝ} {R : ℕ}
    (hb : B ⊆ box R) (hB : MeasurableSet B) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun u => r ^ limitCount B u) volume := by
  let f (n : ℕ) (u : I) : ℝ := r ^ coupledCount B n u
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hm (n : ℕ) : Measurable (f n) :=
    (measurable_of_countable (fun k : ℕ => r ^ k)).comp (measurable_coupledCount B n)
  have hi (n : ℕ) : Integrable (f n) volume := by
    apply (integrable_const (r ^ n)).mono' (hm n).aestronglyMeasurable
    refine Eventually.of_forall fun u => ?_
    change ‖r ^ coupledCount B n u‖ ≤ r ^ n
    rw [Real.norm_of_nonneg (pow_nonneg hr0 _)]
    exact pow_le_pow_right₀ hr ((coupledCount_le B n u n).2 (cdf_full B n u))
  have hlim := (Complex.continuous_re.tendsto _).comp (coupledCount_pgf_tendsto hb hB (r : ℂ))
  have he (n : ℕ) : (∫ u, (r : ℂ) ^ coupledCount B n u).re = ∫ u, f n u := by
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal]
    rfl
  have hreal : Tendsto (fun n => ∫ u, f n u) atTop
      (𝓝 (localFredholm B ((r : ℂ) - 1)).re) := by
    simpa only [Function.comp_def, he] using hlim
  let g (n : ℕ) (u : I) := ENNReal.ofReal (f n u)
  have hconv : Tendsto (fun n => ∫⁻ u, g n u) atTop
      (𝓝 (∫⁻ u, ENNReal.ofReal (r ^ limitCount B u))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n => (hm n).ennreal_ofReal.aemeasurable
    · exact Eventually.of_forall fun u _ _ h =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hr (coupledCount_mono hB u h))
    · filter_upwards [coupledCount_stabilizes hb hB] with u hu
      apply tendsto_const_nhds.congr'
      filter_upwards [hu] with n hn
      simp only [g, f, hn]
  have heq (n : ℕ) : (∫⁻ u, g n u) = ENNReal.ofReal (∫ u, f n u) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n)
      (Eventually.of_forall fun u => pow_nonneg hr0 (coupledCount B n u))).symm
  simp_rw [heq] at hconv
  have hmass := tendsto_nhds_unique hconv ((ENNReal.continuous_ofReal.tendsto _).comp hreal)
  refine ⟨((measurable_of_countable (fun k : ℕ => r ^ k)).comp
    (measurable_limitCount B)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (pow_nonneg hr0 _)]
  rw [hmass]
  exact ENNReal.ofReal_lt_top

theorem limitCount_pgf {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B)
    (z : ℂ) : (∫ u, z ^ limitCount B u) = localFredholm B (z - 1) := by
  let r := max 1 ‖z‖
  have hr : 1 ≤ r := le_max_left _ _
  have conv : Tendsto (fun n => ∫ u, z ^ coupledCount B n u) atTop
      (𝓝 (∫ u, z ^ limitCount B u)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => r ^ limitCount B u)
    · intro n
      exact ((measurable_of_countable (fun k : ℕ => z ^ k)).comp
        (measurable_coupledCount B n)).aestronglyMeasurable
    · exact limitCount_power_integrable hb hB hr
    · intro n
      filter_upwards [coupledCount_stabilizes hb hB] with u hu
      obtain ⟨j,hj,heq⟩ := ((eventually_ge_atTop n).and hu).exists
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ r from le_max_right _ _) _).trans
        (pow_le_pow_right₀ hr ((coupledCount_mono hB u hj).trans_eq heq))
    · filter_upwards [coupledCount_stabilizes hb hB] with u hu
      apply tendsto_const_nhds.congr'
      filter_upwards [hu] with n hn
      rw [hn]
  exact tendsto_nhds_unique conv (coupledCount_pgf_tendsto hb hB z)

end RiemannResearch.RH.Pareto.SparseMellin
