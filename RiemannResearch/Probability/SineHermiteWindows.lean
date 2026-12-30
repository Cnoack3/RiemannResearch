import RiemannResearch.Analysis.GUEHermiteOrdinaryVoid
import RiemannResearch.Analysis.SineVoidInterval
import RiemannResearch.Probability.SineJanossyPrefix
import RiemannResearch.Probability.ContinuousProjectionFredholm

/-!
# Finite projections approximating the sine void law on a common box

We translate the entire box into the positive half-line, apply the proved
Hermite bulk limit there and restore the original coordinates. One sequence
of probability measures handles every Borel subwindow. This uses the
finite projection construction of Hough, Krishnapur, Peres and Virág
(https://doi.org/10.1214/154957806000000078, Section 2).
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace RiemannResearch.Probability.OrderedPalm.Janossy
open RiemannResearch.Analysis.DysonFourPoint
open RiemannResearch.Analysis.PrimeCountingWindow
open RiemannResearch.Analysis.GUEHermite.PalmGap (feature bulkKernel bulkLimitOn_hermite)
open RiemannResearch.Analysis.GUEHermite.Ordinary
  (tupleDet tuple_norm_le tuple_continuous eventual_diag complex_kernel det_ofReal
    feature_memLp orthonormal_integrals)
open ProbabilityTheory.ContinuousProjectionDPP

private def hermiteLaw (n : ℕ) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨law volume (fun i x => (feature n i x : ℂ)),
    isProbabilityMeasure_law_of_orthonormal _
      (fun i => feature_memLp ((Nat.zero_le i.val).trans_lt i.isLt) i)
      (fun i => orthonormal_integrals ((Nat.zero_le i.val).trans_lt i.isLt) i)⟩

private def region (U : Window) (k : ℕ) : Set (Fin k → ℝ) :=
  univ.pi fun _ => U.carrier

private def coeff (n : ℕ) (U : Window) (k : ℕ) : ℝ :=
  (∫ x in region U k, tupleDet (bulkKernel n) x) / (k.factorial : ℝ)

private theorem hermite_void (n : ℕ) (U : Window) :
    (hermiteLaw n : Measure (Fin n → ℝ)).real (univ.pi fun _ => U.carrierᶜ) =
      ∑' k : ℕ, (-1:ℝ)^k * coeff n U k := by
  classical
  let E : Set (Fin n → ℝ) := univ.pi fun _ => U.carrierᶜ
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun _ => U.measurable.compl
  have hp (x : Fin n → ℝ) : (0:ℂ) ^ windowCount U.carrier x =
      Complex.ofReal (E.indicator (1 : (Fin n → ℝ) → ℝ) x) := by
    have hz : windowCount U.carrier x = 0 ↔ x ∈ E := by
      simp [windowCount, Finset.filter_eq_empty_iff, E]
    by_cases h : x ∈ E
    · simp [h, hz.mpr h]
    · simp [h, zero_pow (mt hz.mp h)]
  have he := windowCount_generating_fredholm
    (fun (i : Fin n) (x : ℝ) => (feature n i x : ℂ))
    (fun i => feature_memLp ((Nat.zero_le i.val).trans_lt i.isLt) i)
    (fun i => orthonormal_integrals ((Nat.zero_le i.val).trans_lt i.isLt) i)
    U.measurable (0 : ℂ)
  simp_rw [hp] at he
  have hi := integral_ofReal (𝕜 := ℂ) (μ := (hermiteLaw n : Measure (Fin n → ℝ)))
    (f := E.indicator (1 : (Fin n → ℝ) → ℝ))
  have hval := hi.symm.trans he
  rw [integral_indicator_one hE, zero_sub] at hval
  apply Complex.ofReal_injective
  refine hval.trans ?_
  rw [Complex.ofReal_tsum]
  unfold finiteKernelFredholmSeries
  apply tsum_congr
  intro k
  simp_rw [complex_kernel, det_ofReal]
  have hi := integral_ofReal (𝕜 := ℂ)
    (μ := Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict U.carrier))
    (f := fun x : Fin k → ℝ => tupleDet (bulkKernel n) x)
  have hm := congrArg (fun z : ℂ => (-1 : ℂ)^k * (z / (k.factorial : ℂ))) hi
  have hpi : (volume : Measure (Fin k → ℝ)).restrict (region U k) =
      Measure.pi (fun _ : Fin k => volume.restrict U.carrier) := by
    rw [volume_pi,region,Measure.restrict_pi_pi]
  simp only [coeff, hpi, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast] at hm ⊢
  convert! hm using 6

private theorem region_vol (U : Window) (k : ℕ) :
    volume (region U k) = volume U.carrier ^ k := by
  simp [region, volume_pi, Measure.pi_pi]

private theorem region_finite (U : Window) (k : ℕ) : volume (region U k) ≠ ⊤ := by
  obtain ⟨a,b,h⟩ := U.bounded
  rw [region_vol]
  exact ENNReal.pow_ne_top ((measure_mono h).trans_lt (measure_Icc_lt_top (μ := volume))).ne

private theorem coeff_bound {n : ℕ} {U : Window}
    (hd : ∀ t ∈ U.carrier, bulkKernel n t t ≤ 2) (k : ℕ) :
    ‖coeff n U k‖ ≤ (Real.exp 1 * U.length)^k / (k.factorial : ℝ) := by
  let _ : IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict (region U k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (region_finite U k)⟩
  have hb : ∀ᵐ x ∂(volume.restrict (region U k)),
      ‖tupleDet (bulkKernel n) x‖ ≤ (Real.exp 1)^k := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (show MeasurableSet (region U k) from MeasurableSet.univ_pi fun _ => U.measurable)] with x hx
    exact tuple_norm_le n k x fun i => hd (x i) (hx i (mem_univ i))
  have hi := norm_integral_le_of_norm_le_const hb
  have hv : volume.real (region U k) = U.length ^ k := by
    rw [Measure.real, region_vol, ENNReal.toReal_pow]; rfl
  rw [measureReal_restrict_apply_univ, hv] at hi
  unfold coeff
  rw [norm_div, Real.norm_natCast, mul_pow]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

private theorem coeff_tendsto {s : ℝ} {U : Window} (hu : U.carrier ⊆ Icc 0 s) (k : ℕ) :
    Tendsto (fun n => coeff n U k) atTop
      (𝓝 ((∫ x in region U k, (stationarySineGram x).det) / (k.factorial : ℝ))) := by
  have h := bulkLimitOn_hermite s
  have hm : MeasurableSet (region U k) := MeasurableSet.univ_pi fun _ => U.measurable
  unfold coeff
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Fin k → ℝ => (Real.exp 1)^k)
  · exact Eventually.of_forall fun n => (tuple_continuous n k).aestronglyMeasurable
  · filter_upwards [eventual_diag h] with n hn
    filter_upwards [ae_restrict_mem (μ := volume) hm] with x hx
    exact tuple_norm_le n k x fun i => hn (x i) (hu (hx i (mem_univ i)))
  · exact integrableOn_const (region_finite U k)
  · filter_upwards [ae_restrict_mem (μ := volume) hm] with x hx
    have ht : Tendsto (fun n => Matrix.of (fun i j => bulkKernel n (x i) (x j))) atTop
        (𝓝 (Matrix.of fun i j => Real.sinc (Real.pi * (x i - x j)))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      exact h.tendsto_at (x := (x i, x j))
        ⟨hu (hx i (mem_univ i)), hu (hx j (mem_univ j))⟩
    exact (continuous_id.matrix_det.tendsto _).comp ht

private theorem hermite_limit {s : ℝ} {U : Window} (hu : U.carrier ⊆ Icc 0 s) :
    Tendsto (fun n => (hermiteLaw n : Measure (Fin n → ℝ)).real
      (univ.pi fun _ => U.carrierᶜ)) atTop (𝓝 (windowSeries U.uniform U.length)) := by
  simp_rw [hermite_void]
  rw [windowSeries_eq_integral]
  apply tendsto_tsum_of_dominated_convergence
    (Real.summable_pow_div_factorial (Real.exp 1 * U.length))
  · intro k
    exact (coeff_tendsto hu k).const_mul ((-1 : ℝ)^k)
  · filter_upwards [eventual_diag (bulkLimitOn_hermite s)] with n hn
    intro k
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      using coeff_bound (U := U) (fun t ht => hn t (hu ht)) k

private def shifted (a : ℝ) (U : Window) : Window :=
  ⟨(fun t : ℝ => a + t) ⁻¹' U.carrier,
    U.measurable.preimage (measurable_const.add measurable_id), by
    obtain ⟨l,u,h⟩ := U.bounded
    refine ⟨l-a,u-a,fun t ht => ?_⟩
    obtain ⟨hl,hu⟩ := h (show a + t ∈ U.carrier from ht)
    exact ⟨by linarith, by linarith⟩⟩

private theorem translated_series (a : ℝ) (U : Window) :
    windowSeries (shifted a U).uniform (shifted a U).length = windowSeries U.uniform U.length := by
  rw [windowSeries_eq_integral, windowSeries_eq_integral]
  apply tsum_congr
  intro k
  have hv : (∫ x in region U k, (stationarySineGram x).det) =
      ∫ x in region (shifted a U) k, (stationarySineGram x).det := by
    rw [← integral_indicator (show MeasurableSet (region U k) from
          MeasurableSet.univ_pi fun _ => U.measurable),
      ← integral_indicator (show MeasurableSet (region (shifted a U) k) from
          MeasurableSet.univ_pi fun _ => (shifted a U).measurable),
      ← integral_add_left_eq_self _ (fun _ : Fin k => a)]
    apply integral_congr_ae
    filter_upwards with x
    have hm : (fun _ : Fin k => a) + x ∈ region U k ↔ x ∈ region (shifted a U) k := Iff.rfl
    have hg : stationarySineGram ((fun _ : Fin k => a) + x) = stationarySineGram x := by
      ext i j
      simp [stationarySineGram]
    by_cases hy : x ∈ region (shifted a U) k
    · rw [Set.indicator_of_mem (hm.mpr hy), Set.indicator_of_mem hy, hg]
    · rw [Set.indicator_of_notMem (mt hm.mp hy), Set.indicator_of_notMem hy]
  unfold region at hv
  rw [hv]

/-- The same probability measures approximate all void tests in a fixed box. -/
theorem exists_void_approximation (W : Window) :
    ∃ P : ℕ → ProbabilityMeasure PointSet, ∀ U : Window, U.carrier ⊆ W.carrier →
      Tendsto (fun n => (P n : Measure PointSet).real (PointSet.avoids U.carrier))
        atTop (𝓝 (windowSeries U.uniform U.length)) := by
  classical
  obtain ⟨a,b,hw⟩ := W.bounded
  let S₀ :=
    (Classical.choice (nonempty_of_isProbabilityMeasure (positionLaw : Measure Config))).pointSet
  let f (n : ℕ) (x : Fin n → ℝ) := placed W S₀ (fun i => a + x i)
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_placed W S₀ n).comp (measurable_pi_lambda _ fun i =>
      measurable_const.add (measurable_pi_apply i))
  refine ⟨fun n => (hermiteLaw n).map (hf n).aemeasurable, fun U hu => ?_⟩
  have he (n : ℕ) : f n ⁻¹' PointSet.avoids U.carrier =
      univ.pi (fun _ : Fin n => (shifted a U).carrierᶜ) := by
    ext x
    change Disjoint ((range (fun i => a + x i) ∩ W.carrier) ∪ (S₀.points \ W.carrier))
      U.carrier ↔ _
    have hd : Disjoint (S₀.points \ W.carrier) U.carrier :=
      Set.disjoint_left.2 fun _ ht ht' => ht.2 (hu ht')
    simp only [disjoint_union_left, hd, and_true]
    simp only [Set.disjoint_left, Set.mem_inter_iff, Set.mem_range, Set.mem_univ_pi,
      Set.mem_compl_iff, shifted, Set.mem_preimage]
    grind
  have hsub : (shifted a U).carrier ⊆ Icc 0 (b-a) := by
    intro t ht
    obtain ⟨hl,hr⟩ := hw (hu (show a + t ∈ U.carrier from ht))
    exact ⟨by linarith, by linarith⟩
  change Tendsto (fun n => ((hermiteLaw n : Measure (Fin n → ℝ)).map (f n)).real
    (PointSet.avoids U.carrier)) _ _
  simp_rw [map_measureReal_apply (hf _) (measurableSet_avoids U), he]
  rw [← translated_series a U]
  exact hermite_limit hsub

end RiemannResearch.Probability.OrderedPalm.Janossy
