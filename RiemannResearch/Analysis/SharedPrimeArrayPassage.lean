import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Joint diagonal limit and minimum of the shared prime-array observations

The laws here push one uniform zeta occurrence through all three maps. The
compact-uniform orbit marginal is the reference law from PrimePhaseDirectedPassage.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate
open scoped Classical in
private def samplePMF {E : Type*} (T : ℝ) (f : ℂ → E) : PMF E :=
  if _h : Nonempty (Copies T) then
    (PMF.uniformOfFintype (Copies T)).map (fun c => f c.1.1)
  else PMF.pure (f (1/2))

/-- Push forward the uniform measure on the actual zero occurrences. The empty
cutoff uses the centered dummy label, as in the orbit law. -/
def sampleLaw {E : Type*} [MeasurableSpace E] (T : ℝ) (f : ℂ → E) : ProbabilityMeasure E :=
  ⟨(samplePMF T f).toMeasure,inferInstance⟩

/-- Applying a measurable observation to the occurrence law commutes with sampling. -/
theorem sampleLaw_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (T : ℝ) (f : ℂ → E) (g : E → F) (hg : Measurable g) :
    (sampleLaw T f).map hg.aemeasurable = sampleLaw T (g ∘ f) := by
  classical
  apply Subtype.ext
  change Measure.map g (samplePMF T f).toMeasure = (samplePMF T (g ∘ f)).toMeasure
  rw [PMF.toMeasure_map g _ hg]
  unfold samplePMF
  split <;> simp only [PMF.map_comp, PMF.pure_map,Function.comp_def]

/-- At a populated cutoff, a real measurable test integrates to its ordinary
average over the finite set of analytic zero copies. -/
theorem integral_sampleLaw_of_measurable {E : Type*} [MeasurableSpace E] (T : ℝ) (hN : 0 < Ncount 0 T) (f : ℂ → E) (g : E → ℝ)
    (hg : Measurable g) :
    ∫ x, g x ∂(sampleLaw T f) = (∑ c : Copies T, g (f c.1.1)) / (Ncount 0 T : ℝ) := by
  classical
  let : MeasurableSpace (Copies T) := ⊤
  have : DiscreteMeasurableSpace (Copies T) := ⟨fun _ => trivial⟩
  have hne := Fintype.card_pos_iff.mp ((card_copies T).symm ▸ hN)
  let := hne
  let p := PMF.uniformOfFintype (Copies T)
  let obs := fun c : Copies T => f c.1.1
  have ho : Measurable obs := Measurable.of_discrete
  have he : (sampleLaw T f : Measure E) = p.toMeasure.map obs := by
    change (samplePMF T f).toMeasure = _
    rw [samplePMF,dif_pos hne]
    exact (PMF.toMeasure_map obs p ho).symm
  rw [he,integral_map ho.aemeasurable hg.aestronglyMeasurable,PMF.integral_eq_sum]
  simp only [p,obs,PMF.uniformOfFintype_apply,card_copies,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,← Finset.mul_sum,div_eq_inv_mul]

/-- Continuous tests in the original cumulative weak-law comparison. -/
theorem integral_sampleLaw {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (T : ℝ) (hN : 0 < Ncount 0 T) (f : ℂ → E) (g : E → ℝ)
    (hg : Continuous g) :
    ∫ x, g x ∂(sampleLaw T f) = (∑ c : Copies T, g (f c.1.1)) / (Ncount 0 T : ℝ) :=
  integral_sampleLaw_of_measurable T hN f g hg.measurable

/-- Exact probability of any measurable observation event in a populated prefix. -/
theorem sampleLaw_event {E : Type*} [MeasurableSpace E] (T : ℝ) (hN : 0<Ncount 0 T)
    (f : ℂ → E) (D : Set E) (hD : MeasurableSet D) :
    (sampleLaw T f : Measure E).real D =
      (∑ c : Copies T, D.indicator (fun _ => (1:ℝ)) (f c.1.1)) / (Ncount 0 T:ℝ) := by
  rw [← setIntegral_one_eq_measureReal,← integral_indicator hD]
  exact integral_sampleLaw_of_measurable T hN f _ (measurable_const.indicator hD)

private theorem diagonal_continuous {E : Type*} [TopologicalSpace E] :
    Continuous (diagonal (E := E)) := continuous_id.prodMk (continuous_id.prodMk continuous_id)

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

omit [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] in
theorem orbit_sampleLaw (order : RowOrder) (T : ℝ) :
    sampleLaw T (observation K .orbit order T) =
      (jointLaw K (rows T) (mesh T) T order).map measurable_snd.aemeasurable := by
  let obs := fun ρ : ℂ => (primeScalar (rows T) (mesh T) ρ.im,
      restrictedField K (rows T) (mesh T) ρ.im order)
  have he : jointLaw K (rows T) (mesh T) T order = sampleLaw T obs := by
    classical
    apply Subtype.ext
    unfold jointLaw
    by_cases h : Nonempty (Copies T)
    · simp [h,sampleLaw,samplePMF,obs,copyOrdinate]
    · simp [h,sampleLaw,samplePMF,obs,PMF.toMeasure_pure]
  rw [he,sampleLaw_map T obs Prod.snd measurable_snd]
  congr 1
  funext ρ
  exact observation_orbit _ _ _ _

/-- One orbit marginal limit gives a joint law supported on (S,S,S). -/
theorem three_tendsto_diagonal (order : RowOrder) (sheet : ProbabilityMeasure C(K, ℝ))
    (hOrbit : Tendsto (fun T => (jointLaw K (rows T) (mesh T) T order).map
      measurable_snd.aemeasurable) atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (three K order T)) atTop
      (𝓝 (sheet.map diagonal_continuous.measurable.aemeasurable)) := by
  have ho : Tendsto (fun T => sampleLaw T (observation K .orbit order T)) atTop (𝓝 sheet) := by
    simpa only [orbit_sampleLaw] using hOrbit
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ho diagonal_continuous
  simp_rw [sampleLaw_map _ _ _ diagonal_continuous.measurable] at hh
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hM hL
  have hi := tendsto_iff_forall_lipschitz_integral_tendsto.mp hh f hM hL
  obtain ⟨M,hM⟩ := hM
  obtain ⟨L,hL⟩ := hL
  let diag := fun T => diagonal ∘ observation K .orbit order T
  have hdiff : Tendsto (fun T => (∫ x, f x ∂(sampleLaw T (three K order T))) -
      ∫ x, f x ∂(sampleLaw T (diag T))) atTop (𝓝 0) := by
    have hz := (fieldBudget_tendsto.const_mul (L:ℝ)).add (exceptional_fraction.const_mul M)
    simp only [mul_zero,add_zero] at hz
    apply squeeze_zero_norm' _ hz
    filter_upwards [eventually_count_pos,good_field_bound K order,
      Real.tendsto_log_atTop.eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1] with T hN hg hLpos hXpos
    have hX0 : 0 ≤ Real.log (Real.log T) := zero_le_one.trans hXpos
    rw [integral_sampleLaw T hN _ _ hL.continuous,integral_sampleLaw T hN _ _ hL.continuous,
      ← sub_div, ← Finset.sum_sub_distrib,Real.norm_eq_abs,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))]
    have hN0 : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
    apply (div_le_iff₀ hN0).2
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ c : Copies T, ((L:ℝ)*fieldBudget T +
          M*(if markCut T < |c.1.1.re-1/2| then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : |c.1.1.re-1/2| ≤ markCut T
        · rw [if_neg (not_lt.mpr hc), mul_zero,add_zero]
          have h := hg c.1.1 hc
          have hdist : dist (three K order T c.1.1) (diag T c.1.1) ≤ fieldBudget T := by
            simp only [diag,Function.comp_apply,three,diagonal,Prod.dist_eq,max_le_iff,dist_self]
            exact ⟨h _ _,dist_nonneg.trans (h .orbit .orbit),h _ _⟩
          exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
        · rw [if_pos (lt_of_not_ge hc),mul_one]
          apply (hM _ _).trans
          have hb : 0 ≤ fieldBudget T := by unfold fieldBudget; positivity
          linarith [mul_nonneg L.coe_nonneg hb]
      _ = _ := by
        rw [strictTail_eq_realSum,realSum_eq_copies,Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_univ,card_copies,nsmul_eq_mul]
        rw [← Finset.mul_sum]
        field_simp <;> ring
  simpa only [diag,sub_add_cancel, zero_add] using hdiff.add hi

/-- Pointwise minimum on a compact endpoint set. -/
def minimum (s : Triple K) : C(K, ℝ) :=
  ⟨fun z => min (s.1 z) (min (s.2.1 z) (s.2.2 z)),
    s.1.continuous.min (s.2.1.continuous.min s.2.2.continuous)⟩

omit [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] in
private theorem continuous_minimum : Continuous (minimum K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Triple K × K => min (p.1.1 p.2) (min (p.1.2.1 p.2) (p.1.2.2 p.2)))
  fun_prop

theorem minimum_tendsto_sheet (order : RowOrder) (sheet : ProbabilityMeasure C(K, ℝ))
    (hOrbit : Tendsto (fun T => (jointLaw K (rows T) (mesh T) T order).map
      measurable_snd.aemeasurable) atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (minimum K ∘ three K order T)) atTop (𝓝 sheet) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (three_tendsto_diagonal K order sheet hOrbit) (continuous_minimum K)
  simp_rw [sampleLaw_map _ _ _ (continuous_minimum K).measurable] at h
  have he : (minimum K) ∘ diagonal = id := by
    funext f; ext z; simp [minimum,diagonal]
  have hm : (sheet.map diagonal_continuous.measurable.aemeasurable).map
      (continuous_minimum K).measurable.aemeasurable = sheet := by
    apply Subtype.ext
    change Measure.map (minimum K) (Measure.map diagonal (sheet : Measure C(K, ℝ))) = _
    rw [Measure.map_map (continuous_minimum K).measurable diagonal_continuous.measurable,
      he,Measure.map_id]
    rfl
  rwa [hm] at h

/-- Read one of the three fields on the shared sample. This projection does not
change the sampled zero occurrence. -/
def viewOfTriple (v : View) (x : Triple K) : C(K, ℝ) :=
  match v with
  | .pareto => x.1
  | .orbit => x.2.1
  | .ingham => x.2.2

omit [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] in
theorem continuous_viewOfTriple (v : View) : Continuous (viewOfTriple K v) := by
  cases v with
  | pareto => exact continuous_fst
  | orbit => exact continuous_fst.comp continuous_snd
  | ingham => exact continuous_snd.comp continuous_snd

/-- Joint convergence to the diagonal law recovers the three actual marginals,
including the reflected and signed laws, without a separate identification for either. -/
theorem view_tendsto_of_diagonal (order : RowOrder) (sheet : ProbabilityMeasure C(K, ℝ))
    (h : Tendsto (fun T => sampleLaw T (three K order T)) atTop
      (𝓝 (sheet.map (f := diagonal) diagonal_continuous.measurable.aemeasurable)))
    (v : View) :
    Tendsto (fun T => sampleLaw T (observation K v order T)) atTop (𝓝 sheet) := by
  have hc := continuous_viewOfTriple K v
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hc
  simp_rw [sampleLaw_map _ _ _ hc.measurable] at ht
  have he (T : ℝ) : (viewOfTriple K v) ∘ (three K order T) = observation K v order T := by
    cases v <;> rfl
  simp_rw [he] at ht
  have hi : (viewOfTriple K v) ∘ diagonal = id := by cases v <;> rfl
  have hm : (sheet.map (f := diagonal) diagonal_continuous.measurable.aemeasurable).map
      hc.measurable.aemeasurable = sheet := by
    apply Subtype.ext
    change Measure.map (viewOfTriple K v) (Measure.map diagonal (sheet : Measure C(K, ℝ))) = _
    rw [Measure.map_map hc.measurable diagonal_continuous.measurable, hi, Measure.map_id]
    rfl
  rwa [hm] at ht

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
