/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparsePrimeCellPerturbation
import RiemannResearch.Analysis.SharedPrimeArrayDyadic

/-! # Four-cell perturbations in a moving half-open height window

The zero samples lie in `(U, 2U]` and every prime array is calibrated once at
the upper height. The probability of perturbing the compact fields and the
transfer of a given dyadic weak limit have the same density input as for
cumulative sampling. This makes no inference about a fixed low-lying atom
in a moving window.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate DyadicZeroWasserstein MontgomeryLocalMass

private theorem twice_tendsto : Tendsto (fun U : ℝ => 2*U) atTop atTop :=
  tendsto_id.const_mul_atTop (by norm_num)

def dyadicSpikeExterior (U : ℝ) : ℝ :=
  massSum U (fun ρ => if spikeMarkCut (2*U) < |ρ.re-1/2| then 1 else 0) / mass U

theorem dyadic_spike_exterior_of_tight (htight : ScaledHorizontalTight) :
    Tendsto dyadicSpikeExterior atTop (𝓝 0) := by
  obtain ⟨A, hA, htransfer⟩ := eventually_dyadic_nonneg_transfer
  have ht := ((spike_exceptional_fraction_of_tight htight).comp twice_tendsto).const_mul A
  simp only [mul_zero, Function.comp_def] at ht
  apply squeeze_zero' (Eventually.of_forall fun U => by
    unfold dyadicSpikeExterior massSum mass
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro c _
    change 0 ≤ (if spikeMarkCut (2*U) < |c.1.val.re-1/2| then (1:ℝ) else 0)
    split_ifs <;> norm_num) _ ht
  filter_upwards [htransfer] with U hm
  simpa only [dyadicSpikeExterior, strictTail_eq_realSum] using
    hm (fun ρ => if spikeMarkCut (2*U) < |ρ.re-1/2| then 1 else 0) (fun _ => by split_ifs <;> norm_num)

theorem dyadic_spike_exterior_tendsto {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope) :
    Tendsto dyadicSpikeExterior atTop (𝓝 0) :=
  dyadic_spike_exterior_of_tight (scaledHorizontalTight_of_density hslope hs)

theorem dyadic_modified_discrepancy_vanishes_of_tight (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) (ht : ScaledHorizontalTight) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun U => massSum U (fun ρ => if ε < dist (modifiedThree K order (2*U) ρ)
      (three K order (2*U) ρ) then 1 else 0) / mass U) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun U => by
    unfold massSum mass
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro c _
    change 0 ≤ (if ε < dist (modifiedThree K order (2*U) c.1.val)
      (three K order (2*U) c.1.val) then (1:ℝ) else 0)
    split_ifs <;> norm_num)
    _ (dyadic_spike_exterior_of_tight ht)
  filter_upwards [twice_tendsto.eventually (good_modifiedObservation_bound K order),
    twice_tendsto.eventually (spikeBudget_tendsto.eventually_le_const hε)] with U hg hB
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro c _
  change (if ε < dist (modifiedThree K order (2*U) c.1.val) (three K order (2*U) c.1.val)
    then (1:ℝ) else 0) ≤ (if spikeMarkCut (2*U) < |c.1.val.re-1/2| then 1 else 0)
  by_cases hc : |c.1.val.re-1/2| ≤ spikeMarkCut (2*U)
  · have hdist : dist (modifiedThree K order (2*U) c.1.val) (three K order (2*U) c.1.val) ≤ ε := by
      simp only [modifiedThree, three, Prod.dist_eq, max_le_iff]
      exact ⟨(hg _ hc .pareto).trans hB, (hg _ hc .orbit).trans hB, (hg _ hc .ingham).trans hB⟩
    simp only [if_neg (not_lt.mpr hdist), if_neg (not_lt.mpr hc), le_refl]
  · rw [if_pos (lt_of_not_ge hc)]
    split_ifs <;> norm_num

theorem dyadic_modified_discrepancy_vanishes (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun U => massSum U (fun ρ => if ε < dist (modifiedThree K order (2*U) ρ)
      (three K order (2*U) ρ) then 1 else 0) / mass U) atTop (𝓝 0) :=
  dyadic_modified_discrepancy_vanishes_of_tight K order
    (scaledHorizontalTight_of_density hslope hs) hε

open scoped Classical in
private def windowPMF {E : Type*} (U : ℝ) (f : ℂ → E) : PMF E :=
  if _h : Nonempty (Occ U) then
    (PMF.uniformOfFintype (Occ U)).map (fun c => f c.1.val)
  else PMF.pure (f (1/2))

/-- Uniform pushforward of the actual dyadic occurrence labels, including
analytic multiplicity. The centered fallback is used only at empty cutoffs. -/
def windowLaw {E : Type*} [MeasurableSpace E] (U : ℝ) (f : ℂ → E) : ProbabilityMeasure E :=
  ⟨(windowPMF U f).toMeasure, inferInstance⟩

theorem integral_windowLaw_of_measurable {E : Type*} [MeasurableSpace E] (U : ℝ) (hN : 0 < Ncount U (2*U)) (f : ℂ → E) (g : E → ℝ) (hg : Measurable g) :
    ∫ z, g z ∂(windowLaw U f) = massSum U (fun ρ => g (f ρ)) / mass U := by
  classical
  let : MeasurableSpace (Occ U) := ⊤
  have : DiscreteMeasurableSpace (Occ U) := ⟨fun _ => trivial⟩
  have hc : Fintype.card (Occ U) = Ncount U (2*U) := card_windowCopies _ _
  have hne := Fintype.card_pos_iff.mp (hc.symm ▸ hN)
  let := hne
  let p := PMF.uniformOfFintype (Occ U)
  let obs := fun c : Occ U => f c.1.val
  have ho : Measurable obs := Measurable.of_discrete
  have he : (windowLaw U f : Measure E) = p.toMeasure.map obs := by
    change (windowPMF U f).toMeasure = _
    rw [windowPMF, dif_pos hne]
    exact (PMF.toMeasure_map obs p ho).symm
  rw [he, integral_map ho.aemeasurable hg.aestronglyMeasurable, PMF.integral_eq_sum]
  simp only [p, obs, PMF.uniformOfFintype_apply, hc, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul, massSum, mass]

/-- Continuous tests in the original moving-window comparison. -/
theorem integral_windowLaw {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (U : ℝ) (hN : 0 < Ncount U (2*U)) (f : ℂ → E) (g : E → ℝ) (hg : Continuous g) :
    ∫ z, g z ∂(windowLaw U f) = massSum U (fun ρ => g (f ρ)) / mass U :=
  integral_windowLaw_of_measurable U hN f g hg.measurable

/-- Exact probability of any measurable observation event in a populated window. -/
theorem windowLaw_event {E : Type*} [MeasurableSpace E] (U : ℝ) (hN : 0 < Ncount U (2*U))
    (f : ℂ → E) (D : Set E) (hD : MeasurableSet D) :
    (windowLaw U f : Measure E).real D =
      massSum U (fun z => D.indicator (fun _ => (1:ℝ)) (f z)) / mass U := by
  rw [← setIntegral_one_eq_measureReal,← integral_indicator hD]
  exact integral_windowLaw_of_measurable U hN f _ (measurable_const.indicator hD)

theorem eventually_window_populated : ∀ᶠ U : ℝ in atTop, 0 < Ncount U (2*U) := by
  obtain ⟨c, _, hc, _, hmass⟩ := dyadic_mass_bounds
  filter_upwards [hmass, eventually_gt_atTop (1:ℝ)] with U hb hU
  have hL := Real.log_pos hU
  have hm : 0 < mass U := lt_of_lt_of_le (by positivity) hb.1
  exact Nat.cast_pos.mp hm

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- Restricting the sampled heights to the moving window preserves the
perturbation comparison. Its own reference joint limit still has to be given. -/
theorem dyadic_modified_three_tendsto_of_tight (order : RowOrder) (ht : ScaledHorizontalTight)
    (μ : ProbabilityMeasure (Triple K))
    (hbase : Tendsto (fun U => windowLaw U (three K order (2*U))) atTop (𝓝 μ)) :
    Tendsto (fun U => windowLaw U (modifiedThree K order (2*U))) atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hM hL
  have hi := tendsto_iff_forall_lipschitz_integral_tendsto.mp hbase f hM hL
  obtain ⟨M,hM⟩ := hM
  obtain ⟨L,hL⟩ := hL
  have hd : Tendsto (fun U => (∫ z, f z ∂(windowLaw U (modifiedThree K order (2*U)))) -
      ∫ z, f z ∂(windowLaw U (three K order (2*U)))) atTop (𝓝 0) := by
    have hz := ((spikeBudget_tendsto.comp twice_tendsto).const_mul (L:ℝ)).add
      ((dyadic_spike_exterior_of_tight ht).const_mul M)
    simp only [mul_zero, add_zero, Function.comp_def] at hz
    apply squeeze_zero_norm' _ hz
    filter_upwards [eventually_window_populated, twice_tendsto.eventually
      (good_modifiedObservation_bound K order)] with U hN hg
    have hmass : 0 < mass U := Nat.cast_pos.mpr hN
    rw [integral_windowLaw U hN _ _ hL.continuous, integral_windowLaw U hN _ _ hL.continuous,
      ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hmass]
    unfold massSum
    rw [← Finset.sum_sub_distrib]
    apply (div_le_iff₀ hmass).mpr
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ c : Occ U, ((L:ℝ)*spikeBudget (2*U) +
          M * (if spikeMarkCut (2*U) < |c.1.val.re-1/2| then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : |c.1.val.re-1/2| ≤ spikeMarkCut (2*U)
        · rw [if_neg (not_lt.mpr hc), mul_zero, add_zero]
          have ht : dist (modifiedThree K order (2*U) c.1.val) (three K order (2*U) c.1.val) ≤
              spikeBudget (2*U) := by
            simp only [modifiedThree, three, Prod.dist_eq, max_le_iff]
            exact ⟨hg _ hc .pareto, hg _ hc .orbit, hg _ hc .ingham⟩
          exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ht L.coe_nonneg)
        · rw [if_pos (lt_of_not_ge hc), mul_one]
          apply (hM _ _).trans
          have hb : 0 ≤ spikeBudget (2*U) := by unfold spikeBudget; positivity
          linarith [mul_nonneg L.coe_nonneg hb]
      _ = _ := by
        unfold dyadicSpikeExterior massSum
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [show Fintype.card (Occ U) = Ncount U (2*U) from card_windowCopies _ _]
        change (mass U * _ + _) = _
        field_simp [hmass.ne'] <;> ring
  simpa only [sub_add_cancel, zero_add] using hd.add hi

/-- Density-based specialization for the frozen array in the moving window. -/
theorem dyadic_modified_three_tendsto_of_base (order : RowOrder) {slope : ℝ} (hslope : 0 < slope) (hs : UniformSelbergDensity slope)
    (μ : ProbabilityMeasure (Triple K))
    (hbase : Tendsto (fun U => windowLaw U (three K order (2*U))) atTop (𝓝 μ)) :
    Tendsto (fun U => windowLaw U (modifiedThree K order (2*U))) atTop (𝓝 μ) :=
  dyadic_modified_three_tendsto_of_tight K order (scaledHorizontalTight_of_density hslope hs) μ hbase

/-- The exponential tail transfers to the half-open window, with log-height
frozen at its upper endpoint. The probability denominator is N(2U)-N(U). -/
theorem dyadic_scaledHorizontalTail_exponential {a : ℝ} (hd : UniformSelbergDensity a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ U : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
      DyadicZeroWasserstein.massSum U (fun ρ =>
        if u < Real.log (2*U) * |ρ.re-1/2| then 1 else 0) / DyadicZeroWasserstein.mass U ≤
        C * Real.exp (-(a*u)) := by
  obtain ⟨A,hA,htransfer⟩ := eventually_dyadic_nonneg_transfer
  obtain ⟨B,hB,hscale⟩ := scaledHorizontalTail_exponential hd
  have h2 : Tendsto (fun U : ℝ => 2*U) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨A*B,mul_nonneg hA.le hB,?_⟩
  filter_upwards [htransfer,h2.eventually hscale,h2.eventually_gt_atTop 1] with U ht hS hU u hu
  let f := fun ρ : ℂ => if u < Real.log (2*U) * |ρ.re-1/2| then (1:ℝ) else 0
  have he : realSum (2*U) f / (Ncount 0 (2*U) : ℝ) = scaledHorizontalTail (2*U) u := by
    rw [scaledHorizontalTail_eq_copies hU, realSum_eq_copies]
  have hg := ht f (fun _ => by dsimp [f]; split_ifs <;> norm_num)
  rw [he] at hg
  exact hg.trans ((mul_le_mul_of_nonneg_left (hS u hu) hA.le).trans_eq (mul_assoc _ _ _).symm)

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
