import RiemannResearch.RH.ParetoMarkedWindow
import RiemannResearch.RH.ParetoCenteredPhase

/-! # A probability bound for the worst centered mark in a moving window

A center belongs to the exceptional set if some occurrence in its unfolded
window has a squared centered Pareto error at least ε². The bound below
uses Markov's inequality; no independence between nearby zeros enters.
-/

noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped BigOperators ENNReal
namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis ActualZeroOrdinate

def centeredMarkException (H D R ε : ℝ) : Set ℝ :=
  {U | ∃ i : Copies H, |D*(copyOrdinate H i - U)| ≤ R ∧
    ε^2 ≤ centeredRootCost H i U}

private theorem windowRadial_nonneg (H w U : ℝ) : 0 ≤ actualMarkedWindow H w U := by
  apply Finset.sum_nonneg
  intro i _
  exact Set.indicator_nonneg (fun _ _ => ReflectedPareto.radialCost_nonneg _) U

private theorem markException_subset_radial {H D R ε : ℝ} (hD : 0<D)
    (hwidth : 4*(R/D)^2 ≤ ε^2/2) :
    centeredMarkException H D R ε ⊆ {U | ε^2/4 ≤ actualMarkedWindow H (R/D) U} := by
  rintro U ⟨i, hwin, hlarge⟩
  have h := centeredRootCost_le_in_unfolded_window i hD hwin
  have hsep : |copyOrdinate H i - U| ≤ R/D := by
    rw [abs_mul, abs_of_pos hD] at hwin
    exact (le_div_iff₀ hD).mpr (by linarith only [hwin])
  have hmem : U ∈ Icc (copyOrdinate H i - R/D) (copyOrdinate H i + R/D) :=
    ⟨by linarith [(abs_le.mp hsep).2], by linarith [(abs_le.mp hsep).1]⟩
  unfold actualMarkedWindow markedWindowSum
  apply le_trans _ (Finset.single_le_sum (f := fun j : Copies H =>
    (Icc (copyOrdinate H j - R/D) (copyOrdinate H j + R/D)).indicator
      (fun _ : ℝ => ReflectedPareto.radialCost (copyDisplacement H j)) U)
    (fun j _ => Set.indicator_nonneg (fun _ _ => ReflectedPareto.radialCost_nonneg _) U)
    (Finset.mem_univ i))
  rw [Set.indicator_of_mem hmem]
  linarith only [hwidth,hlarge,h]

/-- A uniform-center probability of a large full centered mark is bounded by
four times the mean radial window cost divided by the squared error threshold. -/
theorem centeredMarkException_probability_le {T D R ε : ℝ} (hT : 0<T)
    (hD : 0<D) (he : 0<ε) (hwidth : 4*(R/D)^2 ≤ ε^2/2) :
    ((volume.restrict (Icc T (2*T))).real (centeredMarkException (3*T) D R ε))/T ≤
      (4/ε^2) * ((∫ U in Icc T (2*T), actualMarkedWindow (3*T) (R/D) U) / T) := by
  let μ : Measure ℝ := volume.restrict (Icc T (2*T))
  have hfin : μ univ ≠ ⊤ := by
    rw [show μ univ = volume (Icc T (2*T)) by simp [μ, Measure.restrict_apply_univ]]
    exact measure_Icc_lt_top.ne
  have hi : Integrable (actualMarkedWindow (3*T) (R/D)) μ := by
    apply integrable_finsetSum Finset.univ
    intro i _
    have hc : Integrable (fun _ : ℝ => ReflectedPareto.radialCost (copyDisplacement (3*T) i)) μ :=
      continuous_const.continuousOn.integrableOn_Icc
    exact hc.indicator measurableSet_Icc
  have h0 : 0 ≤ᵐ[μ] actualMarkedWindow (3*T) (R/D) :=
    ae_of_all _ (fun U => windowRadial_nonneg _ _ U)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg h0 hi (ε^2/4)
  have hsub := markException_subset_radial (H := 3*T) hD hwidth
  have hmono := measureReal_mono (μ := μ) hsub
    (measure_ne_top_of_subset (subset_univ _) hfin)
  have hscaled := (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ ε^2/4)).trans hMarkov
  change μ.real _ / T ≤ 4/ε^2 * ((∫ U, actualMarkedWindow (3*T) (R/D) U ∂μ) / T)
  have hscaled' : μ.real (centeredMarkException (3*T) D R ε) ≤
      (∫ U, actualMarkedWindow (3*T) (R/D) U ∂μ)/(ε^2/4) := by
    apply (le_div_iff₀ (by positivity)).2
    simpa only [mul_comm] using hscaled
  calc
    _ ≤ ((∫ U, actualMarkedWindow (3*T) (R/D) U ∂μ)/(ε^2/4))/T :=
      div_le_div_of_nonneg_right hscaled' hT.le
    _ = _ := by field_simp [he.ne',hT.ne'] <;> ring

/-- In particular the uniform probability of any bad centered mark vanishes
for a fixed R and ε, by the O_R((log T)^(-4)) lemma. -/
theorem centeredMarkException_eventual_inverse_log_four {a κ R ε : ℝ}
    (ha : 0<a) (hκ : 0<κ) (hR : 0≤R) (he : 0<ε)
    (hDens : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2 - κ/Real.log T) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ T : ℝ in atTop,
      ((volume.restrict (Icc T (2*T))).real
        (centeredMarkException (3*T) (Real.log T/(2*Real.pi)) R ε))/T ≤
        K / (Real.log T)^4 := by
  obtain ⟨C, hC, hcost⟩ := actualMarkedWindow_mean_inverse_log_four ha hκ hR hDens hclear
  refine ⟨(4/ε^2)*C, by positivity, ?_⟩
  have hscale := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (8*Real.pi*R/ε))
  filter_upwards [hcost,hscale,eventually_gt_atTop (1:ℝ)] with T hm hlog ht
  let D := Real.log T/(2*Real.pi)
  have hD : 0<D := div_pos (Real.log_pos ht) (by positivity)
  have hbound : R / D ≤ ε/4 := by
    apply (div_le_iff₀ hD).2
    change R ≤ ε/4*(Real.log T/(2*Real.pi))
    have hprod := (div_le_iff₀ he).mp hlog
    calc
      R ≤ (Real.log T*ε)/(8*Real.pi) := (le_div_iff₀ (by positivity)).2 (by linarith)
      _ = _ := by ring
  have hwidth : 4*(R/D)^2 ≤ ε^2/2 := by
    have hs := (sq_le_sq₀ (div_nonneg hR hD.le) (by positivity : 0≤ε/4)).2 hbound
    nlinarith only [hs,sq_nonneg ε]
  have prob := centeredMarkException_probability_le (zero_lt_one.trans ht) hD he hwidth
  refine prob.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0≤4/ε^2)).trans_eq ?_)
  ring

end RiemannResearch.RH.Pareto.ReflectedTransport
