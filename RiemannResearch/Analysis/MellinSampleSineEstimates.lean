import RiemannResearch.Analysis.MellinSampleSineCrowd
import RiemannResearch.Analysis.MellinSamplePoles
import RiemannResearch.Analysis.MellinSampleNear
import RiemannResearch.Analysis.MellinSampleSineLabels
import RiemannResearch.Analysis.MellinSampleSineHole
import RiemannResearch.Analysis.MellinSampleSineShift
import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The reference field in the individual sample estimate
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open PoissonWindow MellinSampleOscillation MellinSampleTails
open RiemannResearch.Probability.OrderedPalm

theorem sine_labelled (s : Finset Center) : Labelled (sineField s) := by
  filter_upwards with u
  filter_upwards with T
  filter_upwards [sine_label_sum s] with x hx _ hh
  exact ⟨SineLabel s, sinePosition s x, funext fun v => (hx v).tsum_eq.symm,
    (hx 0).summable, sine_no_hole hh⟩

def SineCrowd (s : Finset Center) : Prop :=
  ∃ B a : ℝ, 0 < B ∧ 0 < a ∧ ∀ K : ℝ, 2 ≤ K →
    (ordinarySine : Measure Config).real {x | K < sinePotential s x 0} ≤
      B * Real.exp (-a * (K * Real.log K))

theorem sine_crowd_estimate (s : Finset Center) : SineCrowd s := by
  obtain ⟨B,a,hb,ha,h⟩ := ordinary_poisson_crowd s
  refine ⟨B,a,hb,ha,?_⟩
  intro K hK
  apply le_trans _ (h K hK)
  have he : ∀ᵐ x ∂(ordinarySine : Measure Config), sinePotential s x 0 =
      ∑' i, ∑ q ∈ s, 1 / (Real.pi * (1 + (pos x i - loc q)^2)) := by
    filter_upwards [sine_label_sum s] with x hx
    let f := fun j : SineLabel s => atom (sinePosition s x j) 0
    have hs : Summable f := (hx 0).summable
    rw [← (hx 0).tsum_eq]
    change (∑' j, f j) = _
    refine ((Equiv.prodComm ℤ ↥s).tsum_eq f).symm.trans (hs.prod_symm.tsum_prod.trans ?_)
    apply tsum_congr
    intro i
    rw [tsum_fintype]
    simp only [f,atom,sinePosition,zero_sub,neg_sq]
    exact Finset.sum_attach s (fun q => 1 / (Real.pi * (1+(pos x i-loc q)^2)))
  apply le_of_eq
  unfold Measure.real
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [he] with x hx
  exact congrArg (fun t : ℝ => K < t) hx

theorem sine_estimates {s : Finset Center} (hs : s.Nonempty)
    {C : ℝ} (hc : 0 ≤ C) (hp : PoleWitness C) (ht : SineCrowd s) :
    fieldEstimates (fun _ => readings sineCloud ordinarySine) s := by
  obtain ⟨B,a,hB,ha,ht⟩ := ht
  obtain ⟨β,hβ,h⟩ := ((sine_labelled s).withWitness hp).oscillation_bound hc
  refine ⟨fun _ => sinePotential s,fun _ => sineHole s, B+602,a,β, ?_⟩
  change (sineField s).Estimates (B+602) a β
  refine ⟨by positivity,ha,hβ,Eventually.of_forall (fun _ =>
    (inferInstance : IsProbabilityMeasure (ordinarySine : Measure Config))),
    sine_measurableCrowd s,fun _ => measurable_sineHole s,?_,?_,sine_shiftLimit s,?_⟩
  · intro K hK
    change limsup (fun _ : ℝ => (ordinarySine : Measure Config).real
      {x | K < sinePotential s x 0}) atTop ≤ _
    rw [limsup_const]
    exact (ht K hK).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · filter_upwards [sineHole_bound hs] with D hD
    change limsup (fun _ : ℝ => (ordinarySine : Measure Config).real (sineHole s D)) atTop ≤ _
    rw [limsup_const]
    exact hD.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · filter_upwards [h] with u hu
    filter_upwards [hu] with T hT
    filter_upwards [hT] with x hx h1 h2
    exact (hx h1 h2).trans (mul_le_mul_of_nonneg_right (by linarith)
      (by unfold MellinSampleDecay.oscillation; positivity))

end RiemannResearch.Analysis.UnitProbe.MellinSampling
