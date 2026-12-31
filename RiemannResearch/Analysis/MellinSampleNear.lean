import RiemannResearch.Analysis.MellinSampleField
import RiemannResearch.Analysis.MellinSampleInterpolation

/-!
# Reduction of the near-pole case to a witness on the disk
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleOscillation
open MellinSampleDecay

variable {Ω : Type*} [MeasurableSpace Ω]

def WithWitness (X : MellinSampleDecay.Field Ω) (C : ℝ) : Prop :=
  ∀ᶠ u : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂(X.μ T),
    ω ∉ X.crowd T (cutoff (log u)) → ω ∉ X.hole T (radius (log u)) →
      ∃ (ι : Type) (A : ι → ℝ), X.H T ω = potential A ∧
        Summable (fun i => atom (A i) 0) ∧ (∃ i, |A i| ≤ radius (log u)) ∧
        ((∃ i, |A i| ≤ 2) →
          Witness {x | x ∈ Ioc (0 : ℝ) 1 ∧ |gradient A x| ≤ exp (-log u / 4)}
            C (cutoff (log u)) (log u))

theorem WithWitness.geometric {X : MellinSampleDecay.Field Ω} {C : ℝ}
    (hw : WithWitness X C) (hc : 0 ≤ C) :
    Geometric X (1 / (16 * ((3 + 6*C)+1))) := by
  have hlog : Tendsto (fun u => log (log u)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hw, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (160 * ((3+6*C) + 1) ^ 2))] with u hu hL htop
  filter_upwards [hu] with T hT
  filter_upwards [hT] with ω hω hc' hh
  obtain ⟨ι,A,he,hs,hw,hf⟩ := hω hc' hh
  exact ⟨ι,A,he,hs,hw,fun hn =>
    near_flat (fun _ h => h.1) hL htop hc (by linarith) (by linarith) (hf hn)⟩

theorem WithWitness.oscillation_bound {X : MellinSampleDecay.Field Ω} {C : ℝ}
    (hw : WithWitness X C) (hc : 0 ≤ C) :
    ∃ β : ℝ, 0 < β ∧
      ∀ᶠ u : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂(X.μ T),
        ω ∉ X.crowd T (cutoff (log u)) → ω ∉ X.hole T (radius (log u)) →
          |shifted (X.H T ω) u| ≤ 602 * MellinSampleDecay.oscillation β (log u) := by
  refine ⟨1 / (16 * ((3 + 6*C)+1)), by positivity,
    field_oscillation X le_rfl ?_ (hw.geometric hc)⟩
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

end RiemannResearch.Analysis.MellinSampleOscillation
