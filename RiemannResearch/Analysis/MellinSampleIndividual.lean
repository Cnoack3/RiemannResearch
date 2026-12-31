import RiemannResearch.Analysis.MellinSampleDyadic
import RiemannResearch.Analysis.MellinSampleRodgers
import RiemannResearch.Analysis.MellinSampleHeightHole
import RiemannResearch.Analysis.MellinSampleHeightLabels
import RiemannResearch.Analysis.MellinSampleSineEstimates
import RiemannResearch.Analysis.MellinSampleSineShift
import RiemannResearch.Analysis.MellinSampleDeterministic
import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleDecay
import RiemannResearch.Analysis.MellinSampleTails
import RiemannResearch.Analysis.MellinSamplePositiveApplication
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Individual sampling and its two arithmetic inputs

Source: *Mellin sampling at zeta ordinates*, pp. 2–4 and 9.
The deterministic estimate and ordinary sine half are independent of zeta.
The actual heights use a crowd tail and a bound on the second moment
of one family of smoothed zero statistics. Both are uniform in the centers.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow MellinSampleTails MellinSampleOscillation
open RiemannResearch.Probability.OrderedPalm

/-- Only a bounded second moment is used for sufficiently large fixed widths. -/
def CenteredMoment : Prop :=
  ∃ (m V : ℝ) (g : ℝ → ℝ), 0 < m ∧ (∀ x, 0 ≤ g x) ∧
    ∀ᶠ d : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      Integrable (moment (unshifted T) (fun _ => 1) g m d) (heightMeasure T) ∧
      (∫ t, moment (unshifted T) (fun _ => 1) g m d t ∂heightMeasure T) ≤ V

theorem sine_individual {s : Finset Center} (hs : s.Nonempty) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ᶠ u : ℝ in atTop,
      |MellinSampleDecay.sample (ordinarySine : Measure Config)
        (fun x => product s ((readings sineCloud ordinarySine).sample x)) u| ≤
        B * Real.exp (-c * MellinSampleDecay.rate (Real.log u)) := by
  obtain ⟨H,E,C,a,β,h⟩ := sine_estimates hs (by norm_num : (0:ℝ) ≤ 1200010)
    pole_witness (sine_crowd_estimate s)
  have hc := h.constant
  refine ⟨20*C+1, MellinSampleDecay.damping a β, by positivity,
    MellinSampleDecay.damping_pos h.tailExponent h.flatExponent, ?_⟩
  filter_upwards [MellinSampleDecay.Field.mean_decay _ h] with u hu
  obtain ⟨T,hT⟩ := hu.exists
  exact hT

theorem individual_of_tails (rh : RiemannHypothesis) (hr : RodgersTail)
    {s : Finset Center} (hs : s.Nonempty) (hh : HeightHole s) : Individual s :=
  actual_individual
    (height_estimates_of_rodgers rh hr (by norm_num : (0:ℝ) ≤ 1200010) pole_witness hh)
    (sine_estimates hs (by norm_num : (0:ℝ) ≤ 1200010) pole_witness (sine_crowd_estimate s))

theorem individual_of_moment (rh : RiemannHypothesis) (hr : RodgersTail)
    (hm : CenteredMoment) (s : Finset Center) : Individual s := by
  rcases s.eq_empty_or_nonempty with h|h
  · subst s
    refine ⟨1,1,one_pos,one_pos,?_⟩
    filter_upwards with u
    simp only [empty_discrepancy,abs_zero,limsup_const,one_mul]
    exact (Real.exp_pos _).le
  obtain ⟨m,V,g,h₁,h₂,h₃⟩ := hm
  exact individual_of_tails rh hr h (heightHole_of_moment h h₁ h₂ h₃)

/-- The two published height estimates suffice in their original normalizations. -/
theorem individual_of_smooth (rh : RiemannHypothesis) (hc : UniformCrowd)
    (hm : SmoothMoment) {s : Finset Center} (hs : s.Nonempty) : Individual s :=
  individual_of_tails rh (rodgersTail_of_uniform hc) hs (heightHole_of_smooth hs hm)

theorem positive_window_of_moment (rh : RiemannHypothesis) (hr : RodgersTail)
    (hm : CenteredMoment) (s : Finset Center) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      actualPositive s R ≤ B * Real.exp (-c * MellinSampleDecay.rate (Real.log R)) :=
  actual_window_decay (individual_of_moment rh hr hm s)

end RiemannResearch.Analysis.UnitProbe.MellinSampling
