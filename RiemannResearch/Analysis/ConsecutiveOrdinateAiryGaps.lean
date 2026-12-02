import RiemannResearch.Analysis.ConsecutiveOrdinateAiryTransfer
import RiemannResearch.Analysis.ActualCenteredConsecutiveGapPatch
import RiemannResearch.Probability.ErgodicJoining
import RiemannResearch.Probability.PalmWindowErgodicity
import RiemannResearch.Probability.SinePalmWindowLaw
import RiemannResearch.Probability.SineJanossyPositionLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# The chronological sheet and the entire two-sided Palm gap patch

The finite-window GUE input is the centered-spacing formulation of
Arias de Reyna--Rodgers, https://arxiv.org/html/2311.13441v2#S4.SS2.
Reanchoring shifts the gap sequence exactly, including its padded lower boundary.
Slow motion of the prime field and ergodicity give product weak convergence.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.Chronological
open SharedArray ThreePrimeFirstGap

def gapShift (g : ℤ → ℝ) (k : ℤ) : ℝ := g (k+1)

theorem continuous_gapShift : Continuous gapShift := continuous_pi fun k => continuous_apply (k+1)

def gapsAt (j : ℕ) := centeredGapPatch (centeredPositions j)

theorem gapsAt_succ (j : ℕ) : gapsAt (j+1) = gapShift (gapsAt j) := by
  funext k
  simp only [gapsAt, gapShift, centeredGapPatch, centeredPositions, Nat.cast_add, Nat.cast_one,
    sub_sub_sub_cancel_right]
  simp only [add_left_comm, add_comm]

def gapLaw (Q : ProbabilityMeasure (ℤ → ℝ)) : ProbabilityMeasure (ℤ → ℝ) :=
  Q.map continuous_centeredGapPatch.measurable.aemeasurable

/-- Taking successive differences intertwines position re-rooting and gap shifting. -/
theorem centeredGapPatch_semiconj :
    Function.Semiconj centeredGapPatch (rerootPositions 1) gapShift := by
  intro z
  funext k
  simp [centeredGapPatch, rerootPositions, gapShift, add_comm (1 : ℤ) k, add_assoc,
    add_left_comm]

theorem measurePreserving_centeredGapPatch (Q : ProbabilityMeasure (ℤ → ℝ)) :
    MeasurePreserving centeredGapPatch (Q : Measure _) (gapLaw Q) :=
  ⟨continuous_centeredGapPatch.measurable, rfl⟩

/-- Stationarity of the entire gap sequence follows from position stationarity. -/
theorem gapLaw_measurePreserving {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hQ : MeasurePreserving (rerootPositions 1) (Q : Measure _) Q) :
    MeasurePreserving gapShift (gapLaw Q : Measure _) (gapLaw Q) :=
  (measurePreserving_centeredGapPatch Q).of_semiconj hQ centeredGapPatch_semiconj
    continuous_gapShift.measurable

theorem gap_marginal {Q : ProbabilityMeasure (ℤ → ℝ)} (hGUE : CenteredGUEBlocks Q) :
    Tendsto (fun T => UniformLabels.law (starts T) gapsAt) atTop (𝓝 (gapLaw Q)) := by
  apply (actual_centeredGapPatch_tendsto hGUE).comp
  apply tendsto_atTop.2
  intro b
  filter_upwards [starts_atTop.eventually_ge_atTop (b+1)] with T h
  omega

/-- For this marginal even stationarity follows from the empirical reanchoring identity. -/
theorem palm_preserving {Q : ProbabilityMeasure (ℤ → ℝ)} (hGUE : CenteredGUEBlocks Q) :
    MeasurePreserving gapShift (gapLaw Q : Measure (ℤ → ℝ)) (gapLaw Q) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ℤ → ℝ)
  have h := gap_marginal hGUE
  have hs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_gapShift
  have hn := UniformLabels.next (fun _ : ℝ => gapsAt) starts_atTop h
  have hs' : Tendsto (fun T => UniformLabels.law (starts T) (fun j => gapsAt (j+1))) atTop
      (𝓝 ((gapLaw Q).map continuous_gapShift.measurable.aemeasurable)) := by
    apply hs.congr
    intro T
    exact (UniformLabels.map_law (starts T) gapsAt continuous_gapShift.measurable).trans
      (by simp only [gapsAt_succ])
  refine ⟨continuous_gapShift.measurable, ?_⟩
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg (fun p : ProbabilityMeasure (ℤ → ℝ) => (p : Measure (ℤ → ℝ)))
      (tendsto_nhds_unique hs' hn)

section Empirical
variable {E G : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [MetricSpace G] [CompleteSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- A slowly changing field on a consecutive sample is asymptotically
independent of an ergodic observable rooted at the same sampled index. -/
theorem product_of_reanchoring (M : ℝ → ℕ) (X : ℝ → ℕ → E) (g : ℕ → G)
    (s : G → G) (hs : Continuous s) (step : ∀ j, g (j+1) = s (g j))
    (a : ProbabilityMeasure E) (b : ProbabilityMeasure G) (he : Ergodic s (b : Measure G))
    (hm : Tendsto M atTop atTop)
    (hx : Tendsto (fun T => UniformLabels.law (M T) (X T)) atTop (𝓝 a))
    (hg : Tendsto (fun T => UniformLabels.law (M T) g) atTop (𝓝 b))
    (hd : Tendsto (fun T => (∑ j ∈ Finset.range (M T), dist (X T (j+1)) (X T j))/(M T:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T => UniformLabels.law (M T) (fun j => (X T j,g j))) atTop (𝓝 (a.prod b)) := by
  let μ := fun T => UniformLabels.law (M T) (fun j => (X T j,g j))
  apply RiemannResearch.Probability.ErgodicJoining.tendsto_prod_of_invariant_limits μ a b s he
  · apply hx.congr
    intro T
    exact (UniformLabels.map_law (M T) (fun j => (X T j, g j))
      (measurable_fst : Measurable (Prod.fst : E × G → E))).symm
  · apply hg.congr
    intro T
    exact (UniformLabels.map_law (M T) (fun j => (X T j, g j))
      (measurable_snd : Measurable (Prod.snd : E × G → G))).symm
  intro u ν hu hv
  let F := fun z : E × G => (z.1,s z.2)
  have hc : Continuous F := continuous_fst.prodMk (hs.comp continuous_snd)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hv hc
  have hn := UniformLabels.next (fun i j => (X (u i) j,g j)) (hm.comp hu) hv
  have hdiff : Tendsto (fun i =>
      (∑ j ∈ Finset.range (M (u i)), dist (X (u i) j,s (g j)) (X (u i) (j+1),g (j+1))) /
        (M (u i):ℝ)) atTop (𝓝 0) := by
    apply (hd.comp hu).congr
    intro i
    dsimp only [Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [step j,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm]
  have hs' := UniformLabels.transfer (fun i j => (X (u i) j,s (g j)))
    (fun i j => (X (u i) (j+1),g (j+1))) ((hm.comp hu).eventually_gt_atTop 0) hdiff hn
  have hmap' : Tendsto (fun i => UniformLabels.law (M (u i)) (fun j => (X (u i) j,s (g j))))
      atTop (𝓝 (ν.map hc.measurable.aemeasurable)) := by
    apply hmap.congr
    intro i
    exact UniformLabels.map_law (M (u i)) (fun j => (X (u i) j, g j)) hc.measurable
  refine ⟨hc.measurable, ?_⟩
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg (fun p : ProbabilityMeasure (E × G) => (p : Measure (E × G)))
      (tendsto_nhds_unique hmap' hs')
end Empirical

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
  [SecondCountableTopology C(K, ℝ)] (order : RowOrder)

/-- Entire product law on C(K) × (ℤ → ℝ). The first coordinate uses different
consecutive actual ordinates, and both observations use the same valid anchor. -/
theorem actual_joint_gap_law (sheet : ProbabilityMeasure C(K, ℝ)) {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hOrbit : Tendsto (fun T => sampleLaw T (observation K .orbit order T)) atTop (𝓝 sheet))
    (hGUE : CenteredGUEBlocks Q) (hPalm : Ergodic gapShift (gapLaw Q : Measure (ℤ → ℝ))) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,gapsAt j)))
      atTop (𝓝 (sheet.prod (gapLaw Q))) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ℤ → ℝ)
  have ha := product_of_reanchoring starts (anchorField K order) gapsAt gapShift continuous_gapShift
    gapsAt_succ sheet (gapLaw Q) hPalm starts_atTop (anchor_law_tendsto K order sheet hOrbit)
    (gap_marginal hGUE) (mean_reanchor_tendsto K order)
  apply UniformLabels.transfer _ (fun T j => (anchorField K order T j,gapsAt j))
    (starts_atTop.eventually_gt_atTop 0) _ ha
  simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using mean_error_tendsto K order

private theorem consecutive_airy_of_ergodic_gaps
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ)) (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet)) {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hGUE : CenteredGUEBlocks Q) (hg : Ergodic gapShift (gapLaw Q : Measure (ℤ → ℝ))) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,gapsAt j)))
      atTop (𝓝 (sheet.prod (gapLaw Q))) ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd ((sheet.prod (gapLaw Q)) : Measure (C(K, ℝ) × (ℤ → ℝ))) := by
  have horbit := (orbit_and_minimum_of_strong_rows K μ order brownian sheet s hB).1
  refine ⟨actual_joint_gap_law K order sheet (by simpa only [orbit_sampleLaw] using horbit) hGUE
    hg,?_⟩
  exact ProbabilityTheory.indepFun_prod (μ := (sheet : Measure C(K, ℝ))) (ν := (gapLaw Q : Measure (ℤ → ℝ)))
    (X := id) (Y := id) measurable_id measurable_id

/-- Product convergence on the full sequence space and independence of the projections.
The centered GUE marginal supplies shift invariance. The unit-window Campbell
formula on gaps and ordinary translation ergodicity supply the zero-one property. -/
theorem consecutive_airy_independent_sinePalm
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ)) (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet)) {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hGUE : CenteredGUEBlocks Q) (timeLaw : Measure Ξ) (unitTranslation : Ξ → Ξ)
    (timeErgodic : Ergodic unitTranslation timeLaw)
    (palm : RiemannResearch.Probability.PalmWindow.UnitRepresentation timeLaw
      (gapLaw Q : Measure (ℤ → ℝ)) unitTranslation gapShift) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,gapsAt j)))
      atTop (𝓝 (sheet.prod (gapLaw Q))) ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd ((sheet.prod (gapLaw Q)) : Measure (C(K, ℝ) × (ℤ → ℝ))) :=
  consecutive_airy_of_ergodic_gaps K order μ brownian sheet s hB hGUE
    ⟨palm_preserving hGUE, palm.preErgodic timeErgodic.quasiErgodic⟩

#print axioms consecutive_airy_independent_sinePalm

/-- On each compact endpoint set, the forward GUE spacing formulation and a
single unit-window Campbell representation on positions give the whole-gap
product law. The finite ordinary time law has ergodic unit translation.
The strong Haar-row coupling and Brownian-to-sheet limit are explicit inputs. -/
theorem consecutive_airy_independent_of_forward_spacings
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ)) (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet)) {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hforward : GUESpacings (Q.map continuous_forwardPositions.measurable.aemeasurable))
    (timeLaw : Measure Ξ) [IsFiniteMeasure timeLaw] (unitTranslation : Ξ → Ξ)
    (timeErgodic : Ergodic unitTranslation timeLaw)
    (palm : RiemannResearch.Probability.PalmWindow.UnitRepresentation timeLaw
      (Q : Measure (ℤ → ℝ)) unitTranslation (rerootPositions 1)) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,gapsAt j)))
      atTop (𝓝 (sheet.prod (gapLaw Q))) ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd ((sheet.prod (gapLaw Q)) : Measure (C(K, ℝ) × (ℤ → ℝ))) := by
  have hpos := palm.ergodic timeErgodic (continuous_rerootPositions 1).measurable
  have hg := (measurePreserving_centeredGapPatch Q).ergodic_of_ergodic_semiconj hpos
    continuous_gapShift.measurable centeredGapPatch_semiconj
  exact consecutive_airy_of_ergodic_gaps K order μ brownian sheet s hB
    (centeredGUEBlocks_of_forward hforward hpos.toMeasurePreserving) hg

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Chronological.consecutive_airy_independent_of_forward_spacings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consecutive_airy_independent_of_forward_spacings

open RiemannResearch.Probability

private theorem iterate_positionRoot (x : OrderedPalm.Config) (j : ℕ) :
    (rerootPositions 1)^[j] (OrderedPalm.rootAt x 0) = OrderedPalm.rootAt x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k
    simp [rerootPositions, OrderedPalm.rootAt, ← add_assoc]

/-- The unit-window representation of the explicitly constructed position law. -/
def orderedPositionRepresentation (P : Measure OrderedPalm.Config)
    (hI : (∫⁻ x, (OrderedPalm.count x : ENNReal) ∂P) = 1) :
    PalmWindow.UnitRepresentation P (OrderedPalm.positionLaw P hI : Measure _)
      OrderedPalm.advance (rerootPositions 1) where
  root := fun x => OrderedPalm.rootAt x 0
  measurable_root := OrderedPalm.measurable_rootAt 0
  count := OrderedPalm.count
  reindex := ae_of_all _ fun x =>
    (OrderedPalm.rootAt_advance x).trans (iterate_positionRoot x _).symm
  campbell A hA := by
    simp_rw [iterate_positionRoot]
    exact OrderedPalm.campbell_apply P A hA

/-- Conditional product limit for an ordinary field on ordered configurations.
The Palm target is constructed from the ordinary law and its unit intensity. -/
theorem consecutive_airy_of_ordered_window_law
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ)) (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet))
    (P : Measure OrderedPalm.Config) [IsProbabilityMeasure P]
    (hI : (∫⁻ x, (OrderedPalm.count x : ENNReal) ∂P) = 1) (hm : OrderedPalm.UnitMixing P)
    (hforward : GUESpacings ((OrderedPalm.positionLaw P hI).map
      continuous_forwardPositions.measurable.aemeasurable)) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,gapsAt j)))
      atTop (𝓝 (sheet.prod (gapLaw (OrderedPalm.positionLaw P hI)))) ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd
        ((sheet.prod (gapLaw (OrderedPalm.positionLaw P hI))) : Measure (C(K, ℝ) × (ℤ → ℝ))) :=
  consecutive_airy_independent_of_forward_spacings K order μ brownian sheet s hB hforward
    P OrderedPalm.advance (OrderedPalm.unitTranslation_ergodic_of_mixing P hm)
    (orderedPositionRepresentation P hI)

#print axioms consecutive_airy_of_ordered_window_law

set_option maxHeartbeats 800000 in
/-- For the continuum sine realization, the ordinary unit shift is ergodic
by the separated Fredholm limits and the Palm law is the unit-window measure.
The arithmetic, strong-row and Brownian inputs are explicit. -/
theorem consecutive_airy_independent_of_sine_realization
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ)) (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet)) (hSine : OrderedPalm.SineProcessExists)
    (hforward : GUESpacings ((OrderedPalm.sinePalmPositions hSine).map
      continuous_forwardPositions.measurable.aemeasurable)) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,gapsAt j)))
      atTop (𝓝 (sheet.prod (gapLaw (OrderedPalm.sinePalmPositions hSine)))) ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd
        ((sheet.prod (gapLaw (OrderedPalm.sinePalmPositions hSine))) :
          Measure (C(K, ℝ) × (ℤ → ℝ))) := by
  let P : Measure OrderedPalm.Config := (OrderedPalm.ordinarySine hSine : Measure _)
  letI : IsProbabilityMeasure P := (OrderedPalm.ordinarySine hSine).property
  have hI : (∫⁻ x, (OrderedPalm.count x : ENNReal) ∂P) = 1 :=
    (OrderedPalm.ordinarySine_spec hSine).2
  have hm : OrderedPalm.UnitMixing P :=
    @OrderedPalm.SineVoidLaw.unitMixing P inferInstance (OrderedPalm.ordinarySine_spec hSine).1
  simp only [OrderedPalm.sinePalmPositions] at hforward ⊢
  exact consecutive_airy_of_ordered_window_law K order μ brownian sheet s hB P hI hm hforward

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Chronological.consecutive_airy_independent_of_sine_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consecutive_airy_independent_of_sine_realization

/-- Chronological product limit with the fixed Janossy position law and its
Campbell Palm sequence. The two continuum inputs specify factorial moments
and finite rational coordinate tests for the same ordinary point field. -/
theorem consecutive_airy_independent_of_janossy_positions
    {ν : ProbabilityMeasure OrderedPalm.PointSet} (hν : OrderedPalm.SineCountMoments ν)
    (hj : OrderedPalm.Janossy.HasPrefixWeights
      ((OrderedPalm.orderedFieldLaw ν : Measure OrderedPalm.Config).map OrderedPalm.Janossy.code))
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (brownian : ℝ → ProbabilityMeasure C(K, ℝ))
    (sheet : ProbabilityMeasure C(K, ℝ)) (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hB : Tendsto brownian atTop (𝓝 sheet))
    (hforward : GUESpacings ((OrderedPalm.Janossy.palmPositions hν hj).map
      continuous_forwardPositions.measurable.aemeasurable)) :
    Tendsto (fun T => UniformLabels.law (starts T) (fun j => (actualField K order T j,gapsAt j)))
      atTop (𝓝 (sheet.prod (gapLaw (OrderedPalm.Janossy.palmPositions hν hj)))) ∧
      ProbabilityTheory.IndepFun Prod.fst Prod.snd
        ((sheet.prod (gapLaw (OrderedPalm.Janossy.palmPositions hν hj))) :
          Measure (C(K, ℝ) × (ℤ → ℝ))) := by
  let P : Measure OrderedPalm.Config := (OrderedPalm.Janossy.positionLaw : Measure _)
  letI : IsProbabilityMeasure P := OrderedPalm.Janossy.positionLaw.property
  have hs := OrderedPalm.Janossy.positionLaw_spec_of_countMoments hν hj
  exact consecutive_airy_of_ordered_window_law K order μ brownian sheet s hB P hs.2
    (@OrderedPalm.SineVoidLaw.unitMixing P inferInstance hs.1) hforward

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Chronological.consecutive_airy_independent_of_janossy_positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consecutive_airy_independent_of_janossy_positions

end RiemannResearch.Analysis.PrimePhasePassage.Chronological
