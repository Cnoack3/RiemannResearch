import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Stationarity and ergodicity of the point shift under a unit-window Palm law

The unit-window Palm formula is Definition 19 in Arias de Reyna--Rodgers,
https://arxiv.org/html/2311.13441v2#S4.SS1. At a stationary location the
reference root is the last point at or to the left. Translating by one
crosses precisely the points counted in the unit window. Soshnikov,
https://arxiv.org/abs/math/0002099, Theorem 7, supplies ergodicity of the
unit translation of the stationary sine process. The telescoping argument
compares the first successor before and after ordinary translation. It yields
rooted stationarity from Campbell's formula and applies equally to positions
and gaps. See also Arias de Reyna--Rodgers, Proposition 21, for gaps.
-/
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal BigOperators

namespace RiemannResearch.Probability.PalmWindow

/-- The ordinary time-stationary model, its point enumeration, and its Palm
formula. No extremality, ergodicity, or independence of the Palm law is a field. -/
structure UnitRepresentation {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (P : Measure Ω) (ν : Measure G) (advance : Ω → Ω) (s : G → G) where
  root : Ω → G
  measurable_root : Measurable root
  count : Ω → ℕ
  reindex : ∀ᵐ w ∂P, root (advance w) = s^[count w] (root w)
  campbell : ∀ A : Set G, MeasurableSet A → ν A =
    ∫⁻ w, ∑ j ∈ Finset.range (count w), A.indicator (fun _ => (1:ℝ≥0∞)) (s^[j+1] (root w)) ∂P

section Stationarity
variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
  {P : Measure Ω} {ν : Measure G} {advance : Ω → Ω} {s : G → G}

/-- Sum a test over the successive points in the unit window, starting at the
first point strictly to the right of the time origin. -/
def UnitRepresentation.windowSum (R : UnitRepresentation P ν advance s)
    {M : Type*} [AddCommMonoid M] (f : G → M) (w : Ω) : M :=
  ∑ j ∈ Finset.range (R.count w), f (s^[j+1] (R.root w))

/-- Moving every root in the Campbell window forward by one exchanges its
first point for the successor of the last point. This additive form also
applies to nonnegative extended-real tests. -/
theorem UnitRepresentation.campbell_telescope_add (R : UnitRepresentation P ν advance s)
    {M : Type*} [AddCommMonoid M] (f : G → M) :
    ∀ᵐ w ∂P, R.windowSum (f ∘ s) w + f (s (R.root w)) =
      R.windowSum f w + f (s (R.root (advance w))) := by
  have shift (n : ℕ) (x : G) :
      (∑ j ∈ Finset.range n, f (s (s^[j+1] x))) + f (s x) =
      (∑ j ∈ Finset.range n, f (s^[j+1] x)) + f (s (s^[n] x)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        _ = ((∑ j ∈ Finset.range n, f (s (s^[j+1] x))) + f (s x)) +
              f (s (s^[n+1] x)) := by ac_rfl
        _ = _ := by rw [ih, ← Function.iterate_succ_apply' s n x]
  filter_upwards [R.reindex] with w hw
  rw [hw]
  exact shift (R.count w) (R.root w)

/-- The signed Campbell difference is the difference of its two boundary
evaluations, also for an empty unit window. -/
theorem UnitRepresentation.campbell_telescope (R : UnitRepresentation P ν advance s)
    {M : Type*} [AddCommGroup M] (f : G → M) :
    ∀ᵐ w ∂P, R.windowSum (f ∘ s) w - R.windowSum f w =
      f (s (R.root (advance w))) - f (s (R.root w)) := by
  filter_upwards [R.campbell_telescope_add f] with w hw
  exact sub_eq_sub_iff_add_eq_add.mpr (hw.trans (add_comm _ _))

/-- Under the ordinary finite stationary law, the signed Campbell difference
has expectation zero for every bounded measurable real test. -/
theorem UnitRepresentation.integral_campbell_telescope (R : UnitRepresentation P ν advance s)
    [IsFiniteMeasure P] (ha : MeasurePreserving advance P P) (hs : Measurable s)
    (f : G → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    (∫ w, R.windowSum (f ∘ s) w - R.windowSum f w ∂P) = 0 := by
  let edge := fun w => f (s (R.root w))
  have hm : Measurable edge := (hf.comp hs).comp R.measurable_root
  have hint : Integrable edge P :=
    (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun w => hC (s (R.root w)))
  have htranslated : Integrable (fun w => edge (advance w)) P :=
    (integrable_const C).mono' (hm.comp ha.measurable).aestronglyMeasurable
      (ae_of_all _ fun w => hC (s (R.root (advance w))))
  have heq := integral_map_of_stronglyMeasurable (μ := P) ha.measurable hm.stronglyMeasurable
  rw [ha.map_eq] at heq
  calc
    _ = ∫ w, edge (advance w) - edge w ∂P := integral_congr_ae (R.campbell_telescope f)
    _ = 0 := by rw [integral_sub htranslated hint, ← heq, sub_self]

/-- For a finite ordinary law, translation invariance cancels the bounded
boundary indicator in the Campbell formula for each measurable set. -/
theorem UnitRepresentation.measurePreserving (R : UnitRepresentation P ν advance s)
    [IsFiniteMeasure P] (ha : MeasurePreserving advance P P) (hs : Measurable s) :
    MeasurePreserving s ν ν := by
  classical
  refine ⟨hs, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hs hA]
  let F := A.indicator (fun _ => (1 : ℝ≥0∞))
  let edge := fun w => F (s (R.root w))
  have hm : Measurable edge :=
    ((measurable_const.indicator hA).comp hs).comp R.measurable_root
  have hfin : (∫⁻ w, edge w ∂P) ≠ ⊤ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun w => by
        by_cases hw : s (R.root w) ∈ A <;> simp [edge, F, Set.indicator, hw]
      _ < ⊤ := by simp
  have pre : (s ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) = F ∘ s := by
    funext y
    by_cases hy : s y ∈ A <;> simp [F, Set.indicator, hy]
  have balance : ν (s ⁻¹' A) + (∫⁻ w, edge w ∂P) = ν A + (∫⁻ w, edge w ∂P) := by
    rw [R.campbell _ (hs hA), R.campbell _ hA, pre]
    calc
      _ = ∫⁻ w, R.windowSum (F ∘ s) w + edge w ∂P :=
        (lintegral_add_right _ hm).symm
      _ = ∫⁻ w, R.windowSum F w + edge (advance w) ∂P :=
        lintegral_congr_ae (R.campbell_telescope_add F)
      _ = (∫⁻ w, R.windowSum F w ∂P) +
          (∫⁻ w, edge (advance w) ∂P) := lintegral_add_right _ (hm.comp ha.measurable)
      _ = _ := by simp only [ha.lintegral_comp hm, UnitRepresentation.windowSum, F]
  exact (ENNReal.add_left_inj hfin).mp balance

end Stationarity

private theorem iterate_mem {G : Type*} {s : G → G} {A : Set G} (h : s ⁻¹' A = A)
    (n : ℕ) (x : G) : (s^[n]) x ∈ A ↔ x ∈ A := by
  have step (y : G) : s y ∈ A ↔ y ∈ A := Set.ext_iff.mp h y
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step _).trans ih

/-- Invariant events of the rooted law inherit the ordinary zero-one property. -/
theorem UnitRepresentation.preErgodic {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {P : Measure Ω} {ν : Measure G} {advance : Ω → Ω} {s : G → G}
    (R : UnitRepresentation P ν advance s) (hP : QuasiErgodic advance P) : PreErgodic s ν := by
  refine ⟨?_⟩
  intro A hA hfix
  have hinv : advance ⁻¹' (R.root ⁻¹' A) =ᵐ[P] R.root ⁻¹' A := by
    filter_upwards [R.reindex] with w hw
    change (R.root (advance w) ∈ A) = (R.root w ∈ A)
    rw [hw]
    exact propext (iterate_mem hfix (R.count w) (R.root w))
  have zero (D : Set G) (hm : MeasurableSet D) (hD : s ⁻¹' D = D)
      (miss : ∀ᵐ w ∂P, R.root w ∉ D) : ν D = 0 := by
    rw [R.campbell D hm]
    calc
      _ = ∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [miss] with w hw
        apply Finset.sum_eq_zero
        intro j _
        exact Set.indicator_of_notMem (fun ha => hw ((iterate_mem hD (j+1) _).mp ha)) _
      _ = _ := by simp
  apply eventuallyConst_set.mpr
  rcases hP.ae_mem_or_ae_notMem₀ (R.measurable_root hA).nullMeasurableSet hinv with hall | hnone
  · left
    rw [ae_iff]
    exact zero Aᶜ hA.compl (by rw [preimage_compl,hfix]) (hall.mono fun w hw => not_not.mpr hw)
  · right
    rw [ae_iff]
    simpa using zero A hA hfix hnone

/-- A measurable rooted point shift is ergodic under its Campbell law when
ordinary unit translation is ergodic under the finite time law. -/
theorem UnitRepresentation.ergodic {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure G} {advance : Ω → Ω} {s : G → G}
    (R : UnitRepresentation P ν advance s) (hP : Ergodic advance P) (hs : Measurable s) :
    Ergodic s ν :=
  ⟨R.measurePreserving hP.toMeasurePreserving hs, R.preErgodic hP.quasiErgodic⟩

/-- info: 'RiemannResearch.Probability.PalmWindow.UnitRepresentation.integral_campbell_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UnitRepresentation.integral_campbell_telescope

/-- info: 'RiemannResearch.Probability.PalmWindow.UnitRepresentation.measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UnitRepresentation.measurePreserving

end RiemannResearch.Probability.PalmWindow
