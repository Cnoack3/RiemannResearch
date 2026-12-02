import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Bases

/-!
# The infinite forward patch of actual unfolded gaps

Arias de Reyna and Rodgers, Theorem 2(iv) and §5.2,
https://arxiv.org/html/2311.13441v2#S5.SS2, give the finite forward positions
under the Palm law of the sine process. The same uniformly sampled occurrence
anchors every coordinate. We pass from all finite prefixes to weak convergence
on the countable product, then difference successive positions and observe
each gap through the prime ratios 2/3 and 5/3.
-/

noncomputable section
open Filter Set MeasureTheory TopologicalSpace
open scoped Topology
namespace RiemannResearch.Analysis.ThreePrimeFirstGap

/-- Prefixes whose entire cylinder lies in G, with open interior in the finite product. -/
private def goodPrefix (G : Set (ℕ → ℝ)) (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  interior {v | ∀ z, projectBlock d z = v → z ∈ G}

private theorem cylinder_subset (G : Set (ℕ → ℝ)) (d : ℕ) :
    projectBlock d ⁻¹' goodPrefix G d ⊆ G :=
  fun x hx => (interior_subset hx : ∀ z, projectBlock d z = projectBlock d x → z ∈ G) x rfl

private theorem cylinders_monotone (G : Set (ℕ → ℝ)) :
    Monotone (fun d => projectBlock d ⁻¹' goodPrefix G d) := by
  intro d e hde x hx
  let trim (v : Fin (e + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
    v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hde)⟩
  have ht : Continuous trim := continuous_pi fun _ => continuous_apply _
  have hs : trim ⁻¹' goodPrefix G d ⊆ {v | ∀ z, projectBlock e z = v → z ∈ G} := by
    intro v hv z he
    apply cylinder_subset G d
    change trim (projectBlock e z) ∈ goodPrefix G d
    change trim v ∈ goodPrefix G d at hv
    rw [he]
    exact hv
  exact interior_maximal hs (isOpen_interior.preimage ht) (show trim (projectBlock e x) ∈
    goodPrefix G d from hx)

private theorem open_eq_union_cylinders {G : Set (ℕ → ℝ)} (hG : IsOpen G) :
    G = ⋃ d, projectBlock d ⁻¹' goodPrefix G d := by
  classical
  apply Subset.antisymm _ (iUnion_subset (cylinder_subset G))
  intro x hx
  have hB := isTopologicalBasis_pi (X := fun _ : ℕ => ℝ) (fun _ => isTopologicalBasis_opens)
  obtain ⟨_, ⟨U, s, ho, rfl⟩, hxs, hsub⟩ := hB.exists_subset_of_mem_open hx hG
  let d := s.sup id
  have bound (i : s) : i.val < d + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
  let V : Set (Fin (d + 1) → ℝ) :=
    ⋂ i : s, (fun v => v ⟨i.val, bound i⟩) ⁻¹' U i.val
  have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
    (show IsOpen (U i.val) from ho i.val i.property).preimage (continuous_apply _)
  have hinside : V ⊆ {v | ∀ z, projectBlock d z = v → z ∈ G} := by
    intro v hv z he
    apply hsub
    intro i hi
    let k : s := ⟨i, hi⟩
    have hvk : v ⟨i, bound k⟩ ∈ U i := (mem_iInter.mp hv k)
    have hzk : z i = v ⟨i, bound k⟩ := congrFun he ⟨i, bound k⟩
    exact hzk.symm ▸ hvk
  apply mem_iUnion.mpr
  refine ⟨d, interior_maximal hinside hV ?_⟩
  exact mem_iInter.mpr fun i => hxs i.val i.property

/-- Weak convergence of every finite prefix implies weak convergence of the real sequences
in their countable product topology. The prescribed limit is a probability on the full product. -/
theorem tendsto_of_prefix_laws (μ : ℕ → ProbabilityMeasure (ℕ → ℝ))
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (h : ∀ d, Tendsto (fun n => (μ n).map (continuous_projectBlock d).measurable.aemeasurable)
      atTop (𝓝 (ν.map (continuous_projectBlock d).measurable.aemeasurable))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  calc
    (ν : Measure (ℕ → ℝ)) G = ⨆ d,
        (ν : Measure (ℕ → ℝ)) (projectBlock d ⁻¹' goodPrefix G d) := by
      conv_lhs => rw [open_eq_union_cylinders hG]
      exact (cylinders_monotone G).measure_iUnion
    _ ≤ _ := by
      apply iSup_le
      intro d
      have ho : IsOpen (goodPrefix G d) := isOpen_interior
      have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h d) ho
      simp only [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (continuous_projectBlock d).measurable ho.measurableSet] at hl
      exact hl.trans (Filter.liminf_le_liminf
        (Eventually.of_forall fun n => measure_mono (μ := (μ n : Measure _)) (cylinder_subset G d)))

/-- The entire sequence of positions relative to one actual occurrence has the sine-Palm law
in the limit. Its finite-dimensional convergence is precisely the stipulated GUE input. -/
theorem actual_infinitePositions_tendsto {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P) :
    Tendsto (fun N => labelLaw N positions) atTop (𝓝 P) := by
  apply tendsto_of_prefix_laws
  intro d
  exact (h.blocks d).congr fun N =>
    (labelLaw_map N positions (projectBlock d) (continuous_projectBlock d).measurable).symm

/-- Consecutive gaps from the ordered positions to the right of a Palm point at zero. -/
def gapPatch (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => y 0
  | k + 1 => y (k + 1) - y k

theorem continuous_gapPatch : Continuous gapPatch := by
  apply continuous_pi
  intro k
  cases k with
  | zero => exact continuous_apply 0
  | succ k => exact (continuous_apply (k + 1)).sub (continuous_apply k)

/-- Every coordinate uses the same initial occurrence j and its actual successors. -/
def actualGapPatch (j k : ℕ) : ℝ := positions (j + k) 0

theorem gapPatch_positions (j : ℕ) : gapPatch (positions j) = actualGapPatch j := by
  funext k
  cases k with
  | zero => simp [gapPatch, actualGapPatch]
  | succ k =>
    simp only [gapPatch, actualGapPatch, positions, Nat.add_zero, Nat.add_succ]
    ring

/-- Unencoded joint convergence of all consecutive forward gaps. -/
theorem actual_infiniteGapPatch_tendsto {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P) :
    Tendsto (fun N => labelLaw N actualGapPatch) atTop
      (𝓝 (P.map continuous_gapPatch.measurable.aemeasurable)) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (actual_infinitePositions_tendsto h) continuous_gapPatch
  apply ht.congr
  intro N
  exact (labelLaw_map N positions gapPatch continuous_gapPatch.measurable).trans
    (congrArg (labelLaw N) (funext gapPatch_positions))

/-- A continuous observation of the entire gap sequence can have a countable product as target. -/
theorem actual_observedGapPatch_tendsto {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P)
    (f : (ℕ → ℝ) → E) (hf : Continuous f) :
    Tendsto (fun N => labelLaw N (fun j => f (actualGapPatch j))) atTop
      (𝓝 ((P.map continuous_gapPatch.measurable.aemeasurable).map hf.measurable.aemeasurable)) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (actual_infiniteGapPatch_tendsto h) hf
  exact ht.congr fun N => labelLaw_map N actualGapPatch f hf.measurable

def encodePatch235 (g : ℕ → ℝ) (k : ℕ) : Circle × Circle := encode235 (g k)

theorem continuous_encodePatch235 : Continuous encodePatch235 :=
  continuous_pi fun k => continuous_encode235.comp (continuous_apply k)

/-- The complete signed contour and the 2/3, 5/3 observation encode every label in the patch. -/
theorem contour_infiniteGapPatch235_tendsto {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P)
    {A : ℝ} (hA : 0 < A) (hb : ActualZeroOrdinate.cutoff A = ∅) :
    Tendsto (fun N => labelLaw N (fun j k => contourObservation A (j + k))) atTop
      (𝓝 ((P.map continuous_gapPatch.measurable.aemeasurable).map
        continuous_encodePatch235.measurable.aemeasurable)) := by
  have ht := actual_observedGapPatch_tendsto h encodePatch235 continuous_encodePatch235
  apply ht.congr
  intro N
  apply congrArg (labelLaw N)
  funext j k
  exact (contourObservation_eq hA hb (j + k)).symm

/-- Read every prime coordinate relative to q at each labeled gap, on the same patch. -/
def primeGapRatios {ι : Type*} (q : Nat.Primes) (g : ι → ℝ) (k : ι) (p : Nat.Primes) : Circle :=
  ActualInfinitePrimeTorus.backwardPhase p q (g k)

theorem continuous_primeGapRatios {ι : Type*} (q : Nat.Primes) : Continuous (@primeGapRatios ι q) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro p
  have hc : Continuous (ActualInfinitePrimeTorus.backwardPhase p q) := by
    rw [funext (ActualInfinitePrimeTorus.backwardPhase_eq_exp p q)]
    fun_prop
  exact hc.comp (continuous_apply k)

/-- The two original observations are the p = 2 and p = 5 columns at base q = 3. -/
theorem encodePatch235_eq_primeGapRatios (g : ℕ → ℝ) (k : ℕ) :
    encodePatch235 g k = (primeGapRatios ⟨3, by decide⟩ g k ⟨2, by decide⟩,
      primeGapRatios ⟨3, by decide⟩ g k ⟨5, by decide⟩) := rfl

/-- Joint weak law over all forward gaps and all relative prime coordinates. -/
theorem actual_infinitePrimeGapRatios_tendsto {P : ProbabilityMeasure (ℕ → ℝ)}
    (h : GUESpacings P) (q : Nat.Primes) :
    Tendsto (fun N => labelLaw N (fun j => primeGapRatios q (actualGapPatch j))) atTop
      (𝓝 ((P.map continuous_gapPatch.measurable.aemeasurable).map
        (continuous_primeGapRatios q).measurable.aemeasurable)) :=
  actual_observedGapPatch_tendsto h (primeGapRatios q) (continuous_primeGapRatios q)

/-- info: 'RiemannResearch.Analysis.ThreePrimeFirstGap.contour_infiniteGapPatch235_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contour_infiniteGapPatch235_tendsto

end RiemannResearch.Analysis.ThreePrimeFirstGap
