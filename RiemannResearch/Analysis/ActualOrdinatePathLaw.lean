import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ActualCenteredConsecutiveGapPatch
import RiemannResearch.Analysis.ActualPrimeChronologicalHaar
import RiemannResearch.Analysis.ConsecutiveRatioGapLaw
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.UniformLabelLimits

/-!
# The joint law of the absolute ordinates at a uniformly chosen occurrence

The sample is the entire signed, chronologically ordered list, seen from one
random label. The coordinates are genuine ordinates on both sides of the root,
including occurrences outside the window used to select it. Position and gap
laws are pushforwards. Fixed prime observations determine the Borel law exactly
at finite height and have a diagonal prime-Haar weak limit on dyadic windows.
Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441, §5.2, specify
the unfolded position tests for a uniformly chosen occurrence.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualZeroOrdinate ActualInfinitePrimeTorus CompactGaugeOrbitLaw ThreePrimeFirstGap
open AriasRodgersHeight
open scoped RiemannResearch.Analysis.RatioChainHaar

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩

abbrev Path := ℤ → ℝ

/-- Absolute ordinates, including multiplicity, with no subtraction at the root. -/
def ordinates (j : ℕ) (r : ℤ) : ℝ := signedOrdinate ((j : ℤ) + r)

/-- One joint law for all offsets with common root uniform among b,...,b+M-1. -/
def law (b M : ℕ) : ProbabilityMeasure Path :=
  UniformLabels.law M (fun j => ordinates (b + j))

theorem map_law {E : Type*} [MeasurableSpace E] (b M : ℕ) {f : Path → E} (hf : Measurable f) :
    (law b M).map hf.aemeasurable = UniformLabels.law M (fun j => f (ordinates (b + j))) :=
  UniformLabels.map_law M _ hf

/-- Anchor the absolute positions only after forming the joint sample. -/
def anchor (c : ℝ) (x : Path) (r : ℤ) : ℝ := c * (x r - x 0)

theorem continuous_anchor (c : ℝ) : Continuous (anchor c) :=
  continuous_pi fun r => continuous_const.mul ((continuous_apply r).sub (continuous_apply 0))

theorem anchored_gap (c : ℝ) (x : Path) (r : ℤ) :
    centeredGapPatch (anchor c x) r = c * (x (r + 1) - x r) := by
  simp only [centeredGapPatch, anchor]
  ring

theorem gap_law_from_ordinates (b M : ℕ) (c : ℝ) :
    ((law b M).map (continuous_anchor c).measurable.aemeasurable).map
      continuous_centeredGapPatch.measurable.aemeasurable =
    UniformLabels.law M (fun j r => c * (ordinates (b + j) (r + 1) - ordinates (b + j) r)) := by
  rw [map_law b M (continuous_anchor c).measurable,
    UniformLabels.map_law M _ continuous_centeredGapPatch.measurable]
  exact congrArg (UniformLabels.law M) (funext fun j => funext fun r => anchored_gap c _ r)

/-- In a dyadic root window the unscaled ordinate at the origin already exceeds T. -/
theorem dyadic_root_gt (T : ℝ) (j : ℕ) : T < ordinates (Ncount 0 T + j) 0 := by
  simp only [ordinates, add_zero]
  change T < ordinate (Ncount 0 T + j)
  rw [← not_le, ordinate_le_iff_count]
  omega

/-- Unscaled real paths in the dyadic window escape at their root. -/
theorem dyadic_absolute_no_limit (Q : ProbabilityMeasure Path) :
    ¬ Tendsto (fun T : ℝ => law (Ncount 0 T) (InfiniteDyadicPrimePath.count T))
      atTop (𝓝 Q) := by
  intro h
  let U (n : ℕ) : Set Path := {x | x 0 < (n : ℝ)}
  have ho (n : ℕ) : IsOpen (U n) := isOpen_lt (continuous_apply 0) continuous_const
  have hzero (n : ℕ) : (Q : Measure Path) (U n) = 0 := by
    have hz : ∀ᶠ T : ℝ in atTop,
        (law (Ncount 0 T) (InfiniteDyadicPrimePath.count T) : Measure Path) (U n) = 0 := by
      filter_upwards [eventually_ge_atTop (n : ℝ)] with T hT
      let g (i : Fin ((InfiniteDyadicPrimePath.count T - 1) + 1)) :=
        ordinates (Ncount 0 T + i.val)
      have hg : Measurable g := Measurable.of_discrete
      change ((PMF.uniformOfFintype _).map g).toMeasure (U n) = 0
      rw [← PMF.toMeasure_map g _ hg, Measure.map_apply hg (ho n).measurableSet]
      have hempty : g ⁻¹' U n = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact (not_lt_of_ge (hT.trans (dyadic_root_gt T i.val).le)) hi
      rw [hempty, measure_empty]
    have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (ho n)
    rw [Filter.liminf_congr hz, Filter.liminf_const] at hl
    exact le_antisymm hl zero_le
  have hu : (⋃ n : ℕ, U n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (x 0)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hz := measure_iUnion_null hzero
  rw [hu, measure_univ] at hz
  exact one_ne_zero hz

def primePath (x : Path) (r : ℤ) : PrimeTorus := phasePoint (x r)

theorem continuous_primePath : Continuous primePath :=
  continuous_pi fun r => continuous_phasePoint.comp (continuous_apply r)

theorem measurableEmbedding_primePath : MeasurableEmbedding primePath := by
  apply continuous_primePath.measurableEmbedding
  intro x y he
  funext r
  have hr : phasePoint (x r) = phasePoint (y r) := congrFun he r
  apply backwardTriple_injective (orderedPrime_next 0).1 (orderedPrime_next 1).1
  simp only [backwardPhase, hr]

/-- All prime observations at the absolute ordinates identify the full real path law. -/
theorem primePath_law_eq_iff (μ ν : Measure Path) :
    μ.map primePath = ν.map primePath ↔ μ = ν :=
  measurableEmbedding_primePath.map_injective.eq_iff

section Coordinates
variable {E I K : Type*}

def select (r : K → I) (x : I → E) (i : K) : E := x (r i)

theorem continuous_select [TopologicalSpace E] (r : K → I) :
    Continuous (select (E := E) r) := continuous_pi fun i => continuous_apply (r i)

theorem measurable_select [MeasurableSpace E] (r : K → I) :
    Measurable (select (E := E) r) := measurable_pi_lambda _ fun i => measurable_pi_apply (r i)

def diagonal (I : Type*) [MeasurableSpace E] (Q : ProbabilityMeasure E) :
    ProbabilityMeasure (I → E) :=
  Q.map (f := fun x _ => x) (measurable_pi_lambda _ fun _ => measurable_id).aemeasurable

theorem select_diagonal [MeasurableSpace E] (r : K → I) (Q : ProbabilityMeasure E) :
    (diagonal I Q).map (measurable_select r).aemeasurable = diagonal K Q := by
  apply Subtype.ext
  change Measure.map (select r) (Measure.map (fun (x : E) (_ : I) => x) (Q : Measure E)) = _
  have hg : Measurable (fun (x : E) (_ : I) => x) := measurable_pi_lambda _ fun _ => measurable_id
  rw [Measure.map_map (measurable_select r) hg]
  rfl

end Coordinates

set_option maxHeartbeats 650000 in
-- Reindexing two countable product measures unfolds both measurable sampling maps.
/-- A forward finite-block diagonal law extends to a two-sided path. A fixed
shift restores any negative offsets and changes only boundary labels. -/
theorem twoSided_diagonal_of_forward_blocks {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b M : ℝ → ℕ) (mark : ℝ → ℝ → E) (Q : ProbabilityMeasure E)
    (hM : Tendsto M atTop atTop)
    (hforward : ∀ d (a : Fin (d + 1) → ℕ), Tendsto
      (fun T => UniformLabels.law (M T) (fun j i => mark T (ordinate (b T + j + a i))))
      atTop (𝓝 (diagonal (Fin (d + 1)) Q)))
    (hprefix : ∀ (μ : ℝ → ProbabilityMeasure (ℕ → E)) (ν : ProbabilityMeasure (ℕ → E)),
      (∀ d, Tendsto
        (fun T => (μ T).map (measurable_select (fun i : Fin (d + 1) => i.val)).aemeasurable)
        atTop (𝓝 (ν.map (measurable_select (fun i : Fin (d + 1) => i.val)).aemeasurable))) →
      Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun T => UniformLabels.law (M T) (fun j r => mark T (ordinates (b T + j) r)))
      atTop (𝓝 (diagonal ℤ Q)) := by
  let e := Equiv.intEquivNat
  let μ (T : ℝ) := UniformLabels.law (M T)
    (fun j n => mark T (ordinates (b T + j) (e.symm n)))
  have hen : Tendsto μ atTop (𝓝 (diagonal ℕ Q)) := by
    apply hprefix
    intro d
    rw [select_diagonal]
    let r : Fin (d + 1) → ℤ := fun i => e.symm i.val
    let shift := Finset.univ.sup fun i => (-(r i)).toNat
    let a (i : Fin (d + 1)) := ((shift : ℤ) + r i).toNat
    have ha (i : Fin (d + 1)) : (a i : ℤ) = (shift : ℤ) + r i := by
      have hle : (-(r i)).toNat ≤ shift := Finset.le_sup (f := fun k => (-(r k)).toNat)
        (Finset.mem_univ i)
      dsimp [a]
      omega
    let obs (T : ℝ) (j : ℕ) (i : Fin (d + 1)) := mark T (ordinates (b T + j) (r i))
    have hshift : Tendsto (fun T => UniformLabels.law (M T) (fun j => obs T (j + shift)))
        atTop (𝓝 (diagonal (Fin (d + 1)) Q)) := by
      apply (hforward d a).congr
      intro T
      apply congrArg (UniformLabels.law (M T))
      funext j i
      apply congrArg (mark T)
      have he : ((b T + (j + shift) : ℕ) : ℤ) + r i = ((b T + j + a i : ℕ) : ℤ) := by
        push_cast
        rw [ha]
        ring
      change ordinate (b T + j + a i) = signedOrdinate _
      rw [he]
      rfl
    apply ((UniformLabels.shift_iff obs shift hM).1 hshift).congr
    intro T
    exact (UniformLabels.map_law (M T)
      (fun j n => mark T (ordinates (b T + j) (e.symm n)))
      (measurable_select (E := E) (fun i : Fin (d + 1) => i.val))).symm
  have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hen
    (continuous_select (E := E) (fun k : ℤ => e k))
  rw [select_diagonal] at hr
  apply hr.congr
  intro T
  dsimp only [μ]
  rw [UniformLabels.map_law (M T) _ (measurable_select (E := E) (fun k : ℤ => e k))]
  apply congrArg (UniformLabels.law (M T))
  funext j k
  simp [select]

/-- All fixed prime coordinates at all signed offsets in a dyadic root window
converge jointly to a single Haar prime vector repeated at every offset. -/
theorem dyadic_primePath_tendsto :
    Tendsto (fun T : ℝ => (law (Ncount 0 T) (InfiniteDyadicPrimePath.count T)).map
      continuous_primePath.measurable.aemeasurable)
      atTop (𝓝 (diagonal ℤ primeHaar)) := by
  let : MetricSpace PrimeTorus := TopologicalSpace.metrizableSpaceMetric PrimeTorus
  have hf (d : ℕ) (a : Fin (d + 1) → ℕ) : Tendsto
      (fun T : ℝ => UniformLabels.law (InfiniteDyadicPrimePath.count T)
        (fun j i => phasePoint (ordinate (Ncount 0 T + j + a i))))
      atTop (𝓝 (diagonal (Fin (d + 1)) primeHaar)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      InfiniteDyadicPrimePath.empiricalPath_tendsto (continuous_select (E := PrimeTorus) a)
    have he : InfiniteDyadicPrimePath.limitPath.map (measurable_select a).aemeasurable =
        diagonal (Fin (d + 1)) primeHaar := select_diagonal a primeHaar
    rw [he] at h
    apply h.congr
    intro T
    exact UniformLabels.map_law _ _ (measurable_select a)
  have h := twoSided_diagonal_of_forward_blocks (fun T => Ncount 0 T)
    InfiniteDyadicPrimePath.count (fun _ => phasePoint) primeHaar
    InfiniteDyadicPrimePath.count_atTop hf InfiniteDyadicPrimePath.tendsto_of_prefix_laws
  exact h.congr fun T => (map_law _ _ continuous_primePath.measurable).symm

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.dyadic_absolute_no_limit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_absolute_no_limit

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.primePath_law_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primePath_law_eq_iff

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.dyadic_primePath_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_primePath_tendsto

end RiemannResearch.Analysis.ActualOrdinatePath
