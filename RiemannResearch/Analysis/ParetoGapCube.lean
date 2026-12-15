import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Probability.CompactMomentConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin

/-!
# Integer Laplace tests on two-sided nonnegative paths

Source: the compact cube argument in §3 of the supplied Pareto gap note.
The separation proof adapts CompactCharacter.characters_dense from
InfiniteTorusCharacters. Repeated letters encode arbitrary integer weights.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapCube
open ActualOrdinatePath
abbrev Cube := ℤ → Set.Icc (0 : ℝ) 1

def coord (i : ℤ) : C(Cube, ℂ) :=
  ⟨fun x => ((x i : ℝ) : ℂ), by fun_prop⟩

def monomial : List ℤ → C(Cube, ℂ)
  | [] => 1
  | i :: s => coord i * monomial s

@[simp] theorem monomial_nil : monomial [] = 1 := rfl

theorem monomial_append (s t : List ℤ) : monomial (s ++ t) = monomial s * monomial t := by
  induction s with
  | nil => simp
  | cons a s ih => simp [monomial, ih, mul_assoc]

theorem star_monomial (s : List ℤ) : star (monomial s) = monomial s := by
  ext x
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [monomial, ContinuousMap.star_apply, ContinuousMap.mul_apply, star_mul] at *
    rw [ih]
    simp [coord, mul_comm]

def polynomials : StarSubalgebra ℂ C(Cube, ℂ) where
  carrier := Submodule.span ℂ (Set.range monomial)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := Submodule.subset_span ⟨[], rfl⟩
  algebraMap_mem' c := by
    simpa only [SetLike.mem_coe, monomial_nil, Algebra.algebraMap_eq_smul_one] using
      (Submodule.span ℂ (Set.range monomial)).smul_mem c
        (Submodule.subset_span ⟨[], rfl⟩)
  mul_mem' := by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨s,rfl⟩ := hf
        induction hg using Submodule.span_induction with
        | mem g hg =>
            obtain ⟨t,rfl⟩ := hg
            exact Submodule.subset_span ⟨s ++ t, monomial_append s t⟩
        | zero => simp
        | add g h hg hh ig ih =>
            simpa only [SetLike.mem_coe, monomial_nil, mul_add] using
              Submodule.add_mem _ ig ih
        | smul c g hg ig =>
            simpa only [SetLike.mem_coe, monomial_nil, mul_smul_comm] using
              Submodule.smul_mem _ c ig
    | zero => simp
    | add f h hf hh ihf ihh =>
            simpa only [SetLike.mem_coe, monomial_nil, add_mul] using
              Submodule.add_mem _ ihf ihh
    | smul c f hf ih =>
            simpa only [SetLike.mem_coe, monomial_nil, smul_mul_assoc] using
              Submodule.smul_mem _ c ih
  star_mem' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨s,rfl⟩ := hf
        exact Submodule.subset_span ⟨s, (star_monomial s).symm⟩
    | zero => simp
    | add f g hf hg ihf ihg =>
            simpa only [SetLike.mem_coe, monomial_nil, star_add] using
              Submodule.add_mem _ ihf ihg
    | smul c f hf ih =>
            simpa only [SetLike.mem_coe, monomial_nil, star_smul] using
              Submodule.smul_mem _ (star c) ih

theorem polynomials_separate : (polynomials).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
  refine ⟨monomial [i], ⟨monomial [i], Submodule.subset_span ⟨[i],rfl⟩,rfl⟩, ?_⟩
  simpa [monomial, coord, Subtype.ext_iff] using hi

theorem monomials_dense :
    (Submodule.span ℂ (Set.range monomial)).topologicalClosure = ⊤ := by
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (polynomials) polynomials_separate
  exact congrArg (fun A : StarSubalgebra ℂ C(Cube, ℂ) => A.toSubalgebra.toSubmodule) h


def nonneg (x : Path) := ∀ i, 0 ≤ x i

def cube (x : Path) (i : ℤ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-(max 0 (x i))), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩

theorem cube_cont : Continuous cube := by
  apply continuous_pi
  intro i
  unfold cube
  fun_prop

def unpack (z : Cube) (i : ℤ) := -Real.log (z i)

theorem unpack_cube {x : Path} (hx : nonneg x) : unpack (cube x) = x := by
  funext i
  simp [unpack, cube, max_eq_right (hx i)]

theorem unpack_cont (x : Path) : ContinuousAt unpack (cube x) := by
  apply continuousAt_pi.mpr
  intro i
  have h : Continuous (fun z : Cube => (z i : ℝ)) := by fun_prop
  exact (h.continuousAt.log (Real.exp_pos (-(max 0 (x i)))).ne').neg

def push (P : ProbabilityMeasure Path) : ProbabilityMeasure Cube :=
  P.map cube_cont.measurable.aemeasurable

theorem preimage_open (P : ProbabilityMeasure Path) (hp : ∀ᵐ x ∂(P : Measure Path), nonneg x)
    {G : Set Path} (hg : IsOpen G) :
    (push P : Measure Cube) (interior (unpack ⁻¹' G)) = (P : Measure Path) G := by
  rw [push, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply cube_cont.measurable isOpen_interior.measurableSet]
  apply measure_congr
  filter_upwards [hp] with x hx
  apply propext
  change cube x ∈ interior (unpack ⁻¹' G) ↔ x ∈ G
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro h
    have hu := mem_of_mem_nhds h
    change unpack (cube x) ∈ G at hu
    rwa [unpack_cube hx] at hu
  · intro h
    exact (unpack_cont x) (hg.mem_nhds (by rwa [unpack_cube hx]))

def lap (s : List ℤ) (x : Path) := Real.exp (-((s.map x).sum))

theorem mono_cube (s : List ℤ) {x : Path} (hx : nonneg x) :
    monomial s (cube x) = (lap s x : ℂ) := by
  induction s with
  | nil => simp [lap]
  | cons i s ih =>
    rw [monomial, ContinuousMap.mul_apply, ih]
    simp [coord, lap, cube, max_eq_right (hx i), Real.exp_add, mul_comm]

theorem push_integral (P : ProbabilityMeasure Path) (hp : ∀ᵐ x ∂(P : Measure Path), nonneg x)
    (s : List ℤ) :
    (∫ z, monomial s z ∂push P) = ((∫ x, lap s x ∂(P : Measure Path) : ℝ) : ℂ) := by
  rw [push, ProbabilityMeasure.toMeasure_map,
    integral_map cube_cont.measurable.aemeasurable (monomial s).continuous.aestronglyMeasurable,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  exact mono_cube s hx

theorem tendsto_of_laplace {P : ℕ → ProbabilityMeasure Path} {Q : ProbabilityMeasure Path}
    (hp : ∀ᶠ n in atTop, ∀ᵐ x ∂(P n : Measure Path), nonneg x)
    (hq : ∀ᵐ x ∂(Q : Measure Path), nonneg x)
    (h : ∀ s : List ℤ, Tendsto (fun n => ∫ x, lap s x ∂P n) atTop
      (𝓝 (∫ x, lap s x ∂Q))) :
    Tendsto P atTop (𝓝 Q) := by
  have hc : Tendsto (fun n => push (P n)) atTop (𝓝 (push Q)) := by
    apply ProbabilityMeasure.tendsto_of_dense_test_integrals monomial monomials_dense
    intro s
    rw [push_integral Q hq]
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (h s)).congr'
    filter_upwards [hp] with n hn
    exact (push_integral _ hn s).symm
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hg
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hc
    (isOpen_interior (s := unpack ⁻¹' G))
  rw [preimage_open _ hq hg] at hl
  exact hl.trans (liminf_le_liminf (hp.mono fun n hn => (preimage_open _ hn hg).le))

end RiemannResearch.Analysis.GapCube
