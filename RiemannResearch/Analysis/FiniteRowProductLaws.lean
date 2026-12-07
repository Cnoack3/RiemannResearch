/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimePassageScalarMeshLaw

/-! # Independent copies of one finite increment row

The nested product of finite row laws agrees with the product over all cells.
This permits the one-dimensional KMT coupling and the Brownian grid to live
on separate probability spaces.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.FiniteRowProductLaws

variable {I J E Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace E] [MeasurableSpace Ω]

def flatten (x : I → J → E) (c : I × J) := x c.1 c.2

theorem measurable_flatten : Measurable (flatten (I:=I) (J:=J) (E:=E)) :=
  measurable_pi_lambda _ fun c => (measurable_pi_apply c.2).comp (measurable_pi_apply c.1)

theorem map_flatten (ν : Measure E) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : I => Measure.pi (fun _ : J => ν))).map flatten =
      Measure.pi (fun _ : I × J => ν) := by
  classical
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [Measure.map_apply measurable_flatten (.univ_pi hS)]
  have hp : (flatten (I:=I) (J:=J) (E:=E)) ⁻¹' (univ.pi S) =
      univ.pi (fun i : I => univ.pi (fun j : J => S (i,j))) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,flatten]
    constructor
    · intro h i j
      exact h (i,j)
    · intro h c
      exact h c.1 c.2
  rw [hp,Measure.pi_pi]
  simp only [Measure.pi_pi,Fintype.prod_prod_type]

/-- Equality of matrix marginals from independence of entire row vectors
and the finite product law inside each row. -/
theorem flat_matrix_law (μ : Measure Ω) (ν : Measure E) [IsProbabilityMeasure ν]
    (R : I → Ω → J → E) (hr : ∀ i, AEMeasurable (R i) μ) (hind : iIndepFun R μ)
    (hlaw : ∀ i, μ.map (R i) = Measure.pi (fun _ : J => ν)) :
    μ.map (fun ω (c : I × J) => R c.1 ω c.2) = Measure.pi (fun _ : I × J => ν) := by
  let B := fun ω i => R i ω
  have hb : AEMeasurable B μ := aemeasurable_pi_lambda _ hr
  have hmap : μ.map B = Measure.pi (fun _ : I => Measure.pi (fun _ : J => ν)) := by
    simpa only [B,hlaw] using iIndepFun.map_fun_eq_pi_map hr hind
  change μ.map (flatten ∘ B) = _
  rw [← measurable_flatten.aemeasurable.map_map_of_aemeasurable hb,hmap,map_flatten]

/-- Replicating one finite row on independent product coordinates. -/
theorem independent_copies_matrix_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure E) [IsProbabilityMeasure ν] (X : J → Ω → E) (hX : ∀ j, AEMeasurable (X j) μ)
    (hI : iIndepFun X μ) (hL : ∀ j, μ.map (X j) = ν) :
    (Measure.pi (fun _ : I => μ)).map (fun ω (c : I × J) => X c.2 (ω c.1)) =
      Measure.pi (fun _ : I × J => ν) := by
  let A := fun ω j => X j ω
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ hX
  have hrow : μ.map A = Measure.pi fun _ : J => ν := by
    simpa only [A,hL] using iIndepFun.map_fun_eq_pi_map hX hI
  let R := fun (i : I) (ω : I → Ω) => A (ω i)
  have heval (i : I) := measurePreserving_eval (fun _ : I => μ) i
  apply flat_matrix_law _ ν R
  · exact fun i => hA.comp_quasiMeasurePreserving (heval i).quasiMeasurePreserving
  · exact iIndepFun_pi fun (_ : I) => hA
  · intro i
    change (Measure.pi (fun _ : I => μ)).map (A ∘ Function.eval i) = _
    calc
      _ = ((Measure.pi (fun _ : I => μ)).map (Function.eval i)).map A :=
        (show AEMeasurable A ((Measure.pi (fun _ : I => μ)).map (Function.eval i)) by
          rwa [(heval i).map_eq]).map_map_of_aemeasurable (heval i).measurable.aemeasurable |>.symm
      _ = _ := by rw [(heval i).map_eq,hrow]

end RiemannResearch.Analysis.FiniteRowProductLaws
