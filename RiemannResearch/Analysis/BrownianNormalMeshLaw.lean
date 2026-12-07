/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FiniteRowProductLaws
import RiemannResearch.Analysis.PhysicalBrownianMeshError

/-! # The standardized Gaussian grid of the Brownian passage

The integer-clock increments of each standardized row are independent standard
normals. Independence of whole Brownian rows then identifies the joint grid law.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal
namespace RiemannResearch.Analysis.BrownianFiniteCrossing
open PrimePhasePassage.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def unitStep {q : ℕ} (P : ℝ≥0 → Ω → ℝ) (j : Fin q) (ω : Ω) : ℝ :=
  P ((j:ℕ)+1) ω - P (j:ℕ) ω

theorem unitStep_joint_law {q : ℕ} {P : ℝ≥0 → Ω → ℝ} (hP : IsPreBrownianReal P μ) :
    μ.map (fun ω (j : Fin q) => unitStep P j ω) = Measure.pi (fun _ : Fin q => gaussianReal 0 1) := by
  let t (k : Fin (q+1)) := ((k:ℕ):ℝ≥0)
  have ht : Monotone t := fun i j h => by
    change ((i:ℕ):ℝ≥0) ≤ ((j:ℕ):ℝ≥0)
    exact_mod_cast (show (i:ℕ) ≤ (j:ℕ) from h)
  have hI : iIndepFun (unitStep (q:=q) P) μ := by
    unfold unitStep
    simpa only [t,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] using
      hP.hasIndepIncrements q t ht
  have hL (j : Fin q) : HasLaw (unitStep P j) (gaussianReal 0 1) μ := by
    let t : ℝ≥0 := (j:ℕ)
    have he : nndist (t+1).1 t.1 = 1 := by
      apply NNReal.eq
      change |((t:ℝ) + 1) - t| = 1
      simp
    change HasLaw (P (t+1) - P t) (gaussianReal 0 1) μ
    simpa only [he] using hP.hasLaw_sub (t+1) t
  have hh := iIndepFun.map_fun_eq_pi_map (fun j => (hL j).aemeasurable) hI
  simpa only [fun j => (hL j).map_eq] using hh

def normalizedCell {m : ℕ} (v : Ω → C(ℝ,ℝ)) (r : Fin (3*m)) (ω : Ω) : ℝ :=
  Real.sqrt m*(v ω (meshTime m ((r:ℕ)+1))-v ω (meshTime m r))

private def sampleStep (m : ℕ) (p : ℝ≥0 → ℝ) (r : Fin (3*m)) : ℝ :=
  Real.sqrt m * (p ((m:ℝ≥0)⁻¹*(((r:ℕ):ℝ≥0)+1)) - p ((m:ℝ≥0)⁻¹*(r:ℕ)))

private theorem sampleStep_measurable (m : ℕ) : Measurable (sampleStep m) :=
  measurable_pi_lambda _ fun r => measurable_const.mul
    ((measurable_pi_apply _).sub (measurable_pi_apply _))

private theorem elapsed_mesh (m k : ℕ) : (((m:ℝ≥0)⁻¹*(k:ℕ):ℝ≥0):ℝ)-1 = meshTime m k := by
  simp only [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_natCast,meshTime,div_eq_mul_inv]
  ring

private theorem centered_sampleStep (m : ℕ) (v : Ω → C(ℝ,ℝ)) (ω : Ω) (r : Fin (3*m)) :
    sampleStep m (fun t => v ω ((t:ℝ)-1)-v ω (-1)) r = normalizedCell v r ω := by
  unfold sampleStep normalizedCell
  dsimp only
  rw [← Nat.cast_add_one,elapsed_mesh,elapsed_mesh,sub_sub_sub_cancel_right]

theorem normalizedCell_row_law {m : ℕ} (hm : 0<m) (v : Ω → C(ℝ,ℝ))
    (hv : IsBrownianReal (fun (t : ℝ≥0) ω => v ω ((t:ℝ)-1)-v ω (-1)) μ) :
    μ.map (fun ω r => normalizedCell (m:=m) v r ω) =
      Measure.pi (fun _ : Fin (3*m) => gaussianReal 0 1) := by
  let d := (m:ℝ≥0)⁻¹
  have hm0 : (m:ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
  have hd : d≠0 := inv_ne_zero hm0
  have hs : (Real.sqrt (d:ℝ))⁻¹ = Real.sqrt (m:ℝ) := by simp [d,Real.sqrt_inv]
  have hb := (hv.smul hd).toIsPreBrownianReal
  apply Eq.trans _ (unitStep_joint_law (q:=3*m) hb)
  congr 1
  funext ω r
  rw [← centered_sampleStep m v ω r]
  unfold unitStep sampleStep
  rw [hs]
  ring

/-- All cells have the exact independent standard normal law on the physical mesh. -/
theorem normalizedCell_matrix_law {n m : ℕ} (hm : 0<m) (v : Ω → PrimePhasePassage.RowCoupling.Rows n)
    (hv : ∀ i, IsBrownianReal (fun (t : ℝ≥0) ω => v ω i ((t:ℝ)-1)-v ω i (-1)) μ)
    (hi : iIndepFun (fun (i : Fin n) ω (t : ℝ≥0) => v ω i ((t:ℝ)-1)-v ω i (-1)) μ) :
    μ.map (fun ω (c : Fin n × Fin (3*m)) => normalizedCell (fun a => v a c.1) c.2 ω) =
      Measure.pi (fun _ : Fin n × Fin (3*m) => gaussianReal 0 1) := by
  let R := fun (i : Fin n) ω (r : Fin (3*m)) => normalizedCell (fun a => v a i) r ω
  have he (i : Fin n) : R i = sampleStep m ∘ (fun ω (t : ℝ≥0) => v ω i ((t:ℝ)-1)-v ω i (-1)) := by
    funext ω r
    exact (centered_sampleStep m (fun a => v a i) ω r).symm
  have herr (i : Fin n) : AEMeasurable (R i) μ := by
    apply aemeasurable_pi_lambda
    intro r
    apply AEMeasurable.congr _ (Filter.Eventually.of_forall fun ω => centered_sampleStep m (fun a => v a i) ω r)
    exact aemeasurable_const.mul (((hv i).toIsPreBrownianReal.aemeasurable _).sub
      ((hv i).toIsPreBrownianReal.aemeasurable _))
  have hind : iIndepFun R μ := by
    have h := hi.comp (fun (_ : Fin n) => sampleStep m) (fun _ => sampleStep_measurable m)
    simpa only [← he] using h
  exact FiniteRowProductLaws.flat_matrix_law μ (gaussianReal 0 1) R herr hind
    (fun i => normalizedCell_row_law hm (fun a => v a i) (hv i))

end RiemannResearch.Analysis.BrownianFiniteCrossing
