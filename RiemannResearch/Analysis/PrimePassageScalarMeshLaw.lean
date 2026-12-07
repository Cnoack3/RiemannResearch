/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimePassageHaarIncrements
import RiemannResearch.Analysis.PrimePassageFieldLaws
import RiemannResearch.Analysis.PassageRowCoupling

/-! # Finite scalar reward laws for the original prime passage

Equality of the joint reward laws is enough for the Haar-field marginal in a
KMT coupling. No random phases need to be reconstructed from their cosines.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.Cells
open PrimeOrbitCosine PrimeTorusHaar PoissonHaar
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

abbrev ScalarMesh (n m : ℕ) := Fin n × Fin (3*m) → ℝ

def rewardLaw : Measure ℝ := (AddCircle.haarAddCircle (T:=1)).map haarReward

instance : IsProbabilityMeasure rewardLaw :=
  Measure.isProbabilityMeasure_map haarReward.continuous.measurable.aemeasurable

def readMesh {n m : ℕ} (a : ScalarMesh n m) (i : Fin n) (r : ℕ) : ℝ :=
  if h : r<3*m then a (i,⟨r,h⟩) else 0

def scalarWalk {n m : ℕ} (a : ScalarMesh n m) : RowCoupling.Rows n :=
  fun i => ⟨Cells.row m (readMesh a) i,continuous_row m _ i⟩

def scalarField (K : Set (ℝ × ℝ)) [CompactSpace K] (n m : ℕ) (a : ScalarMesh n m) : C(K,ℝ) :=
  endpointField K m (readMesh a)

theorem field_scalarWalk (K : Set (ℝ × ℝ)) [CompactSpace K] {n m : ℕ} (a : ScalarMesh n m) :
    RowCoupling.field K (scalarWalk a) = scalarField K n m a := rfl

theorem continuous_scalarField (K : Set (ℝ × ℝ)) [CompactSpace K] (n m : ℕ) :
    Continuous (scalarField K n m) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let w := fun (q : ScalarMesh n m × K) (i : Fin n) => Cells.row m (readMesh q.1) i
  have hw (i : Fin n) : Continuous (fun q : (ScalarMesh n m × K) × ℝ => w q.1 i q.2) := by
    dsimp only [w,Cells.row]
    apply Continuous.div_const
    apply continuous_finsetSum
    intro r hr
    have h : r<3*m := Finset.mem_range.mp hr
    simp only [readMesh,dif_pos h]
    exact ((continuous_apply (i,(⟨r,h⟩ : Fin (3*m)))).comp (continuous_fst.comp continuous_fst)).mul
      ((show Continuous (overlap m r) by unfold overlap; fun_prop).comp continuous_snd)
  have hp := continuous_passage w hw (fun q : ScalarMesh n m × K => SharedArray.left n q.2.1.1)
    (fun q : ScalarMesh n m × K => SharedArray.right n q.2.1.2) (by unfold SharedArray.left; fun_prop)
    (by unfold SharedArray.right; fun_prop)
  exact continuous_const.mul ((hp.sub continuous_const).sub (by fun_prop))

def haarArray (n m : ℕ) (o : RowOrder) (x : PhaseTorus n m) : ScalarMesh n m :=
  fun c => haarMeshReward n m o c x

theorem measurable_haarArray (n m : ℕ) (o : RowOrder) : Measurable (haarArray n m o) := by
  exact measurable_pi_lambda _ fun c =>
    haarReward.continuous.measurable.comp (measurable_pi_apply (cellPrimeEquiv n m o c))

theorem haarArray_map (n m : ℕ) (o : RowOrder) :
    (haar (firstPrimes (dimension n m))).map (haarArray n m o) =
      Measure.pi (fun _ : Fin n × Fin (3*m) => rewardLaw) := by
  have hmeas (c : Fin n × Fin (3*m)) : AEMeasurable (haarMeshReward n m o c)
      (haar (firstPrimes (dimension n m))) :=
    (haarReward.continuous.measurable.comp (measurable_pi_apply (cellPrimeEquiv n m o c))).aemeasurable
  have h := iIndepFun.map_fun_eq_pi_map hmeas (iIndepFun_haarMeshReward n m o)
  unfold haarArray rewardLaw
  simpa only [law_haarMeshReward] using h

/-- Any coupling whose real rewards are independent and have the one-cell law
therefore has exactly the original product-Haar compact-field marginal. -/
theorem iid_reward_fieldLaw (K : Set (ℝ × ℝ)) [CompactSpace K]
    [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)] (n m : ℕ) (o : RowOrder)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (z : (Fin n × Fin (3*m)) → Ω → ℝ)
    (hz : ∀ c, AEMeasurable (z c) μ) (hi : iIndepFun z μ)
    (hlaw : ∀ c, μ.map (z c) = rewardLaw) :
    μ.map (fun ω => scalarField K n m (fun c => z c ω)) =
      (FieldLaws.haarFieldLaw (torusField K n m o) : Measure C(K,ℝ)) := by
  let f := scalarField K n m
  let A := fun ω c => z c ω
  have hf : Measurable f := (continuous_scalarField K n m).measurable
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ hz
  have hm : μ.map A = (haar (firstPrimes (dimension n m))).map (haarArray n m o) := by
    rw [haarArray_map]
    simpa only [A,hlaw] using iIndepFun.map_fun_eq_pi_map hz hi
  change μ.map (f ∘ A) = _
  rw [← hf.aemeasurable.map_map_of_aemeasurable hA,hm,Measure.map_map hf (measurable_haarArray n m o)]
  rfl

end RiemannResearch.Analysis.PrimePhasePassage.Cells
