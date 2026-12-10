import RiemannResearch.Analysis.PassageGridLawComparison
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Independent passage rows from one continuous Brownian path law

Use the compact-open Borel structure on physical paths. Each coordinate of
the product is the original path, and the last-passage field law is its
pushforward under the native parabolic normalization.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]

local instance : MeasurableSpace C(ℝ, ℝ) := borel _
local instance : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

omit [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] in
/-- The normalized passage field depends continuously on its finite array of paths. -/
theorem continuous_passage_rows (n : ℕ) :
    Continuous (RowCoupling.field K : RowCoupling.Rows n → C(K, ℝ)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let w := fun (q : RowCoupling.Rows n × K) (i : Fin n) (t : ℝ) => q.1 i t
  have hw (i : Fin n) : Continuous (fun q : (RowCoupling.Rows n × K) × ℝ => w q.1 i q.2) :=
    continuous_eval.comp
      (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have hp := continuous_passage w hw (fun q => RowCoupling.left n q.2.1.1)
    (fun q => RowCoupling.right n q.2.1.2) (by unfold RowCoupling.left; fun_prop)
    (by unfold RowCoupling.right; fun_prop)
  exact continuous_const.mul ((hp.sub continuous_const).sub (by fun_prop))

/-- The Brownian field used for calibration, built from independent path coordinates. -/
def productPassageLaw (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W] (n : ℕ) :
    ProbabilityMeasure C(K, ℝ) :=
  ⟨(Measure.pi (fun _ : Fin n => W)).map (RowCoupling.field K),
    Measure.isProbabilityMeasure_map (continuous_passage_rows K n).measurable.aemeasurable⟩

/-- A single genuine scalar Brownian path law supplies the entire independent
row certificate, including measurability and the law of the compact field. -/
def productBrownianRowsLaw (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ, ℝ)) => w ((t:ℝ)-1) - w (-1)) W) (n : ℕ) :
    BrownianRowsLaw K (Measure.pi (fun _ : Fin n => W)) n (productPassageLaw K W n) where
  v := id
  standard i := {
    hasLaw := fun I => (hW.hasLaw I).fun_comp (measurePreserving_eval (fun _ : Fin n => W) i).hasLaw
    cont := (measurePreserving_eval (fun _ : Fin n => W) i).quasiMeasurePreserving.ae hW.cont }
  independent := by
    let f := fun (w : C(ℝ, ℝ)) (t : ℝ≥0) => w ((t:ℝ)-1)-w (-1)
    have hf : Measurable f := measurable_pi_lambda _ fun t =>
      (continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable
    exact iIndepFun_pi (fun _ : Fin n => hf.aemeasurable)
  fieldMeas := (continuous_passage_rows K n).measurable.aemeasurable
  fieldLaw := rfl

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
