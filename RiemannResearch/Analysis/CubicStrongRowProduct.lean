import RiemannResearch.Analysis.NativeBrownianKMTProduct
import RiemannResearch.Analysis.ActualPrimeFieldAiryTransfer
import Mathlib.Probability.ProductMeasure

/-! # A single coupling for every height on the cubic schedule

Each positive row count has a finite KMT experiment. Their independent product
gives one sample space for the literal `CubicStrongRows` interface. Heights with
the same row count use the same experiment. The two marginals are the native
Haar walk and the independent Brownian last-passage field on the physical clock.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open Cells RowCoupling BrownianFiniteCrossing

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- Finite-rank data to pull back from the product coordinate. The row
count zero needs only the two measurable observables. -/
private structure RankRows {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) (n : ℕ)
    (law : ProbabilityMeasure C(K, ℝ)) (c : ℝ) where
  walk : Z → Rows n
  motion : Z → Rows n
  error : Fin n → Z → ℝ
  walkMeas : AEMeasurable (fun z => pair K (walk z)) Q
  motionMeas : AEMeasurable (fun z => pair K (motion z)) Q
  laws : 0 < n → (FieldLaws.haarFieldLaw (torusField K n (n^3) .decreasing) : Measure C(K, ℝ)) =
      Q.map (fun z => RowCoupling.field K (walk z)) ∧
    (law : Measure C(K, ℝ)) = Q.map (fun z => RowCoupling.field K (motion z))
  bounds : 0 < n →
    (∀ᵐ z ∂Q, ∀ i t, t ∈ Icc (-1 : ℝ) 2 → |walk z i t - motion z i t| ≤ error i z) ∧
    (∀ i, Integrable (error i) Q) ∧
    ∀ i, (∫ z, error i z ∂Q) ≤ c * Real.log (2 + ((n^3 : ℕ) : ℝ)) / Real.sqrt (n^3 : ℕ)

private def rankRowsOfMesh {Z : Type*} [MeasurableSpace Z] (Q : Measure Z)
    [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) {law : ProbabilityMeasure C(K, ℝ)}
    {A B : ℝ} (s : MeshCoupling Q K .decreasing n law A B) :
    RankRows K Q n law (A+B) := by
  let walk := fun z => scalarWalk (fun i => s.reward i z)
  have hread (i : Fin n) (k : ℕ) :
      AEMeasurable (fun z => readMesh (fun c => s.reward c z) i k) Q := by
    unfold readMesh
    split
    · exact s.rewardMeas _
    · exact aemeasurable_const
  have heval (i : Fin n) (t : ℝ) : AEMeasurable (fun z => walk z i t) Q := by
    change AEMeasurable (fun z => (∑ k ∈ Finset.range (3*n^3),
      readMesh (fun c => s.reward c z) i k * overlap (n^3) k t) / Real.sqrt (n^3 : ℕ)) Q
    exact (Finset.aemeasurable_fun_sum _ fun k _ => (hread i k).mul_const _).div_const _
  have hw : AEMeasurable (fun z => scalar (walk z)) Q :=
    (Finset.aemeasurable_fun_sum _ fun i _ => (heval i 2).sub (heval i (-1))).div_const _
  have hm (i : Fin n) : AEMeasurable (fun z => s.motion z i 2 - s.motion z i (-1)) Q := by
    have h := ((s.brownian i).hasLaw_eval 3).aemeasurable
    norm_num at h
    exact h
  refine {
    walk := walk
    motion := s.motion
    error := fun i z => s.gridError i z + s.bridgeError i z
    walkMeas := hw.prodMk ((continuous_scalarField K n (n^3)).measurable.comp_aemeasurable
      (aemeasurable_pi_lambda _ s.rewardMeas))
    motionMeas := ((Finset.aemeasurable_fun_sum _ fun i _ => hm i).div_const _).prodMk s.motionMeas
    laws := fun _ => ⟨(iid_reward_fieldLaw K n (n^3) .decreasing Q s.reward s.rewardMeas
      s.rewardIndep s.cellLaw).symm, s.motionLaw⟩
    bounds := ?_ }
  intro _
  refine ⟨?_, fun i => (s.gridInt i).add (s.bridgeInt i), ?_⟩
  · filter_upwards [s.gridBound, s.bridgeBound] with z hg hb i t ht
    exact interpolated_row_error (pow_pos hn 3) (readMesh (fun c => s.reward c z)) i
      (s.motion z i) (hg i) (hb i) ht
  · intro i
    rw [integral_add (s.gridInt i) (s.bridgeInt i)]
    exact (add_le_add (s.gridMean i) (s.bridgeMean i)).trans_eq (by ring)

local instance cubicProductPathMeasurable : MeasurableSpace C(ℝ, ℝ) := borel _
local instance cubicProductPathBorel : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

abbrev CubicRowExperiments := (n : ℕ) → Rows n × ScalarMesh n (n^3)

/-- Separate one-row KMT couplings at each finite rank suffice for one
strong coupling across every height. The scalar sample space may vary with rank. -/
theorem exists_cubicStrongRows_of_finite_kmt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {C D rate : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < rate)
    (hRows : ∀ n, 0 < n → Nonempty (ScalarKMTRow (μ n) (n^3) C D rate))
    (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ, ℝ)) => w ((t : ℝ) - 1) - w (-1)) W) :
    ∃ P : Measure CubicRowExperiments, IsProbabilityMeasure P ∧
      Nonempty (CubicStrongRows P K (cubicHaarField K .decreasing)
        (fun T => productPassageLaw K W (rows T))) := by
  classical
  let c := (2*C + (D/rate)/Real.log 2) + physicalBridgeConstant
  let Z := fun n => Rows n × ScalarMesh n (n^3)
  have hall (n : ℕ) : ∃ Q : Measure (Z n), IsProbabilityMeasure Q ∧
      Nonempty (RankRows K Q n (productPassageLaw K W n) c) := by
    by_cases hn : 0 < n
    · obtain ⟨row⟩ := hRows n hn
      obtain ⟨Q, hQ, _, _, t, _, _⟩ := productRowKMTAtMesh K hn row (productBrownianRowsLaw K W hW n)
      let _ := hQ
      exact ⟨Q, hQ, ⟨rankRowsOfMesh K Q hn (KMTAtMesh.toMeshCoupling K hn Q hC hD hr t)⟩⟩
    · refine ⟨Measure.dirac 0, inferInstance, ⟨{
        walk := fun _ => 0
        motion := fun _ => 0
        error := fun _ _ => 0
        walkMeas := aemeasurable_const
        motionMeas := aemeasurable_const
        laws := fun hp => (hn hp).elim
        bounds := fun hp => (hn hp).elim }⟩⟩
  choose Q hQ data using hall
  let _ : ∀ n, IsProbabilityMeasure (Q n) := hQ
  let d (n : ℕ) := (data n).some
  let P := Measure.infinitePi Q
  have π (n : ℕ) : MeasurePreserving (Function.eval n) P (Q n) :=
    measurePreserving_eval_infinitePi Q n
  refine ⟨P, inferInstance, ⟨{
    walk := fun T z => (d (rows T)).walk (z (rows T))
    motion := fun T z => (d (rows T)).motion (z (rows T))
    error := fun T i z => (d (rows T)).error i (z (rows T))
    constant := c
    measurable_walk := fun T => (d _).walkMeas.comp_quasiMeasurePreserving
      (π (rows T)).quasiMeasurePreserving
    measurable_motion := fun T => (d _).motionMeas.comp_quasiMeasurePreserving
      (π (rows T)).quasiMeasurePreserving
    laws := ?_
    bounds := ?_ }⟩⟩
  · filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0] with T hn
    let n := rows T
    have project (f : Z n → C(K, ℝ)) (hf : AEMeasurable f (Q n)) :
        (Q n).map f = P.map (fun z => f (z n)) := by
      have hp := π n
      rw [← hp.map_eq] at hf ⊢
      exact hf.map_map_of_aemeasurable hp.measurable.aemeasurable
    exact ⟨((d n).laws hn).1.trans (project _ (d n).walkMeas.snd),
      ((d n).laws hn).2.trans (project _ (d n).motionMeas.snd)⟩
  · filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0] with T hn
    let n := rows T
    obtain ⟨hb, hi, he⟩ := (d n).bounds hn
    refine ⟨(π n).quasiMeasurePreserving.ae hb, fun i => (π n).integrable_comp_of_integrable (hi i), ?_⟩
    intro i
    exact ((π n).hasLaw.integral_comp (hi i).aestronglyMeasurable).trans_le (he i)

/-- The scalar KMT theorem and a standard path law furnish the exact strong-row
hypothesis used by the three native marginals, simultaneously on one space. -/
theorem exists_cubicStrongRows_of_scalar_kmt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hkmt : KMTTheoremOneAt μ rewardLaw)
    (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ, ℝ)) => w ((t : ℝ) - 1) - w (-1)) W) :
    ∃ P : Measure CubicRowExperiments, IsProbabilityMeasure P ∧
      Nonempty (CubicStrongRows P K (cubicHaarField K .decreasing)
        (fun T => productPassageLaw K W (rows T))) := by
  obtain ⟨C, D, rate, hC, hD, hr, ⟨s⟩⟩ := hkmt kmtMomentConditions_rewardLaw
  exact exists_cubicStrongRows_of_finite_kmt K (Ω := fun _ => Ω) (fun _ => μ)
    hC hD hr (fun n hn => ⟨s.toScalarRow (pow_pos hn 3)⟩) W hW

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.exists_cubicStrongRows_of_scalar_kmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_cubicStrongRows_of_scalar_kmt

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
