/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PassageGridPartialSums
import RiemannResearch.Analysis.SparsePrimeCellPaperCouplings

/-! # One-row KMT and Brownian comparison through a common Gaussian mesh law -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open Cells BrownianFiniteCrossing FiniteRowProductLaws PrimeOrbitCosine PrimeTorusHaar
open RowCoupling (Rows)

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)]
  [SecondCountableTopology C(K,ℝ)]

def gridLaw (n m : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] : ProbabilityMeasure C(K,ℝ) :=
  ⟨(Measure.pi (fun _ : Fin n × Fin (3*m) => ν)).map (scalarField K n m),
    Measure.isProbabilityMeasure_map (continuous_scalarField K n m).measurable.aemeasurable⟩

theorem gridLaw_of_matrix {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (A : Ω → ScalarMesh n m) (hA : AEMeasurable A μ)
    (hmat : μ.map A = Measure.pi (fun _ : Fin n × Fin (3*m) => ν)) :
    μ.map (fun ω => RowCoupling.field K (scalarWalk (A ω))) = (gridLaw K n m ν : Measure C(K,ℝ)) := by
  change μ.map (scalarField K n m ∘ A) = _
  rw [← (continuous_scalarField K n m).measurable.aemeasurable.map_map_of_aemeasurable hA,hmat]
  rfl

theorem rewardGridLaw_eq_haar (n m : ℕ) (o : RowOrder) :
    gridLaw K n m rewardLaw = FieldLaws.haarFieldLaw (torusField K n m o) := by
  apply Subtype.ext
  exact (gridLaw_of_matrix K rewardLaw (haarArray n m o) (measurable_haarArray n m o).aemeasurable
    (haarArray_map n m o)).symm

/-- Apply the row comparison to two arbitrary ensembles and their actual
field pushforwards. Each invocation uses just one probability space. -/
theorem field_test_row_error {n m : ℕ} (hn : 0<n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w v : Ω → Rows n) (e : Fin n → Ω → ℝ)
    (hw : AEMeasurable (fun ω => RowCoupling.field K (w ω)) μ)
    (hv : AEMeasurable (fun ω => RowCoupling.field K (v ω)) μ)
    (hclock : ∀ z : K, -1≤RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1≤RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2≤2)
    (herr : ∀ᵐ ω ∂μ, ∀ i t, t ∈ Icc (-1:ℝ) 2 → |w ω i t-v ω i t| ≤ e i ω)
    (hi : ∀ i, Integrable (e i) μ) {A : ℝ} (hmean : ∀ i, (∫ ω, e i ω ∂μ) ≤
      A*Real.log (2+(m:ℝ))/Real.sqrt m)
    (f : C(K,ℝ) → ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) (hb : ∃ M, ∀ x y, dist (f x) (f y) ≤ M) :
    |(∫ x, f x ∂(μ.map fun ω => RowCoupling.field K (w ω))) -
      ∫ x, f x ∂(μ.map fun ω => RowCoupling.field K (v ω))| ≤ 2*(L:ℝ)*A*brownianError n m := by
  let g := fun z : ℝ × C(K,ℝ) => f z.2
  have hg : LipschitzWith L g := by
    simpa only [g,Function.comp_def,mul_one] using hL.comp LipschitzWith.prod_snd
  obtain ⟨M,hM⟩ := hb
  have int (u : Ω → C(K,ℝ)) (hu : AEMeasurable u μ) : Integrable (fun ω => f (u ω)) μ := by
    apply (integrable_const (M+|f 0|)).mono' (hL.continuous.measurable.comp_aemeasurable hu).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    calc
      |f (u ω)| = |(f (u ω)-f 0)+f 0| := by rw [sub_add_cancel]
      _ ≤ M+|f 0| := (abs_add_le _ _).trans
        (add_le_add (by simpa only [Real.dist_eq] using hM (u ω) 0) le_rfl)
  rw [integral_map hw hL.continuous.aestronglyMeasurable,integral_map hv hL.continuous.aestronglyMeasurable]
  exact (RowCoupling.integral_pair_test_le K hn w v e hclock herr hi g hg (int _ hw) (int _ hv)).trans
    (RowCoupling.kmt_row_budget hn L (fun i => ∫ ω, e i ω ∂μ) hmean)

def maxPartial {Ω : Type*} {q : ℕ} (X G : Fin q → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ k : Fin (q+1), |«prefix» (fun j => X j ω) k-«prefix» (fun j => G j ω) k|

theorem prefix_le_maxPartial {Ω : Type*} {q : ℕ} (X G : Fin q → Ω → ℝ) (ω : Ω)
    {k : ℕ} (hk : k≤q) : |«prefix» (fun j => X j ω) k-«prefix» (fun j => G j ω) k| ≤ maxPartial X G ω :=
  le_ciSup (Set.finite_range (fun k : Fin (q+1) => |«prefix» (fun j => X j ω) k -
    «prefix» (fun j => G j ω) k|)).bddAbove (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (q+1))

theorem maxPartial_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℕ}
    (X G : Fin q → Ω → ℝ) (hX : ∀ j, AEMeasurable (X j) μ) (hG : ∀ j, AEMeasurable (G j) μ) :
    AEMeasurable (maxPartial X G) μ := by
  have hp (V : Fin q → Ω → ℝ) (hV : ∀ j, AEMeasurable (V j) μ) (k : ℕ) :
      AEMeasurable (fun ω => «prefix» (fun j => V j ω) k) μ := by
    have hc : Continuous (fun z : Fin q → ℝ => «prefix» z k) := by
      unfold «prefix»
      apply continuous_finsetSum
      intro r _
      by_cases h : r<q
      · simpa only [extendRow,dif_pos h] using continuous_apply (⟨r,h⟩ : Fin q)
      · simp only [extendRow,dif_neg h]
        exact continuous_const
    exact hc.measurable.comp_aemeasurable (aemeasurable_pi_lambda (fun ω j => V j ω) hV)
  exact AEMeasurable.iSup (fun k : Fin (q+1) => ((hp X hX k).sub (hp G hG k)).abs)

/-- Direct finite specialization of the one-dimensional KMT theorem. Only
real i.i.d. sequences, their laws, and the raw partial-sum maximum appear. -/
structure ScalarKMTRow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) (C D rate : ℝ) where
  reward : Fin (3*m) → Ω → ℝ
  normal : Fin (3*m) → Ω → ℝ
  rewardMeas : ∀ j, AEMeasurable (reward j) μ
  normalMeas : ∀ j, AEMeasurable (normal j) μ
  rewardIndep : iIndepFun reward μ
  normalIndep : iIndepFun normal μ
  rewardMarginal : ∀ j, μ.map (reward j) = Cells.rewardLaw
  normalMarginal : ∀ j, μ.map (normal j) = gaussianReal 0 1
  tail : ∀ t : ℝ, 0<t → μ.real {ω | C*Real.log (3*(m:ℝ))+t < maxPartial reward normal ω} ≤ D*Real.exp (-rate*t)

private theorem kmt_normalized_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0<m) {C D rate : ℝ} (hC : 0≤C) (hD : 0≤D) (hr : 0<rate)
    (s : ScalarKMTRow μ m C D rate) :
    Integrable (fun ω => maxPartial s.reward s.normal ω/Real.sqrt m) μ ∧
    (∫ ω, maxPartial s.reward s.normal ω/Real.sqrt m ∂μ) ≤
      (2*C+(D/rate)/Real.log 2)*Real.log (2+(m:ℝ))/Real.sqrt m := by
  have hs : 0<Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have he := maxPartial_measurable s.reward s.normal s.rewardMeas s.normalMeas
  have hn (ω : Ω) : 0≤maxPartial s.reward s.normal ω :=
    (abs_nonneg _).trans (prefix_le_maxPartial s.reward s.normal ω (Nat.zero_le (3*m)))
  apply PassageMeshTailMean.logarithmic_mesh_mean μ hm (he.div_const _) (ae_of_all _ (fun ω => div_nonneg (hn ω) hs.le)) hD hr
  intro t ht
  apply (measureReal_mono ?_).trans (s.tail t ht)
  intro ω h
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  have hx : 0<2+(m:ℝ) := by positivity
  have hle : 3*(m:ℝ) ≤ (2+(m:ℝ))*(2+(m:ℝ)) := by nlinarith only [sq_nonneg (m:ℝ),hm0]
  have hl := Real.log_le_log (by positivity : 0<3*(m:ℝ)) hle
  rw [Real.log_mul hx.ne' hx.ne'] at hl
  change 2*C*Real.log (2+(m:ℝ))+t < Real.sqrt m*(maxPartial s.reward s.normal ω/Real.sqrt m) at h
  rw [show Real.sqrt m*(maxPartial s.reward s.normal ω/Real.sqrt m) = maxPartial s.reward s.normal ω
      by field_simp [hs.ne']] at h
  change C*Real.log (3*(m:ℝ))+t < _
  have hlog : C * Real.log (3*(m:ℝ)) ≤ 2*C*Real.log (2+(m:ℝ)) :=
    (mul_le_mul_of_nonneg_left hl hC).trans_eq (by ring)
  exact (add_le_add_left hlog t).trans_lt h

/-- Replicate a scalar KMT coupling independently for each row and compare
the cosine and normal polygonal fields. No Brownian path is part of this coupling. -/
theorem kmt_to_gaussian_grid {n m : ℕ} (hn : 0<n) (hm : 0<m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C D rate : ℝ} (hC : 0≤C) (hD : 0≤D) (hr : 0<rate) (s : ScalarKMTRow μ m C D rate)
    (hclock : ∀ z : K, -1≤RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1≤RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2≤2)
    (f : C(K,ℝ) → ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) (hb : ∃ M, ∀ x y, dist (f x) (f y) ≤ M) :
    |(∫ x, f x ∂(gridLaw K n m rewardLaw)) - ∫ x, f x ∂(gridLaw K n m (gaussianReal 0 1))| ≤
      2*(L:ℝ)*(2*C+(D/rate)/Real.log 2)*brownianError n m := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let X := fun (ω : Fin n → Ω) (c : Fin n × Fin (3*m)) => s.reward c.2 (ω c.1)
  let G := fun (ω : Fin n → Ω) (c : Fin n × Fin (3*m)) => s.normal c.2 (ω c.1)
  let E := fun ω => maxPartial s.reward s.normal ω/Real.sqrt m
  let e := fun (i : Fin n) (ω : Fin n → Ω) => E (ω i)
  have hP (i : Fin n) := measurePreserving_eval (fun _ : Fin n => μ) i
  have hx : AEMeasurable X ν := aemeasurable_pi_lambda _ fun c =>
    (s.rewardMeas c.2).comp_quasiMeasurePreserving (hP c.1).quasiMeasurePreserving
  have hg : AEMeasurable G ν := aemeasurable_pi_lambda _ fun c =>
    (s.normalMeas c.2).comp_quasiMeasurePreserving (hP c.1).quasiMeasurePreserving
  have hXL := gridLaw_of_matrix K rewardLaw X hx (independent_copies_matrix_law μ rewardLaw
    s.reward s.rewardMeas s.rewardIndep s.rewardMarginal)
  have hGL := gridLaw_of_matrix K (gaussianReal 0 1) G hg (independent_copies_matrix_law μ
    (gaussianReal 0 1) s.normal s.normalMeas s.normalIndep s.normalMarginal)
  obtain ⟨hEi,hEmean⟩ := kmt_normalized_mean μ hm hC hD hr s
  have hEi' (i : Fin n) : Integrable E (ν.map (Function.eval i)) := by rw [(hP i).map_eq]; exact hEi
  have hei (i : Fin n) : Integrable (e i) ν :=
    (integrable_map_measure (hEi' i).aestronglyMeasurable (hP i).measurable.aemeasurable).mp (hEi' i)
  have hem (i : Fin n) : (∫ ω, e i ω ∂ν) ≤ (2*C+(D/rate)/Real.log 2)*Real.log (2+(m:ℝ))/Real.sqrt m := by
    have heq := integral_map (hP i).measurable.aemeasurable (hEi' i).aestronglyMeasurable
    rw [(hP i).map_eq] at heq
    exact heq.symm.le.trans hEmean
  change |(∫ x, f x ∂(gridLaw K n m rewardLaw : Measure C(K,ℝ))) -
    ∫ x, f x ∂(gridLaw K n m (gaussianReal 0 1) : Measure C(K,ℝ))| ≤ _
  rw [← hXL,← hGL]
  apply field_test_row_error K hn ν (fun ω => scalarWalk (X ω)) (fun ω => scalarWalk (G ω)) e
    ((continuous_scalarField K n m).measurable.comp_aemeasurable hx)
    ((continuous_scalarField K n m).measurable.comp_aemeasurable hg) hclock _ hei hem f hL hb
  exact ae_of_all _ fun ω i t ht => scalar_pair_clock_error hm (X ω) (G ω) i
    (fun k hk => prefix_le_maxPartial s.reward s.normal (ω i) hk) ht

/-- A realization of the Brownian marginal in the DOV theorem. Starting
constants may be arbitrary because they do not affect passage scores. -/
structure BrownianRowsLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (law : ProbabilityMeasure C(K,ℝ)) where
  v : Ω → Rows n
  standard : ∀ i, IsBrownianReal (fun (t : ℝ≥0) ω => v ω i ((t:ℝ)-1)-v ω i (-1)) μ
  independent : iIndepFun (fun (i : Fin n) ω (t : ℝ≥0) => v ω i ((t:ℝ)-1)-v ω i (-1)) μ
  fieldMeas : AEMeasurable (fun ω => RowCoupling.field K (v ω)) μ
  fieldLaw : μ.map (fun ω => RowCoupling.field K (v ω)) = (law : Measure C(K,ℝ))

/-- Compare the independently obtained Gaussian grid law to Brownian passage
by using the finite increments of Brownian motion as the grid on this space. -/
theorem gaussian_grid_to_brownian {n m : ℕ} (hn : 0<n) (hm : 0<m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {law : ProbabilityMeasure C(K,ℝ)} (s : BrownianRowsLaw K μ n law)
    (hclock : ∀ z : K, -1≤RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1≤RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2≤2)
    (f : C(K,ℝ) → ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) (hb : ∃ M, ∀ x y, dist (f x) (f y) ≤ M) :
    |(∫ x, f x ∂(gridLaw K n m (gaussianReal 0 1))) - ∫ x, f x ∂law| ≤
      2*(L:ℝ)*physicalBridgeConstant*brownianError n m := by
  let A := fun ω (c : Fin n × Fin (3*m)) => normalizedCell (fun z => s.v z c.1) c.2 ω
  have hAL : μ.map A = Measure.pi (fun _ : Fin n × Fin (3*m) => gaussianReal 0 1) :=
    normalizedCell_matrix_law hm s.v s.standard s.independent
  have hAm : AEMeasurable A μ := aemeasurable_of_map_neZero (by rw [hAL]; infer_instance)
  have hGL := gridLaw_of_matrix K (gaussianReal 0 1) A hAm hAL
  let v' := fun ω => centerRows (s.v ω)
  have hz : (fun ω => RowCoupling.field K (v' ω)) = (fun ω => RowCoupling.field K (s.v ω)) :=
    funext fun ω => field_centerRows K _
  have hc : AEMeasurable (fun ω => RowCoupling.field K (v' ω)) μ := by rw [hz]; exact s.fieldMeas
  have hVL : μ.map (fun ω => RowCoupling.field K (v' ω)) = (law : Measure C(K,ℝ)) := by rw [hz,s.fieldLaw]
  change |(∫ x, f x ∂(gridLaw K n m (gaussianReal 0 1) : Measure C(K,ℝ))) -
    ∫ x, f x ∂(law : Measure C(K,ℝ))| ≤ _
  rw [← hGL,← hVL]
  apply field_test_row_error K hn μ (fun ω => scalarWalk (A ω)) v'
    (fun i => physicalBridgeError m (fun z => s.v z i))
    ((continuous_scalarField K n m).measurable.comp_aemeasurable hAm) hc hclock
    (normal_grid_clock_error hm s.v s.standard) _ _ f hL hb
  · exact fun i => (physicalBridgeError_mean hm _ (s.standard i)).1
  · exact fun i => (physicalBridgeError_mean hm _ (s.standard i)).2

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
