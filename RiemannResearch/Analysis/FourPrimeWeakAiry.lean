/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FordZaharescuFourCellTail
import RiemannResearch.Analysis.SparsePrimeColumnWeakComparison
import RiemannResearch.Analysis.SparsePrimeCellPaperCouplings
import RiemannResearch.Analysis.PhysicalBrownianMeshError
import RiemannResearch.Analysis.PassageGridLawComparison

/-! # Why the four-prime weak limit survives

The three source inputs are Selberg's symmetric density estimate, the KMT
mesh coupling for the original Haar increments, and the compact moment
coupling of Brownian last passage with the DOV Airy sheet. The interpolation
estimate for Brownian rows is derived here using their standard law. There is
no Fourier hypothesis on the four inserted primes. The actual random zero is
sampled with its analytic multiplicity.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Zeta23
open scoped Topology BigOperators NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate PrimeOrbitCosine PrimeTorusHaar Cells BrownianFiniteCrossing
open RowCoupling (Rows)

/-- The finite KMT tail before Brownian bridge interpolation. The real increments have
the original one-cell cosine law and are independent, and the motion has the standard Brownian row field law. -/
structure KMTAtMesh {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K,ℝ)] (n : ℕ)
    (law : ProbabilityMeasure C(K,ℝ)) (C D rate : ℝ) where
  reward : Fin n × Fin (3*n^3) → Ω → ℝ
  rewardMeas : ∀ c, AEMeasurable (reward c) μ
  rewardIndep : iIndepFun reward μ
  cellLaw : ∀ c, μ.map (reward c) = Cells.rewardLaw
  motion : Ω → Rows n
  brownian : ∀ i : Fin n, IsBrownianReal
    (fun (t : ℝ≥0) ω => motion ω i ((t:ℝ)-1) - motion ω i (-1)) μ
  independent : iIndepFun (fun (i : Fin n) ω (t : ℝ≥0) =>
    motion ω i ((t:ℝ)-1) - motion ω i (-1)) μ
  motionMeas : AEMeasurable (fun ω => RowCoupling.field K (motion ω)) μ
  motionLaw : (law : Measure C(K,ℝ)) = μ.map (fun ω => RowCoupling.field K (motion ω))
  error : Fin n → Ω → ℝ
  errorMeas : ∀ i, AEMeasurable (error i) μ
  nonneg : ∀ i, 0 ≤ᵐ[μ] error i
  bound : ∀ᵐ ω ∂μ, ∀ (i : Fin n) (k : ℕ), k ≤ 3*n^3 →
    |scalarWalk (fun c => reward c ω) i (meshTime (n^3) k) - motion ω i (meshTime (n^3) k)| ≤ error i ω
  tail : ∀ i (t : ℝ), 0<t → μ.real {ω | C*Real.log (3*((n^3:ℕ):ℝ))+t <
    Real.sqrt (n^3:ℕ)*error i ω} ≤ D*Real.exp (-rate*t)

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)]
  [SecondCountableTopology C(K,ℝ)]

/-- Supply the complete continuous-clock coupling from just the KMT grid
coupling. Both row integrability requirements and both mean bounds follow. -/
def KMTAtMesh.toMeshCoupling {n : ℕ} (hn : 0<n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {law : ProbabilityMeasure C(K,ℝ)}
    {C D rate : ℝ} (hC : 0≤C) (hD : 0≤D) (hrate : 0<rate) (s : KMTAtMesh μ K n law C D rate) :
    MeshCoupling μ K .decreasing n law (2*C+(D/rate)/Real.log 2) physicalBridgeConstant := by
  let m := n^3
  have hm : 0<m := pow_pos hn _
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  have hlog : Real.log (3*(m:ℝ)) ≤ 2*Real.log (2+(m:ℝ)) := by
    have hp : 0 < 2+(m:ℝ) := by positivity
    have hle : 3*(m:ℝ) ≤ (2+(m:ℝ))*(2+(m:ℝ)) := by nlinarith only [sq_nonneg (m:ℝ),hm0]
    have h := Real.log_le_log (by positivity : 0<3*(m:ℝ)) hle
    rw [Real.log_mul hp.ne' hp.ne'] at h
    linarith only [h]
  have hgrid (i : Fin n) : Integrable (s.error i) μ ∧ (∫ ω, s.error i ω ∂μ) ≤
      (2*C+(D/rate)/Real.log 2)*Real.log (2+(m:ℝ))/Real.sqrt m := by
    apply PassageMeshTailMean.logarithmic_mesh_mean μ hm (s.errorMeas i) (s.nonneg i) hD hrate
    intro t ht
    apply (measureReal_mono ?_).trans (s.tail i t ht)
    intro ω hω
    have hp : C*Real.log (3*(m:ℝ)) ≤ 2*C*Real.log (2+(m:ℝ)) :=
      (mul_le_mul_of_nonneg_left hlog hC).trans_eq (by ring)
    change C*Real.log (3*(m:ℝ))+t < Real.sqrt m*s.error i ω
    exact (add_le_add_left hp t).trans_lt hω
  exact {
    reward := s.reward
    rewardMeas := s.rewardMeas
    rewardIndep := s.rewardIndep
    cellLaw := s.cellLaw
    motion := s.motion
    brownian := s.brownian
    independent := s.independent
    motionMeas := s.motionMeas
    motionLaw := s.motionLaw
    gridError := s.error
    bridgeError := fun i => physicalBridgeError m (fun ω => s.motion ω i)
    gridBound := s.bound
    bridgeBound := ae_all_iff.mpr fun i => physicalBridgeError_dominates hm _ (s.brownian i)
    gridInt := fun i => (hgrid i).1
    bridgeInt := fun i => (physicalBridgeError_mean hm _ (s.brownian i)).1
    gridMean := fun i => (hgrid i).2
    bridgeMean := fun i => (physicalBridgeError_mean hm _ (s.brownian i)).2 }

/-- The DOV source, allowing one coupling per integer row count. The first
marginal is the Brownian field used by the mesh coupling. The second is the
fixed law identified by DOV Definition 1.2 and Theorem 1.3. -/
def CompactDOVMoment (brownian : ℕ → ProbabilityMeasure C(K,ℝ)) (sheet : ProbabilityMeasure C(K,ℝ)) : Prop :=
  ∃ a : ℝ, 1<a ∧ ∃ q : ℕ → ProbabilityMeasure (C(K,ℝ) × C(K,ℝ)),
    (∀ᶠ n : ℕ in atTop, (brownian n : Measure C(K,ℝ)) = (q n : Measure (C(K,ℝ) × C(K,ℝ))).map Prod.fst ∧
      (sheet : Measure C(K,ℝ)) = (q n : Measure (C(K,ℝ) × C(K,ℝ))).map Prod.snd) ∧
    Tendsto (fun n => ∫ z : C(K,ℝ) × C(K,ℝ), a ^ ((dist z.1 z.2)^(3/2:ℝ))
      ∂(q n : Measure (C(K,ℝ) × C(K,ℝ)))) atTop (𝓝 1)

/-- The literal moment of DOV supplies the eventual integrability needed for
the test comparison. An undefined Bochner integral is zero and cannot stay
near one. -/
theorem CompactDOVMoment.exponential {brownian : ℕ → ProbabilityMeasure C(K,ℝ)}
    {sheet : ProbabilityMeasure C(K,ℝ)} (h : CompactDOVMoment K brownian sheet) :
    ∃ rate : ℝ, 0<rate ∧ ∃ q : ℕ → ProbabilityMeasure (C(K,ℝ) × C(K,ℝ)),
      (∀ᶠ n : ℕ in atTop, (brownian n : Measure C(K,ℝ)) = (q n : Measure (C(K,ℝ) × C(K,ℝ))).map Prod.fst ∧
        (sheet : Measure C(K,ℝ)) = (q n : Measure (C(K,ℝ) × C(K,ℝ))).map Prod.snd) ∧
      (∀ᶠ n : ℕ in atTop, Integrable (fun z : C(K,ℝ) × C(K,ℝ) => PassageCouplingMoment.weight rate (dist z.1 z.2))
        (q n : Measure (C(K,ℝ) × C(K,ℝ)))) ∧
      Tendsto (fun n => ∫ z : C(K,ℝ) × C(K,ℝ), PassageCouplingMoment.weight rate (dist z.1 z.2)
        ∂(q n : Measure (C(K,ℝ) × C(K,ℝ)))) atTop (𝓝 1) := by
  obtain ⟨a,ha,q,hq,hlim⟩ := h
  have hw (z : C(K,ℝ) × C(K,ℝ)) :
      a ^ ((dist z.1 z.2)^(3/2:ℝ)) = PassageCouplingMoment.weight (Real.log a) (dist z.1 z.2) :=
    Real.rpow_def_of_pos (zero_lt_one.trans ha) _
  simp_rw [hw] at hlim
  refine ⟨Real.log a,Real.log_pos ha,q,hq,?_,hlim⟩
  filter_upwards [hlim.eventually (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] with n hn
  by_contra hi
  change 0 < ∫ z : C(K,ℝ) × C(K,ℝ), PassageCouplingMoment.weight (Real.log a) (dist z.1 z.2)
    ∂(q n : Measure (C(K,ℝ) × C(K,ℝ))) at hn
  rw [integral_undef hi] at hn
  exact (lt_irrefl _) hn

theorem CompactDOVMoment.weak {brownian : ℕ → ProbabilityMeasure C(K,ℝ)}
    {sheet : ProbabilityMeasure C(K,ℝ)} (h : CompactDOVMoment K brownian sheet) :
    Tendsto brownian atTop (𝓝 sheet) := by
  obtain ⟨rate,hr,q,hq,hi,hlim⟩ := CompactDOVMoment.exponential K h
  exact PassageCouplingMoment.tendsto_of_coupled_weight (0:C(K,ℝ)) brownian sheet q hr hq hi hlim

/-- A joint realization with the DOV compact moment yields the law-level
couplings. The prelimit law need only agree eventually. This is a transfer
of the hypothesis of Dauvergne–Ortmann–Virág, Theorem 1.3
(https://arxiv.org/abs/1812.00309), not a construction of the sheet. -/
theorem compactDOVMoment_of_realization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {brownian : ℕ → ProbabilityMeasure C(K,ℝ)} {sheet : ProbabilityMeasure C(K,ℝ)}
    (X : ℕ → Ω → C(K,ℝ)) (S : Ω → C(K,ℝ))
    (hX : ∀ n, AEMeasurable (X n) μ) (hS : AEMeasurable S μ)
    (hB : ∀ᶠ n in atTop, (brownian n : Measure C(K,ℝ)) = μ.map (X n))
    (hs : (sheet : Measure C(K,ℝ)) = μ.map S)
    {a : ℝ} (ha : 1 < a)
    (hm : Tendsto (fun n => ∫ ω, a ^ (dist (X n ω) (S ω) ^ (3/2:ℝ)) ∂μ)
      atTop (𝓝 1)) :
    CompactDOVMoment K brownian sheet := by
  let pair (n : ℕ) (ω : Ω) := (X n ω, S ω)
  have hp (n : ℕ) : AEMeasurable (pair n) μ := (hX n).prodMk hS
  let q (n : ℕ) : ProbabilityMeasure (C(K,ℝ) × C(K,ℝ)) :=
    ⟨μ.map (pair n), Measure.isProbabilityMeasure_map (hp n)⟩
  refine ⟨a, ha, q, ?_, ?_⟩
  · filter_upwards [hB] with n hn
    exact ⟨hn.trans (measurable_fst.aemeasurable.map_map_of_aemeasurable (hp n)).symm,
      hs.trans (measurable_snd.aemeasurable.map_map_of_aemeasurable (hp n)).symm⟩
  · have hc : Continuous (fun p : C(K,ℝ) × C(K,ℝ) =>
        a ^ (dist p.1 p.2 ^ (3/2:ℝ))) := by
      have hpos : 0 < a := zero_lt_one.trans ha
      fun_prop (disch := first | positivity | norm_num | exact hpos.ne')
    have he (n : ℕ) :
        (∫ p, a ^ (dist p.1 p.2 ^ (3/2:ℝ)) ∂(q n : Measure (C(K,ℝ) × C(K,ℝ)))) =
        ∫ ω, a ^ (dist (X n ω) (S ω) ^ (3/2:ℝ)) ∂μ :=
      integral_map (hp n) hc.aestronglyMeasurable
    simp_rw [he]
    exact hm

/-- Evaluation of a field on any tuple, allowing repeated points. -/
def finiteEval {ι : Type*} (z : ι → K) : C(C(K,ℝ), ι → ℝ) :=
  ⟨fun f i => f (z i), continuous_pi fun i => continuous_eval_const (z i)⟩

/-- The finite supremum metric introduces no dependence on the tuple size. -/
theorem finiteEval_lipschitz {ι : Type*} [Fintype ι] (z : ι → K) :
    LipschitzWith 1 (finiteEval K z) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 fun i => ContinuousMap.dist_apply_le_dist (z i)

/-- The compact coupling gives all finite-dimensional distributions of
the specified law. Identifying that law as the sheet is a separate input. -/
theorem CompactDOVMoment.finiteDimensional {ι : Type*} [Fintype ι] (z : ι → K)
    {brownian : ℕ → ProbabilityMeasure C(K,ℝ)} {sheet : ProbabilityMeasure C(K,ℝ)}
    (h : CompactDOVMoment K brownian sheet) :
    Tendsto (fun n => (brownian n).map (finiteEval K z).continuous.measurable.aemeasurable)
      atTop (𝓝 (sheet.map (finiteEval K z).continuous.measurable.aemeasurable)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (CompactDOVMoment.weak K h) (finiteEval K z).continuous


/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.compactDOVMoment_of_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactDOVMoment_of_realization

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.finiteEval_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteEval_lipschitz

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.CompactDOVMoment.finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactDOVMoment.finiteDimensional

/-- A convex interpolant inherits any common error bound on its vertex values.
The vertex set and its weights may vary with the point being interpolated. -/
theorem abs_weighted_average_sub_le {ι : Type*} (s : Finset ι)
    (w f : ι → ℝ) (c r : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, |f i - c| ≤ r) :
    |(∑ i ∈ s, w i * f i) - c| ≤ r := by
  have hsum : (∑ i ∈ s, w i * (f i - c)) =
      (∑ i ∈ s, w i * f i) - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [← hsum, abs_le]
  constructor
  · calc
      -r = ∑ i ∈ s, w i * (-r) := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ i ∈ s, w i * (f i - c) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left ((abs_le.mp (hf i hi)).1) (hw i hi)
  · calc
      (∑ i ∈ s, w i * (f i - c)) ≤ ∑ i ∈ s, w i * r :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left ((abs_le.mp (hf i hi)).2) (hw i hi)
      _ = r := by rw [← Finset.sum_mul, hs, one_mul]

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.abs_weighted_average_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_weighted_average_sub_le

/-- The compact sheet law is determined by the Brownian sequence. -/
theorem CompactDOVMoment.unique {brownian : ℕ → ProbabilityMeasure C(K,ℝ)}
    {sheet sheet' : ProbabilityMeasure C(K,ℝ)} (h : CompactDOVMoment K brownian sheet)
    (h' : CompactDOVMoment K brownian sheet') : sheet = sheet' :=
  tendsto_nhds_unique (CompactDOVMoment.weak K h) (CompactDOVMoment.weak K h')

/-- Main cumulative theorem. The only external source propositions concern
the zero-density estimate, the KMT coupling and the Brownian/Airy coupling. -/
theorem four_prime_joint_weak_limit_of_sources
    (hFZ : FordZaharescuLemmaTwo) (brownian : ℕ → ProbabilityMeasure C(K,ℝ))
    (sheet : ProbabilityMeasure C(K,ℝ)) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {C D rate : ℝ} (hC : 0≤C) (hD : 0≤D) (hrate : 0<rate)
    (hKMT : ∀ᶠ n : ℕ in atTop, Nonempty (KMTAtMesh (μ n) K n (brownian n) C D rate))
    (hDOV : CompactDOVMoment K brownian sheet) :
    Tendsto (fun T => sampleLaw T (fun ρ => (modifiedObservation K .orbit .decreasing T ρ,
      modifiedObservation K .pareto .decreasing T ρ,modifiedObservation K .ingham .decreasing T ρ)))
      atTop (𝓝 (sheet.map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  obtain ⟨κ,hκ,q,hm,hi,hlim⟩ := CompactDOVMoment.exponential K hDOV
  refine modified_three_of_finite_couplings K hFZ.tight brownian sheet μ
    (A := 2*C+(D/rate)/Real.log 2) (B := physicalBridgeConstant) ?_ hκ q hm hi hlim
  filter_upwards [hKMT,eventually_gt_atTop (0:ℕ)] with n h hn
  obtain ⟨s⟩ := h
  exact ⟨KMTAtMesh.toMeshCoupling K hn (μ n) hC hD hrate s⟩

/-- The unmodified occurrence field and the independent Brownian rows have
vanishing test discrepancy on the cubic schedule. Only scalar KMT mesh
tails and the finite Brownian row law enter this comparison. -/
theorem orbit_brownian_grid_test_discrepancy
    (brownian : ℕ → ProbabilityMeasure C(K,ℝ)) {Ω Ξ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    {C D rate : ℝ} (hC : 0≤C) (hD : 0≤D) (hr : 0<rate)
    (hKMT : ∀ᶠ n : ℕ in atTop, Nonempty (ScalarKMTRow (μ n) (n^3) C D rate))
    (hRows : ∀ᶠ n : ℕ in atTop, Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
    {L : ℝ≥0} (f : C(K,ℝ) → ℝ) (hL : LipschitzWith L f)
    (hb : ∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M) :
    Tendsto (fun T => (∫ x, f x ∂(sampleLaw T (observation K .orbit .decreasing T))) -
      ∫ x, f x ∂(brownian (rows T))) atTop (𝓝 0) := by
  let o := RowOrder.decreasing
  have hs := cubic_schedule_limits
  obtain ⟨c,_,hc⟩ := actual_orbit_haar_bound K o f hL hb
  have h₁ : Tendsto (fun T => (∫ x, f x ∂(sampleLaw T (observation K .orbit o T))) -
      ∫ x, f x ∂(cubicHaarField K o T)) atTop (𝓝 0) := by
    have hz := (hs.smoothing.add hs.modes).const_mul c
    simp only [add_zero,mul_zero] at hz
    apply squeeze_zero_norm' _ hz
    simpa only [Real.norm_eq_abs] using hc
  let A := 2*C+(D/rate)/Real.log 2
  have h₂ : Tendsto (fun T => (∫ x, f x ∂(cubicHaarField K o T)) -
      ∫ x, f x ∂(gridLaw K (rows T) (mesh T) (gaussianReal 0 1))) atTop (𝓝 0) := by
    have hz := hs.coupling.const_mul (2*(L:ℝ)*A)
    simp only [mul_zero] at hz
    apply squeeze_zero_norm' _ hz
    filter_upwards [hs.rows_atTop.eventually hKMT,hs.rows_atTop.eventually_gt_atTop 0,
      hs.rows_atTop.eventually (RowCoupling.eventually_endpoints K)] with T hk hn hclock
    obtain ⟨s⟩ := hk
    rw [Real.norm_eq_abs]
    have h := kmt_to_gaussian_grid K hn (pow_pos hn 3) (μ (rows T)) hC hD hr s hclock f hL hb
    rw [rewardGridLaw_eq_haar K _ _ o] at h
    exact h
  have h₃ : Tendsto (fun T => (∫ x, f x ∂(gridLaw K (rows T) (mesh T) (gaussianReal 0 1))) -
      ∫ x, f x ∂(brownian (rows T))) atTop (𝓝 0) := by
    have hz := hs.coupling.const_mul (2*(L:ℝ)*physicalBridgeConstant)
    simp only [mul_zero] at hz
    apply squeeze_zero_norm' _ hz
    filter_upwards [hs.rows_atTop.eventually hRows,hs.rows_atTop.eventually_gt_atTop 0,
      hs.rows_atTop.eventually (RowCoupling.eventually_endpoints K)] with T hbrown hn hclock
    obtain ⟨s⟩ := hbrown
    rw [Real.norm_eq_abs]
    exact gaussian_grid_to_brownian K hn (pow_pos hn 3) (ν (rows T)) s hclock f hL hb
  simpa only [sub_add_sub_cancel,add_zero] using h₁.add (h₂.add h₃)

/-- Weak arithmetic form using only occurrence-level microscopic tightness. KMT contributes only one-dimensional
real sequences with the stated maximal error. Independent row products and
the separate Brownian bridge comparison are constructed in the proof. DOV
contributes the law of its Brownian edge field and its coupling to the sheet. -/
theorem four_prime_joint_weak_limit_of_tight_paper_inputs
    (ht : ScaledHorizontalTight) (brownian : ℕ → ProbabilityMeasure C(K,ℝ))
    (sheet : ProbabilityMeasure C(K,ℝ)) {Ω Ξ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    {C D rate : ℝ} (hC : 0≤C) (hD : 0≤D) (hr : 0<rate)
    (hKMT : ∀ᶠ n : ℕ in atTop, Nonempty (ScalarKMTRow (μ n) (n^3) C D rate))
    (hRows : ∀ᶠ n : ℕ in atTop, Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
    (hDOV : CompactDOVMoment K brownian sheet) :
    Tendsto (fun T => sampleLaw T (fun ρ => (modifiedObservation K .orbit .decreasing T ρ,
      modifiedObservation K .pareto .decreasing T ρ,modifiedObservation K .ingham .decreasing T ρ)))
      atTop (𝓝 (sheet.map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  let o := RowOrder.decreasing
  have hs := cubic_schedule_limits
  have hB := (CompactDOVMoment.weak K hDOV).comp hs.rows_atTop
  apply modified_orbit_reflected_signed_of_orbit K o ht sheet
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f hb ⟨L,hL⟩
  have hbase := tendsto_iff_forall_lipschitz_integral_tendsto.mp hB f hb ⟨L,hL⟩
  have hd := orbit_brownian_grid_test_discrepancy K brownian μ ν hC hD hr hKMT hRows f hL hb
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hd.add hbase

/-- The symmetric density estimate supplies the microscopic tightness needed in the paper assembly. -/
theorem four_prime_joint_weak_limit_of_paper_inputs
    (hFZ : FordZaharescuLemmaTwo) (brownian : ℕ → ProbabilityMeasure C(K,ℝ))
    (sheet : ProbabilityMeasure C(K,ℝ)) {Ω Ξ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    {C D rate : ℝ} (hC : 0≤C) (hD : 0≤D) (hr : 0<rate)
    (hKMT : ∀ᶠ n : ℕ in atTop, Nonempty (ScalarKMTRow (μ n) (n^3) C D rate))
    (hRows : ∀ᶠ n : ℕ in atTop, Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
    (hDOV : CompactDOVMoment K brownian sheet) :
    Tendsto (fun T => sampleLaw T (fun ρ => (modifiedObservation K .orbit .decreasing T ρ,
      modifiedObservation K .pareto .decreasing T ρ,modifiedObservation K .ingham .decreasing T ρ)))
      atTop (𝓝 (sheet.map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) :=
  four_prime_joint_weak_limit_of_tight_paper_inputs K hFZ.tight brownian sheet μ ν
    hC hD hr hKMT hRows hDOV

omit [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)] [SecondCountableTopology C(K,ℝ)] in
/-- The simultaneous discrepancy vanishes for the actual cumulative and
half-open moving sampling measures. This statement requires no Airy input. -/
theorem four_prime_discrepancy_probabilities (ht : ScaledHorizontalTight)
    (order : RowOrder) {δ : ℝ} (hδ : 0<δ) :
    Tendsto (fun T => (sampleLaw T (fun ρ => dist (modifiedThree K order T ρ)
      (three K order T ρ)) : Measure ℝ).real (Ioi δ)) atTop (𝓝 0) ∧
    Tendsto (fun U => (windowLaw U (fun ρ => dist (modifiedThree K order (2*U) ρ)
      (three K order (2*U) ρ)) : Measure ℝ).real (Ioi δ)) atTop (𝓝 0) := by
  constructor
  · apply (column_envelope_vanishes_in_probability K order ht hδ).congr'
    filter_upwards [eventually_count_pos] with T hT
    rw [sampleLaw_event T hT _ _ measurableSet_Ioi]
    simp only [Set.indicator,mem_Ioi,Pi.zero_apply]
  · apply (dyadic_modified_discrepancy_vanishes_of_tight K order ht hδ).congr'
    filter_upwards [eventually_window_populated] with U hU
    rw [windowLaw_event U hU _ _ measurableSet_Ioi]
    simp only [Set.indicator,mem_Ioi,Pi.zero_apply]

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
