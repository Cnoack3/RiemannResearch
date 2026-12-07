/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparsePrimeCellWeakLimit
import RiemannResearch.Analysis.PrimePassageMeshInterpolation
import RiemannResearch.Analysis.PrimePassageScalarMeshLaw
import RiemannResearch.Analysis.PassageCouplingMoment
import Mathlib.Probability.BrownianMotion.Basic

/-! # The four modified fields from separate finite KMT and DOV couplings

The mesh coupling uses real increments with the original product Haar reward
law and standard independent Brownian rows with physical time starting at -1. The second coupling has the
same Brownian field marginal and the fixed sheet marginal. Both couplings may
vary with the row number. The four inserted primes occur in neither coupling.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate PrimeOrbitCosine PrimeTorusHaar Cells
open RowCoupling (Rows)

def meshRewards {n m : ℕ} (order : RowOrder) (x : PhaseTorus n m) (j : Fin n) (k : ℕ) : ℝ :=
  if hk : k < 3*m then haarMeshReward n m order (j,⟨k,hk⟩) x else 0

def haarWalk {n m : ℕ} (order : RowOrder) (x : PhaseTorus n m) : Rows n :=
  fun i => ⟨Cells.row m (meshRewards order x) i,Cells.continuous_row m _ i⟩

theorem field_haarWalk (K : Set (ℝ × ℝ)) [CompactSpace K] {n m : ℕ}
    (order : RowOrder) (x : PhaseTorus n m) :
    RowCoupling.field K (haarWalk order x) = torusField K n m order x := rfl

abbrev cubicWalk {n : ℕ} (order : RowOrder) (x : PhaseTorus n (n^3)) : Rows n :=
  haarWalk order x

/-- A finite KMT coupling with its actual marginals. Subtracting the starting
position gives a standard Brownian motion indexed by nonnegative elapsed time. -/
structure MeshCoupling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K,ℝ)] (order : RowOrder)
    (n : ℕ) (law : ProbabilityMeasure C(K,ℝ)) (A B : ℝ) where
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
  gridError : Fin n → Ω → ℝ
  bridgeError : Fin n → Ω → ℝ
  gridBound : ∀ᵐ ω ∂μ, ∀ (i : Fin n) (k : ℕ), k ≤ 3*n^3 →
    |scalarWalk (fun c => reward c ω) i (meshTime (n^3) k) - motion ω i (meshTime (n^3) k)| ≤ gridError i ω
  bridgeBound : ∀ᵐ ω ∂μ, ∀ (i : Fin n) (r : Fin (3*n^3)), ∀ u ∈ Icc (0:ℝ) 1,
    |blend u (motion ω i (meshTime (n^3) r)) (motion ω i (meshTime (n^3) ((r:ℕ)+1))) -
      motion ω i (meshPoint (n^3) r u)| ≤ bridgeError i ω
  gridInt : ∀ i, Integrable (gridError i) μ
  bridgeInt : ∀ i, Integrable (bridgeError i) μ
  gridMean : ∀ i, (∫ ω, gridError i ω ∂μ) ≤ A * Real.log (2+((n^3:ℕ):ℝ)) / Real.sqrt (n^3:ℕ)
  bridgeMean : ∀ i, (∫ ω, bridgeError i ω ∂μ) ≤ B * Real.log (2+((n^3:ℕ):ℝ)) / Real.sqrt (n^3:ℕ)

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)]
  [SecondCountableTopology C(K,ℝ)]

/-- One finite arithmetic-to-Brownian comparison, with the expected KMT mesh
error and expected Brownian interpolation error added before the passage bound. -/
theorem meshCoupling_field_bound {n : ℕ} (hn : 0<n) (order : RowOrder)
    (hclock : ∀ z : K, -1 ≤ RowCoupling.left n z.1.1 ∧
      RowCoupling.left n z.1.1 ≤ RowCoupling.right n z.1.2 ∧ RowCoupling.right n z.1.2 ≤ 2)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {law : ProbabilityMeasure C(K,ℝ)} {A B : ℝ} (s : MeshCoupling μ K order n law A B)
    (f : C(K,ℝ) → ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) (hb : ∃ M, ∀ x y, dist (f x) (f y) ≤ M) :
    |(∫ x, f x ∂(FieldLaws.haarFieldLaw (torusField K n (n^3) order))) - ∫ x, f x ∂law| ≤
      2*(L:ℝ)*(A+B)*brownianError n (n^3) := by
  let w := fun ω => scalarWalk (fun c => s.reward c ω)
  let e := fun i ω => s.gridError i ω + s.bridgeError i ω
  let g := fun z : ℝ × C(K,ℝ) => f z.2
  have hg : LipschitzWith L g := by
    simpa only [g,Function.comp_def,mul_one] using hL.comp LipschitzWith.prod_snd
  have he : ∀ᵐ ω ∂μ, ∀ i t, t ∈ Icc (-1:ℝ) 2 → |w ω i t-s.motion ω i t| ≤ e i ω := by
    filter_upwards [s.gridBound,s.bridgeBound] with ω hgrid hbridge i t ht
    exact interpolated_row_error (pow_pos hn _) (readMesh (fun c => s.reward c ω)) i
      (s.motion ω i) (hgrid i) (hbridge i) ht
  have eint (i : Fin n) : Integrable (e i) μ := (s.gridInt i).add (s.bridgeInt i)
  have emean (i : Fin n) : (∫ ω, e i ω ∂μ) ≤ (A+B)*Real.log (2+((n^3:ℕ):ℝ))/Real.sqrt (n^3:ℕ) := by
    dsimp only [e]
    rw [integral_add (s.gridInt i) (s.bridgeInt i)]
    exact (add_le_add (s.gridMean i) (s.bridgeMean i)).trans_eq (by ring)
  obtain ⟨M,hM⟩ := hb
  have hi (u : Ω → C(K,ℝ)) (hu : AEMeasurable u μ) : Integrable (fun ω => f (u ω)) μ := by
    apply (integrable_const (M+|f 0|)).mono'
      (hL.continuous.measurable.comp_aemeasurable hu).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    calc
      |f (u ω)| = |(f (u ω)-f 0)+f 0| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ M+|f 0| := add_le_add (by simpa only [Real.dist_eq] using hM (u ω) 0) le_rfl
  have hw : AEMeasurable (fun ω => RowCoupling.field K (w ω)) μ :=
    (continuous_scalarField K n (n^3)).measurable.comp_aemeasurable
      (aemeasurable_pi_lambda _ s.rewardMeas)
  have h := (RowCoupling.integral_pair_test_le K hn w s.motion e hclock he eint g hg
    (hi _ hw) (hi _ s.motionMeas)).trans (RowCoupling.kmt_row_budget hn L (fun i => ∫ ω, e i ω ∂μ) emean)
  have hwalk : μ.map (fun ω => RowCoupling.field K (w ω)) =
      (FieldLaws.haarFieldLaw (torusField K n (n^3) order) : Measure C(K,ℝ)) :=
    iid_reward_fieldLaw K n (n^3) order μ s.reward s.rewardMeas s.rewardIndep s.cellLaw
  change |(∫ x, f x ∂(FieldLaws.haarFieldLaw (torusField K n (n^3) order) : Measure C(K,ℝ))) -
      ∫ x, f x ∂(law : Measure C(K,ℝ))| ≤ _
  rw [← hwalk,integral_map hw hL.continuous.aestronglyMeasurable,s.motionLaw,
    integral_map s.motionMeas hL.continuous.aestronglyMeasurable]
  exact h

/-- Paper inputs at the level of the original increment and Brownian field
laws. No probability space shared across all row numbers is required. -/
theorem modified_three_of_finite_couplings
    (ht : ScaledHorizontalTight) (brownian : ℕ → ProbabilityMeasure C(K,ℝ))
    (sheet : ProbabilityMeasure C(K,ℝ)) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {A B : ℝ} (hrows : ∀ᶠ n : ℕ in atTop, Nonempty (MeshCoupling (μ n) K .decreasing n (brownian n) A B))
    {rate : ℝ} (hrate : 0<rate) (q : ℕ → ProbabilityMeasure (C(K,ℝ) × C(K,ℝ)))
    (hmarg : ∀ᶠ n : ℕ in atTop, (brownian n : Measure C(K,ℝ)) =
        (q n : Measure (C(K,ℝ) × C(K,ℝ))).map Prod.fst ∧
      (sheet : Measure C(K,ℝ)) = (q n : Measure (C(K,ℝ) × C(K,ℝ))).map Prod.snd)
    (hi : ∀ᶠ n : ℕ in atTop, Integrable (fun z : C(K,ℝ) × C(K,ℝ) =>
      PassageCouplingMoment.weight rate (dist z.1 z.2)) (q n : Measure (C(K,ℝ) × C(K,ℝ))))
    (hmom : Tendsto (fun n => ∫ z : C(K,ℝ) × C(K,ℝ), PassageCouplingMoment.weight rate
      (dist z.1 z.2) ∂(q n : Measure (C(K,ℝ) × C(K,ℝ)))) atTop (𝓝 1)) :
    Tendsto (fun T => sampleLaw T (fun ρ => (modifiedObservation K .orbit .decreasing T ρ,
      modifiedObservation K .pareto .decreasing T ρ,modifiedObservation K .ingham .decreasing T ρ)))
      atTop (𝓝 (sheet.map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  let o := RowOrder.decreasing
  have hs := cubic_schedule_limits
  have hB := (PassageCouplingMoment.tendsto_of_coupled_weight (0:C(K,ℝ))
    brownian sheet q hrate hmarg hi hmom).comp hs.rows_atTop
  apply modified_orbit_reflected_signed_of_orbit K o ht sheet
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f hb ⟨L,hL⟩
  have hlim := tendsto_iff_forall_lipschitz_integral_tendsto.mp hB f hb ⟨L,hL⟩
  obtain ⟨C,_,hcomp⟩ := actual_orbit_haar_bound K o f hL hb
  have h₁ : Tendsto (fun T => (∫ x, f x ∂(sampleLaw T (observation K .orbit o T))) -
      ∫ x, f x ∂(cubicHaarField K o T)) atTop (𝓝 0) := by
    have hz := (hs.smoothing.add hs.modes).const_mul C
    simp only [add_zero,mul_zero] at hz
    apply squeeze_zero_norm' _ hz
    simpa only [Real.norm_eq_abs] using hcomp
  have h₂ : Tendsto (fun T => (∫ x, f x ∂(cubicHaarField K o T)) -
      ∫ x, f x ∂(brownian (rows T))) atTop (𝓝 0) := by
    have hz := hs.coupling.const_mul (2*(L:ℝ)*(A+B))
    simp only [mul_zero] at hz
    apply squeeze_zero_norm' _ hz
    filter_upwards [hs.rows_atTop.eventually hrows,hs.rows_atTop.eventually_ge_atTop 1,
      hs.rows_atTop.eventually (RowCoupling.eventually_endpoints K)] with T hr hn hclock
    obtain ⟨s⟩ := hr
    rw [Real.norm_eq_abs]
    exact meshCoupling_field_bound K hn o hclock (μ (rows T)) s f hL hb
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using h₁.add (h₂.add hlim)

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
