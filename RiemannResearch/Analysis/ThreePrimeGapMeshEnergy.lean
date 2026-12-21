/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ThreePrimeGapMesh
import RiemannResearch.Analysis.DiagonalHaarCollisions
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ThreePrimeGapParseval
import RiemannResearch.Analysis.MarkedIntegralCauchy
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.Floor

/-! # Haar and physical energies on the two-step mesh

Source: the Compact Orbit reconstruction question. Retain cancellation
in every rounded cell. In Euclidean space the energy identity keeps the
entire multiplier, even when the smoothing function depends on the height.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw

local instance gapMeshEnergyTorusMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance gapMeshEnergyTorusBorel : BorelSpace PrimeTorus := ⟨rfl⟩
local instance gapMeshEnergyPairMeasurable : MeasurableSpace (PrimeTorus × PrimeTorus) := borel _
local instance gapMeshEnergyPairBorel : BorelSpace (PrimeTorus × PrimeTorus) := ⟨rfl⟩

/-- Exact countable reconstruction on the new mesh, with arbitrary
coincidences of rounded orders. -/
theorem IndependentGapMesh.haar_energy {ι : Type*} {T : ℝ}
    {p q r : Nat.Primes} {u v : ℤ × ℤ} (h : IndependentGapMesh p q r u v)
    (ξ η : ι → ℝ) (a : ι → ℂ) :
    let m := fun i => gapMeshCell T p q r u v (ξ i) (η i)
    let E := fun i => roundedGapMesh T p q r u v (ξ i) (η i) -
      unfoldedAdjacentGapTransform T (ξ i) (η i)
    let c := fun i => a i * E i
    let V := fun z : ℤ × ℤ => pairWordL2 (gapMeshWord p q r u z.1) (gapMeshWord p q r v z.2)
    (∀ z, Summable (fun i => ‖inMode m a z i‖)) →
    Summable (fun z => (∑' i, ‖inMode m a z i‖) ^ 2) →
    HasSum (fun i => c i • V (m i)) (∑' z, (∑' i, inMode m c z i) • V z) ∧
      ‖∑' i, c i • V (m i)‖ ^ 2 = ∑' z, ‖∑' i, inMode m c z i‖ ^ 2 ∧
      ‖∑' i, c i • V (m i)‖ ^ 2 ≤
        gapMeshBudget T p q r u v ^ 2 * ∑' z, (∑' i, ‖inMode m a z i‖) ^ 2 := by
  intro m E c V ha hs
  let B := gapMeshBudget T p q r u v
  have he (z) (i) : ‖inMode m c z i‖ ≤ B * ‖inMode m a z i‖ := by
    by_cases hi : m i = z
    · simp only [inMode, if_pos hi, c, norm_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (h.error (ξ i) (η i)) (norm_nonneg _)
    · simp [inMode, hi]
  have hc (z) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (he z) ((ha z).mul_left B)
  have hsq (z) : (∑' i, ‖inMode m c z i‖) ^ 2 ≤ B ^ 2 * (∑' i, ‖inMode m a z i‖) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _)
    exact ((hc z).tsum_le_tsum (he z) ((ha z).mul_left B)).trans_eq (tsum_mul_left ..)
  have hmaj := hs.mul_left (B ^ 2)
  have hcs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq hmaj
  obtain ⟨hseries, hnorm⟩ := diagonalHaar_parseval_collisions
    (fun z : ℤ × ℤ => gapMeshWord p q r u z.1) (fun z => gapMeshWord p q r v z.2)
    h.independent m c hc hcs
  refine ⟨hseries, hnorm, hnorm.trans_le ?_⟩
  have hbound (z) : ‖∑' i, inMode m c z i‖ ^ 2 ≤ (∑' i, ‖inMode m c z i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm (hc z)) 2
  have hsum := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbound hcs
  exact (hsum.tsum_le_tsum hbound hcs).trans
    ((hcs.tsum_le_tsum hsq hmaj).trans_eq (tsum_mul_left ..))

theorem measurable_gapMesh_error {X : Type*} [MeasurableSpace X]
    (T : ℝ) (p q r : Nat.Primes) (u v : ℤ × ℤ)
    {ξ η : X → ℝ} (hξ : Measurable ξ) (hη : Measurable η) :
    Measurable fun x => roundedGapMesh T p q r u v (ξ x) (η x) -
      unfoldedAdjacentGapTransform T (ξ x) (η x) := by
  apply Measurable.sub
  · let g : ℤ × ℤ → ℂ := fun z => gapMeshSample T p q r u v z.1 z.2
    have hg : Measurable g := measurable_of_countable g
    apply hg.comp (f := fun x => gapMeshCell T p q r u v (ξ x) (η x))
    unfold gapMeshCell roundedOrder
    fun_prop
  · unfold unfoldedAdjacentGapTransform markedAdjacentGapMean ZeroOrdinate.phase
    fun_prop

set_option maxHeartbeats 800000 in
/-- Exact physical energy and a uniform operator bound, with no condition
on the two frequency maps beyond measurability. -/
theorem IndependentGapMesh.physical_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : ℝ} {p q r : Nat.Primes} {u v : ℤ × ℤ}
    (h : IndependentGapMesh p q r u v) {ξ η : E → ℝ}
    (hξ : Measurable ξ) (hη : Measurable η) (f : Lp (α := E) ℂ 2) :
    let F := Lp.fourierTransformₗᵢ E ℂ
    let D := fun t => roundedGapMesh T p q r u v (ξ t) (η t) -
      unfoldedAdjacentGapTransform T (ξ t) (η t)
    ∃ e : Lp (α := E) ℂ 2, (∀ᵐ t : E, F e t = F f t * D t) ∧
      ‖e‖ ^ 2 = (∫ t : E, ‖F f t‖ ^ 2 * ‖D t‖ ^ 2) ∧
      ‖e‖ ≤ gapMeshBudget T p q r u v * ‖f‖ := by
  intro F D
  let g := fun t => F f t * D t
  let B := gapMeshBudget T p q r u v
  have hD : Measurable D := measurable_gapMesh_error T p q r u v hξ hη
  have hbound (t : E) : ‖g t‖ ≤ B * ‖F f t‖ := by
    dsimp only [g]
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (h.error _ _) (norm_nonneg _)
  have hg : MemLp g 2 volume :=
    MemLp.of_le_mul (Lp.memLp (F f)) ((Lp.aestronglyMeasurable (F f)).mul hD.aestronglyMeasurable)
      (Filter.Eventually.of_forall hbound)
  refine ⟨F.symm (hg.toLp g), ?_, ?_, ?_⟩
  · rw [F.apply_symm_apply]
    exact hg.coeFn_toLp
  · rw [F.symm.norm_map, ← MarkedIntegralCauchy.integral_norm_sq_eq_toLp_norm_sq hg]
    simp only [g, norm_mul, mul_pow]
  · rw [F.symm.norm_map, ← F.norm_map f]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hg.coeFn_toLp] with t ht
    simpa only [ht] using hbound t

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.IndependentGapMesh.haar_energy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IndependentGapMesh.haar_energy

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.IndependentGapMesh.physical_energy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IndependentGapMesh.physical_energy

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
