/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FourPrimeWeakAiry
import RiemannResearch.Analysis.CubicMeshTransport
import RiemannResearch.Analysis.SparsePrimeCellMoment
import RiemannResearch.Analysis.PassageTransportCost
import RiemannResearch.Analysis.SparsePrimeColumnWeakComparison
import RiemannResearch.Analysis.SharedPrimeArrayBounds

/-! # Compact and marked transport from the DOV input

Dauvergne–Ortmann–Virág, Theorem 1.3, https://arxiv.org/abs/1812.00309,
supplies the form of the assumed moment. This file does not construct the
joint realization. The arithmetic estimate is a separate deterministic comparison
on the critical line.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open PassageCouplingMoment

variable (K : Set (ℝ × ℝ)) [CompactSpace K]

/-- Different points can query different marks. Both metrics are maxima. -/
def markedEval {J ι : Type*} (u : ι → J) (z : ι → K) (f : J → C(K, ℝ)) (i : ι) :
    ℝ := f (u i) (z i)

theorem markedEval_lipschitz {J ι : Type*} [Fintype J] [Fintype ι]
    (u : ι → J) (z : ι → K) : LipschitzWith 1 (markedEval K u z) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  have h : dist (f (u i) (z i)) (g (u i) (z i)) ≤ dist (f (u i)) (g (u i)) :=
    ContinuousMap.dist_apply_le_dist (z i)
  exact h.trans ((dist_pi_le_iff dist_nonneg).1 (le_refl (dist f g)) (u i))

/-- The original three views agree pointwise at every ordinate on the line. -/
theorem observation_on_line (order : RowOrder) (T : ℝ) {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (v : View) : observation K v order T ρ = observation K .orbit order T ρ := by
  ext z
  change field v order (rows T) (mesh T) (ρ.re - 1 / 2) ρ.im z.val.1 z.val.2 =
    field .orbit order (rows T) (mesh T) (ρ.re - 1 / 2) ρ.im z.val.1 z.val.2
  have he (j : ℕ) : row v (mesh T) 0 ρ.im j = row .orbit (mesh T) 0 ρ.im j := by
    funext t
    cases v <;> simp [row, step, View.amplitude]
  simp only [field, hr, sub_self, he]

/-- A simultaneous deterministic bound, with no exceptional probability.
The order here agrees with the order in the four-prime weak limit. -/
theorem three_on_line (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, ρ.re = 1 / 2 →
      dist (modifiedObservation K .orbit order T ρ, modifiedObservation K .pareto order T ρ,
        modifiedObservation K .ingham order T ρ) (diagonal (observation K .orbit order T ρ)) ≤
      4 * (rows T : ℝ) ^ (-(4 / 3) : ℝ) := by
  filter_upwards [eventually_modifiedObservation_column_bound K order] with T h ρ hr
  have hb (v : View) : dist (modifiedObservation K v order T ρ)
      (observation K .orbit order T ρ) ≤ 4 * (rows T : ℝ) ^ (-(4 / 3) : ℝ) := by
    have hv := h ρ v
    rw [observation_on_line K order T hr v, hr, sub_self, abs_zero, mul_zero, Real.exp_zero,
      mul_one] at hv
    exact hv
  exact max_le (hb .orbit) (max_le (hb .pareto) (hb .ingham))

/-- Explicit joint comparison for all occurrence labels and every Haar phase.
It uses only RH for the horizontal marks. There is no simplicity condition. -/
theorem modified_haar_RH (order : RowOrder) (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ (i : ActualZeroOrdinate.Copies T)
      (y : Cells.PhaseTorus (rows T) (mesh T)),
      dist (modifiedObservation K .orbit order T i.1.1,
            modifiedObservation K .pareto order T i.1.1,
            modifiedObservation K .ingham order T i.1.1)
        (diagonal (Cells.torusField K (rows T) (mesh T) order y)) ≤
        4 * (rows T : ℝ) ^ (-(4 / 3) : ℝ) +
        (rows T : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (6 *
          radiansSq (actualAngles T (PrimeOrbitCosine.firstPrimes (cubicDim (rows T))) i) y) := by
  filter_upwards [three_on_line K order, compact_duration K,
    (rowCount_tendsto (by norm_num : (0 : ℝ) < 1 / 5)).eventually_gt_atTop 0]
    with T h hc hn i y
  have h₁ := h i.1.1 (zero_line_iff.mpr hRH T _ i.1.2)
  refine (dist_triangle _ (diagonal (observation K .orbit order T i.1.1)) _).trans
    (add_le_add h₁ ?_)
  have h₂ := torus_mesh_dist K hn (pow_pos hn 3) (fun z => (hc z).1) order
    (actualAngles T (PrimeOrbitCosine.firstPrimes (cubicDim (rows T))) i) y
  have he : Cells.torusField K (rows T) (mesh T) order
      (actualAngles T (PrimeOrbitCosine.firstPrimes (cubicDim (rows T))) i) =
      observation K .orbit order T i.1.1 := by
    rw [observation_orbit]
    exact Cells.torusField_primeOrbit K _ _ order i.1.1.im
  rw [← he]
  exact max_le h₂ (max_le h₂ h₂)

variable [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]
  {brownian : ℕ → ProbabilityMeasure C(K, ℝ)} {sheet : ProbabilityMeasure C(K, ℝ)}

theorem CompactDOVMoment.allCosts (h : CompactDOVMoment K brownian sheet)
    {p : ℝ} (hp : 0 < p) : vanishingCosts p brownian sheet := by
  obtain ⟨κ, hκ, q, hm, hi, hl⟩ := CompactDOVMoment.exponential K h
  exact costs_of_weight (q := q) hκ hp hm hi hl

/-- Extended distance convergence uses no marginal moment assumption. -/
theorem CompactDOVMoment.transport (h : CompactDOVMoment K brownian sheet)
    {p : ℝ} (hp : 1 ≤ p) : Tendsto (fun n => wasserstein p (brownian n) sheet)
      atTop (𝓝 0) :=
  (CompactDOVMoment.allCosts K h (zero_lt_one.trans_le hp)).tendsto (zero_lt_one.trans_le hp)

/-- The usual P_p statement, with the one required base-point hypothesis. -/
theorem CompactDOVMoment.transport_finite (h : CompactDOVMoment K brownian sheet)
    {p : ℝ} (hp : 1 ≤ p) (hs : finiteAt p (0 : C(K, ℝ)) sheet) :
    (∀ᶠ n in atTop, finiteAt p (0 : C(K, ℝ)) (brownian n)) ∧
      Tendsto (fun n => wasserstein p (brownian n) sheet) atTop (𝓝 0) := by
  have hp' := zero_lt_one.trans_le hp
  exact ⟨(CompactDOVMoment.allCosts K h hp').finiteAt hp' hs,
    CompactDOVMoment.transport K h hp⟩

/-- The tuple may move and contain repeated entries. -/
theorem CompactDOVMoment.finiteTransport {ι : Type*} [Fintype ι] (z : ℕ → ι → K)
    (h : CompactDOVMoment K brownian sheet) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n => wasserstein p
      ((brownian n).map (finiteEval K (z n)).continuous.measurable.aemeasurable)
      (sheet.map (finiteEval K (z n)).continuous.measurable.aemeasurable)) atTop (𝓝 0) := by
  have hp' := zero_lt_one.trans_le hp
  exact (CompactDOVMoment.allCosts K h hp').observations hp'
    (fun n => finiteEval K (z n)) (fun n => finiteEval_lipschitz K (z n))

/-- A joint input is essential. No independence of marks is used. -/
theorem marked_transport {J ι : Type*} [Fintype J] [Fintype ι]
    {ν : ℕ → ProbabilityMeasure (J → C(K, ℝ))} {η : ProbabilityMeasure (J → C(K, ℝ))}
    {p : ℝ} (hp : 1 ≤ p) (h : vanishingCosts p ν η)
    (u : ℕ → ι → J) (z : ℕ → ι → K) :
    Tendsto (fun n => wasserstein p
      ((ν n).map (markedEval_lipschitz K (u n) (z n)).continuous.measurable.aemeasurable)
      (η.map (markedEval_lipschitz K (u n) (z n)).continuous.measurable.aemeasurable))
      atTop (𝓝 0) :=
  h.observations (zero_lt_one.trans_le hp) (fun n => markedEval K (u n) (z n))
    (fun n => markedEval_lipschitz K (u n) (z n))

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.three_on_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_on_line

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.CompactDOVMoment.allCosts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactDOVMoment.allCosts

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.CompactDOVMoment.transport_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactDOVMoment.transport_finite

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.CompactDOVMoment.finiteTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactDOVMoment.finiteTransport

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.marked_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marked_transport

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.modified_haar_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modified_haar_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
