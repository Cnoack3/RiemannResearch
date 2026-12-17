import RiemannResearch.Analysis.ParetoOrdinateProjection
import RiemannResearch.RH.LegalTailTwoGeneratorBenchmark
import RiemannResearch.RH.LegalTailResidual
import RiemannResearch.RH.LegalTailMeanCapacity
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import RiemannResearch.RH.MobiusCoefficientStabilization
import RiemannResearch.RH.ParetoTailCapacity
import RiemannResearch.RH.ResidueOrthonormalCoordinates
import RiemannResearch.RH.ResidueSmallGram
import RiemannResearch.RH.ResidueProjectionSchur
import RiemannResearch.RH.ResidueGramMobiusCorrection
import RiemannResearch.RH.ThresholdHilbertMean
import RiemannResearch.RH.ThresholdHilbertSpace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recovering Pareto projection energy and legal tail capacity

Source: user-proposed Haar–FMZ reconstruction, applied to the existing
residue and legal tail benchmarks. All limits use actual zero ordinates.
The RH criteria leave saturation open. Each trial or rank is fixed before
the observation cutoff is sent to infinity.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.Pareto.PrimePowerSchur
open CoefficientStabilization CoefficientStabilization.ProjectionSchur
open CoefficientStabilization.GramMobiusCorrection TailCapacity
open RiemannResearch.Analysis.ParetoOrdinate

/-- Covariance for two physical residue fractions under the Pareto law.
Each of the three entries is obtained at the same height. -/
theorem covariance_two_three :
    Tendsto (fun N => form N (residueAtom 0) (residueAtom 1) -
      form N (residueAtom 0) hilbertOne * form N (residueAtom 1) hilbertOne)
      atTop (𝓝 (Real.log 2/6 + Real.log 3/12 - Real.pi/(18*Real.sqrt 3) -
        (Real.log 2/2) * (Real.log 3/3))) := by
  have h := (form_limit (residueAtom 0) (residueAtom 1)).sub
    ((form_limit (residueAtom 0) hilbertOne).mul (form_limit (residueAtom 1) hilbertOne))
  rw [residueAtom_inner_zero_one, residueAtom_inner_one, residueAtom_inner_one] at h
  norm_num at h
  exact h

def residueReading (n : ℕ) : ℕ → ℝ :=
  sampledEnergy (fun i : Fin n => residueAtom i.val) hilbertOne

theorem residueReading_limit (n : ℕ) :
    Tendsto (residueReading n) atTop (𝓝 (captured n)) := by
  rw [captured, canonical_eq_inverseCoeff]
  exact sampledEnergy_limit (finiteAtom_independent n) hilbertOne

theorem parity_reading :
    Tendsto (residueReading 1) atTop (𝓝 (Real.log 2)) :=
  captured_one ▸ residueReading_limit 1

theorem two_generator_reading :
    let g := Real.log 2/6 + Real.log 3/12 - Real.pi/(18*Real.sqrt 3)
    let v := 2*Real.log 3/9 - Real.pi/(27*Real.sqrt 3)
    Tendsto (residueReading 2) atTop
      (𝓝 (Real.log 2 + (Real.log 3/3 - 2*g)^2 / (v - g^2/(Real.log 2/4)))) := by
  have h := twoGeneratorMesh_energy
  dsimp only at h ⊢
  rw [← h.2]
  exact residueReading_limit 2

/-- The exact distance still lost at rank n, after the observation limit. -/
theorem residueReading_loss (n : ℕ) :
    Tendsto (fun N => normalizedLegalTailMeanCapacity 0 - residueReading n N) atTop
      (𝓝 (‖limitProjection - projection n‖ ^ 2)) := by
  have he := error_eq_one_sub_captured n
  change energy n = 1 - captured n at he
  have hc : normalizedLegalTailMeanCapacity 0 - captured n =
      ‖limitProjection - projection n‖ ^ 2 := by
    rw [normalizedLegalTailMeanCapacity_zero]
    linarith [energy_eq_limit_add n]
  rw [← hc]
  exact tendsto_const_nhds.sub (residueReading_limit n)

/-- A weak test using finite residue matrices only. A different rank is
allowed for each tolerance. Arbitrarily late successes at that rank suffice. -/
theorem frequent_residue_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ᶠ N in atTop, 1 - ε < residueReading n N) ↔
      RiemannHypothesis := by
  rw [← normalizedLegalTailMeanCapacity_eq_one_iff_RH 0]
  constructor
  · intro h
    have hle : normalizedLegalTailMeanCapacity 0 ≤ 1 :=
      sub_nonneg.mp (tailCapacityDeficit_bounds 0).1
    refine le_antisymm hle ?_
    by_contra! hlt
    obtain ⟨n,hn⟩ := h ((1 - normalizedLegalTailMeanCapacity 0)/2) (by linarith)
    have ha := (residueReading_loss n).eventually_const_lt
      (show -(1 - normalizedLegalTailMeanCapacity 0)/2 < ‖limitProjection - projection n‖ ^ 2 by
        linarith [sq_nonneg ‖limitProjection - projection n‖])
    obtain ⟨N,hN,hN'⟩ := (hn.and_eventually ha).exists
    linarith
  · intro h ε hε
    rw [normalizedLegalTailMeanCapacity_zero] at h
    obtain ⟨n,hn⟩ := (energy_tendsto.eventually_lt_const
      (show limitEnergy < ε by linarith)).exists
    have he := error_eq_one_sub_captured n
    change energy n = 1 - captured n at he
    exact ⟨n, ((residueReading_limit n).eventually_const_lt (by linarith)).frequently⟩

/-- Evaluate the quadratic maximization problem with ordinate sums only. -/
def tailScore (K : ℕ) (x : ThresholdHilbert) (N : ℕ) : ℝ :=
  ((K : ℝ) + 1) * (2 * form N hilbertOne x - form N x x)

theorem tailScore_limit {K : ℕ} {x : ThresholdHilbert} (hx : x ∈ legalHeadKernel K) :
    Tendsto (tailScore K x) atTop
      (𝓝 (normalizedLegalTailMeanCapacity K -
        ((K : ℝ) + 1) * ‖legalTailMeanVector K - x‖ ^ 2)) := by
  have he : normalizedLegalTailMeanCapacity K -
      ((K : ℝ) + 1) * ‖legalTailMeanVector K - x‖ ^ 2 =
      ((K : ℝ) + 1) * (2 * inner ℝ hilbertOne x - inner ℝ x x) := by
    change ((K : ℝ) + 1) * ‖legalTailMeanVector K‖ ^ 2 - _ = _
    have hs : inner ℝ x (legalTailMeanVector K) = inner ℝ (legalTailMeanVector K) x :=
      real_inner_comm _ _
    rw [← real_inner_self_eq_norm_sq (legalTailMeanVector K - x),
      inner_sub_left, inner_sub_right, inner_sub_right,
      hs, legalTailMeanVector_pairing hx,
      real_inner_self_eq_norm_sq]
    ring
  rw [he]
  exact (((form_limit hilbertOne x).const_mul 2).sub (form_limit x x)).const_mul _

/-- The maximum is taken over the limits for fixed legal trials. -/
theorem tailScore_max (K : ℕ) :
    IsGreatest {r : ℝ | ∃ x ∈ legalHeadKernel K, Tendsto (tailScore K x) atTop (𝓝 r)}
      (normalizedLegalTailMeanCapacity K) := by
  constructor
  · refine ⟨legalTailMeanVector K, legalTailMeanVector_mem K, ?_⟩
    simpa using tailScore_limit (legalTailMeanVector_mem K)
  · rintro r ⟨x,hx,hr⟩
    rw [tendsto_nhds_unique hr (tailScore_limit hx)]
    exact sub_le_self _ (by positivity)

/--
info: 'RiemannResearch.Analysis.ParetoOrdinate.haar_gram_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms haar_gram_limit

/--
info: 'RiemannResearch.Analysis.ParetoOrdinate.pareto_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pareto_reconstruction

/--
info: 'RiemannResearch.Analysis.ParetoOrdinate.projection_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projection_limit

/--
info: 'RiemannResearch.Analysis.ParetoOrdinate.distance_sq_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms distance_sq_limit

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.covariance_two_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms covariance_two_three

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.two_generator_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_generator_reading

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.frequent_residue_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frequent_residue_iff_RH

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.tailScore_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tailScore_max

end RiemannResearch.RH.Pareto.PrimePowerSchur
