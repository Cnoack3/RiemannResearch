import RiemannResearch.RH.ParetoFirstSiteMobiusLoads
import RiemannResearch.RH.MobiusHilbertCoordinates

/-! # Growth of the inverse-Gram coefficients of the first-site projection

The coefficient functional of each odd prime takes the value one on the
first-site point. Any finite sum of distinct such functionals has absolute
value at most one on each individual legal residue. Combining these tests
with the uniformly small Möbius loads forces the coefficient one-norm of
the actual first-site projection to tend to infinity along all ranks.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis

/-- Sum of the absolute inverse-Gram coefficients of the first-site projection. -/
def firstSiteGramMass (r : ℕ) : ℝ := ∑ i, |firstSiteGramCoefficients r i|

theorem firstSiteGram_synthesis (r : ℕ) :
    (finiteSpace r).starProjection (paretoPointHilbert 0) =
      ∑ i : Fin r, firstSiteGramCoefficients r i • residueAtom i.val := by
  let v := fun i : Fin r => residueAtom i.val
  have hv : LinearIndependent ℝ v := TailCapacity.finiteAtom_independent r
  have hc : firstSiteGramCoefficients r = FiniteHilbertGram.inverseCoeff hv (paretoPointHilbert 0) :=
    FiniteHilbertGram.gramMatrix_inverseSource hv (FiniteHilbertGram.cross v (paretoPointHilbert 0))
  rw [hc]
  have hs := FiniteHilbertGram.synthesis_inverseCoeff_eq_projection hv (paretoPointHilbert 0)
  rw [Fintype.linearCombination_apply] at hs
  exact hs.symm

private theorem prime_firstSite_coordinate (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    coefficientCLM p (paretoPointHilbert 0) = 1 := by
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hd : dualCoeff p 1 = -1 := by
    simp [dualCoeff, hnd, ArithmeticFunction.moebius_apply_prime hp]
  rw [coefficientCLM, neg_apply, mobiusDifferenceCLM_paretoPoint p 0 hp.pos]
  norm_num [hd]

private theorem exists_prime_indices (m : ℕ) :
    ∃ s : Finset ℕ, s.card = m ∧ ∀ i ∈ s, (i + 2).Prime ∧ 2 < i + 2 := by
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hcard, hprime⟩ := ih
    obtain ⟨p, hsize, hp⟩ := Nat.exists_infinite_primes (s.sup id + 3)
    have hindex : p - 2 + 2 = p := by omega
    have hout : p - 2 ∉ s := by
      intro hin
      have hi : p - 2 ≤ s.sup id := Finset.le_sup (f := id) hin
      omega
    refine ⟨insert (p - 2) s, by simp [hout, hcard], ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · rw [h, hindex]
      exact ⟨hp, by omega⟩
    · exact hprime i h

private theorem exists_prime_test (m : ℕ) :
    ∃ F : ThresholdHilbert →L[ℝ] ℝ, F (paretoPointHilbert 0) = (m : ℝ) ∧
      ∀ d, |F (residueAtom d)| ≤ 1 := by
  classical
  obtain ⟨s, hcard, hs⟩ := exists_prime_indices m
  let F : ThresholdHilbert →L[ℝ] ℝ := ∑ i ∈ s, coefficientCLM (i + 2)
  refine ⟨F, ?_, ?_⟩
  · rw [show F (paretoPointHilbert 0) = ∑ i ∈ s, coefficientCLM (i + 2) (paretoPointHilbert 0)
        from ContinuousLinearMap.sum_apply ..]
    calc
      _ = ∑ _i ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun i hi =>
        prime_firstSite_coordinate _ (hs i hi).1 (hs i hi).2
      _ = _ := by simp [hcard]
  · intro d
    simp only [F, ContinuousLinearMap.sum_apply, coefficientCLM_biorthogonal,
      Finset.sum_ite_eq']
    split_ifs <;> norm_num

private theorem test_projection_le_gramMass (F : ThresholdHilbert →L[ℝ] ℝ)
    (hF : ∀ d, |F (residueAtom d)| ≤ 1) (r : ℕ) :
    F ((finiteSpace r).starProjection (paretoPointHilbert 0)) ≤ firstSiteGramMass r := by
  rw [firstSiteGram_synthesis, map_sum]
  unfold firstSiteGramMass
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hF i.val)
    (abs_nonneg (firstSiteGramCoefficients r i))

/-- For each real bound, all sufficiently large ranks exceed it. -/
theorem firstSiteGramMass_tendsto_atTop : Tendsto firstSiteGramMass atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt (B + 1)
  obtain ⟨F, he, ha⟩ := exists_prime_test m
  have ht : Tendsto (fun N => (‖F‖ ^ 2 * B) * firstSiteLoadBound N) atTop (𝓝 0) := by
    simpa only [mul_zero] using firstSiteLoadBound_tendsto.const_mul (‖F‖ ^ 2 * B)
  obtain ⟨N, hsmall, hN⟩ := ((ht.eventually_lt_const zero_lt_one).and
    (eventually_gt_atTop (0 : ℕ))).exists
  filter_upwards [eventually_ge_atTop (2 * N + 1)] with r hr
  by_contra! hB
  have hsq : ‖finiteSiteResidual r‖ ^ 2 ≤ firstSiteLoadBound N * B :=
    (firstSiteMobius_gram_upper N r hN hr).trans
      (mul_le_mul_of_nonneg_left hB.le (Real.sqrt_nonneg _))
  have hprod : (‖F‖ * ‖finiteSiteResidual r‖) ^ 2 < 1 := calc
    _ = ‖F‖ ^ 2 * ‖finiteSiteResidual r‖ ^ 2 := mul_pow ..
    _ ≤ ‖F‖ ^ 2 * (firstSiteLoadBound N * B) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (‖F‖ ^ 2 * B) * firstSiteLoadBound N := by ring
    _ < 1 := hsmall
  have hnorm : ‖F‖ * ‖finiteSiteResidual r‖ < 1 :=
    (sq_lt_sq₀ (by positivity) zero_le_one).mp (by simpa using hprod)
  have hFq : F (finiteSiteResidual r) ≤ ‖F‖ * ‖finiteSiteResidual r‖ :=
    (le_abs_self _).trans (F.le_opNorm _)
  have hsplit : (finiteSpace r).starProjection (paretoPointHilbert 0) + finiteSiteResidual r =
      paretoPointHilbert 0 := by
    rw [finiteSiteResidual, Submodule.starProjection_orthogonal_val]
    abel
  have hsum := congrArg F hsplit
  rw [map_add, he] at hsum
  linarith only [hm, hB, hnorm, hFq, hsum, test_projection_le_gramMass F ha r]

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteGramMass_tendsto_atTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteGramMass_tendsto_atTop

end RiemannResearch.RH.Pareto.OrdinateCosine
