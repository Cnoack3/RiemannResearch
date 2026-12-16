import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.Analysis.RunEdgeThin
import RiemannResearch.Analysis.RunEdgeSum
import RiemannResearch.Analysis.RunCubeTest
import RiemannResearch.Analysis.RunEdgeOrbitDensity
import RiemannResearch.Analysis.RunSlopeRecursion
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunUniformDensity
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Sparse intervals at zero exponential slope

The analytic input here is a fixed height. It gives a strict finite-block
bound at the limiting density of the exceptional centers and rules out
every denser orbit obstruction. Passing to vanishing densities is open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

theorem edge_thin_252 {e q : ℕ} (he : 1 ≤ e) (hu : e ≤ 249)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∃ A : ℕ, ∀ m k : ℕ, A ≤ q^k * (2*m) + 1 →
      (q-1) * runCount (edgeRise C 0) (q^k * (2*m) + 1) (thinLength q k) + k ≤
        thinLength q k := by
  apply edge_thin_blocks he hq hC
  filter_upwards [prime_band_through_252 (half_pos hC)] with n hn
  exact fun h => hn (by omega)

/-- Unconditional existence including equality at the fixed tolerance. -/
theorem edge_sparse_252 {e q : ℕ} (he : 1 ≤ e) (hu : e ≤ 249)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C)
    {ε : ℝ} (hε : 1 ≤ ε * ((q-1 : ℕ) : ℝ)) (A K : ℕ) :
    ∃ a L : ℕ, A ≤ a ∧ K < L ∧ runFraction (edgeRise C 0) a L < ε := by
  obtain ⟨B,hB⟩ := edge_thin_252 he hu hq hC
  have hp : 1 < q := by rw [hq]; exact one_lt_pow₀ (by decide) (by positivity)
  let a := q^(K+1) * (2*(A+B)) + 1
  have ha : 2*(A+B) ≤ q^(K+1) * (2*(A+B)) :=
    le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ hp.le)
  let L := thinLength q (K+1)
  have hc : (q-1) * runCount (edgeRise C 0) a L + (K+1) ≤ L :=
    hB (A+B) (K+1) (by omega)
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hq' : (0:ℝ) < ((q-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  have hc' : ((q-1 : ℕ) : ℝ) * runCount (edgeRise C 0) a L < (L:ℝ) := by
    exact_mod_cast (show (q-1) * runCount (edgeRise C 0) a L < L by omega)
  refine ⟨a,L,by unfold a; omega,by omega,?_⟩
  rw [runFraction,div_lt_iff₀ hl]
  apply lt_of_mul_lt_mul_left _ hq'.le
  linarith only [hc',mul_le_mul_of_nonneg_right hε hl.le]

theorem edge_ceiling_252 {e q : ℕ} (hu : e ≤ 249) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) {ε : ℝ} (hε : 1 < ε * ((q-1 : ℕ) : ℝ)) :
    ∃ N : ℕ, ∀ a L : ℕ, N ≤ L → runFraction (edgeRise C 0) a L < ε := by
  refine edge_ceiling hq hC ?_ hε
  filter_upwards [prime_band_through_252 (half_pos hC)] with n hn
  exact fun h => hn (by omega)

/-- At every checked scale the sum over any finite collection of
observable valuations is strictly below the exceptional-slope density. -/
theorem edge_weight_budget_252 {e q : ℕ} (he : 1 ≤ e) (hu : e ≤ 249)
    (hq : q = 2 ^ (2 ^ e)) {S : Finset ℕ}
    (hs : ∀ v ∈ S, 0 < v ∧ ∃ c : ℝ, 0 < c ∧ SparseMisses v c) :
    ∑ v ∈ S, edgeWeight v < 1 / ((q-1 : ℕ) : ℝ) := by
  have hp : 1 < q := by rw [hq]; exact one_lt_pow₀ (by decide) (by positivity)
  have hq' : (0:ℝ) < ((q-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  by_cases hr : RiemannHypothesis
  · let t := (1 / ((q-1 : ℕ) : ℝ))/2
    have ht : EdgeUpper 1 0 t := by
      intro N
      obtain ⟨a,L,_,hl,h⟩ := (edgeRise_sparse_iff_RH (by norm_num : (0:ℝ) < 1)).mpr
        hr t (by unfold t; positivity) 0 N
      exact ⟨a,L,hl.le,h.le⟩
    exact (ht.sum_le le_rfl hs).trans_lt (half_lt_self (by positivity))
  have hd : 0 < maximalDisplacement :=
    lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hr))
  obtain ⟨j,hj,hp⟩ := ((eventually_ge_atTop 4).and
    (slopeRate_tendsto.eventually_const_lt hd)).exists
  have ht : EdgeUpper 1 0 (1 / ((q-1 : ℕ) : ℝ)) := by
    intro N
    obtain ⟨a,L,_,hl,h⟩ := edge_sparse_252 he hu hq (by norm_num : (0:ℝ) < 1)
      (ε := 1 / ((q-1 : ℕ) : ℝ)) (by rw [div_mul_cancel₀ _ hq'.ne']) 0 N
    exact ⟨a,L,hl.le,h.le⟩
  exact ht.sum_lt le_rfl hj hp hs

/-- No valuation with reciprocal stride strictly above the checked
ceiling can give the full-stream block obstruction at zero. -/
theorem EdgeBlocks.scale_floor_252 {e q v : ℕ} (he : 1 ≤ e) (hu : e ≤ 249)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) (h : EdgeBlocks v C 0) :
    2^e ≤ v+1 := by
  have hp : 1 < q := by rw [hq]; exact one_lt_pow₀ (by decide) (by positivity)
  have hq' : (0:ℝ) < ((q-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  by_contra! ht
  have hl : 2^(v+1) < q-1 := by
    have h₁ : 2^(v+1+1) ≤ q := by
      rw [hq]
      exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ht
    have h₂ : 1 < (2:ℕ)^(v+1) := one_lt_pow₀ (by decide) (by omega)
    rw [pow_succ] at h₁
    omega
  have hlt : 1 / ((q-1 : ℕ) : ℝ) * (2:ℝ)^(v+1) < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hq']
    exact_mod_cast hl
  obtain ⟨N,hN⟩ := h.density (by positivity) hlt
  obtain ⟨a,L,_,hl',hh⟩ := edge_sparse_252 he hu hq hC
    (ε := 1 / ((q-1 : ℕ) : ℝ)) (by rw [div_mul_cancel₀ _ hq'.ne']) 0 N
  exact hh.not_ge (hN a L hl'.le)

/-- The explicit cofinal test is attained unconditionally through j = 245
by using e = 249. Leave q symbolic throughout. -/
theorem edge_probe_through_245 {e q j : ℕ} (hj : 5 ≤ j)
    (hje : j + 4 ≤ e) (hu : e ≤ 249) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe j (cubeBudget j)) := by
  have ht : 2 * (cubeBudget j - 1) + 1 < 2^8 := by
    unfold cubeBudget
    omega
  have hidx : runIndex (j-4) (cubeBudget j - 1) < 2^e := by
    unfold runIndex
    refine (Nat.mul_lt_mul_of_pos_left ht (show 0 < (2:ℕ)^(j-4) by positivity)).trans_le ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have hstride : 2 ^ runIndex (j-4) (cubeBudget j - 1) ≤ q - 1 := by
    have hlt : 2 ^ runIndex (j-4) (cubeBudget j - 1) < q := by
      rw [hq]
      exact pow_lt_pow_right₀ (by decide) hidx
    omega
  have htol : 1 ≤ edgeProbe j (cubeBudget j) * ((q-1 : ℕ) : ℝ) := by
    rw [edgeProbe,div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact_mod_cast hstride
  intro N
  obtain ⟨a,L,_,hl,h⟩ := edge_sparse_252 (by omega : 1 ≤ e) hu hq hC htol 0 N
  exact ⟨a,L,hl.le,h.le⟩

/-- Uniformity over all starts is equivalent to RH at any fixed positive threshold. -/
theorem edge_uniform_iff_RH {C : ℝ} (hC : 0 < C) :
    UniformNegligible (edgeRise C 0) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (edgeRise_sparse_iff_RH hC).mp
    intro ε hε A K
    obtain ⟨N,hN⟩ := h ε hε
    exact ⟨A,N+K+1,le_rfl,by omega,hN _ _ (by omega)⟩
  intro hr ε hε
  obtain ⟨e,he⟩ := exists_nat_gt (1/ε)
  let q : ℕ := 2^(2^e)
  have h₁ : e ≤ q-1 := by
    have hpow (n : ℕ) : n < 2^n := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    have h := hpow (2^e)
    have := hpow e
    unfold q
    omega
  have hε' : 1 < ε*((q-1 : ℕ) : ℝ) := by
    rw [mul_comm,← div_lt_iff₀ hε]
    exact he.trans_le (Nat.cast_le.mpr h₁)
  refine edge_ceiling (e := e) (q := q) rfl hC ?_ hε'
  apply band_of_limits _ (half_pos hC)
  intro i hi _
  apply prime_limit_of_neg_rates hi
  intro z hz
  exact (rate_lt hi hz).trans_le ((le_abs_self _).trans ((displacement_le_maximal hz).trans
    (maximalDisplacement_eq_zero_iff_RH.mpr hr).le))

#print axioms edge_thin_252
#print axioms edge_sparse_252
#print axioms edge_ceiling_252
#print axioms edge_weight_budget_252
#print axioms EdgeBlocks.scale_floor_252
#print axioms edge_probe_through_245
#print axioms edge_uniform_iff_RH
end RiemannResearch.Analysis.PrimeRuns
