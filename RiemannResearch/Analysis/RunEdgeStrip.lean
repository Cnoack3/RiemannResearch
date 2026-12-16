import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunVerifiedHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A single threshold on the full stream of upward prime differences

Source: The Critical Line, prime jump distribution. Use the center of
the even endpoint for both incident edges. No slope or progression is
selected by the test. The forward obstruction needs only outgoing edges.
The converse uses fixed slopes on a chosen finite block, with no assertion
of uniform convergence over unbounded slopes.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def evenEdgeCenter (n : ℕ) : ℝ :=
  if 2 ∣ n then runCenter n else runCenter (n+1)

def edgeRise (C b : ℝ) (n : ℕ) : Prop :=
  C * Real.exp (evenEdgeCenter n * b) <
    runDifference 1 (sampled runReading) n

/-- Strictly below the displacement, even the outgoing edges suffice. -/
theorem edgeRise_gaps {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (C : ℝ) : BoundedGaps (edgeRise C b) := by
  obtain ⟨c,hbc,hc⟩ := exists_between hd
  have hc0 := hb.trans hbc.le
  obtain ⟨j,hj,d,hcd,⟨z,hz⟩,_⟩ := leading_above hc0 hc
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
  obtain ⟨B,hB,hg⟩ := rise_gaps_of_mode hj hc0 hm (hcd.le.trans_eq he.symm)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, testValuation j k ∉ B := by
    by_contra! hall
    have hsub : (Finset.range (j+1)).image (testValuation j) ⊆ B := by
      intro v hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact hall k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (testValuation_strictMono j).injective,
      Finset.card_range] at hcard
    omega
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  let v := testValuation j k
  apply lift_gaps (v := v)
  apply (hg _ hk hv hs).eventually_mono
  have ht := (runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const (sub_pos.mpr hbc)
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop C)]
    with r hr hp
  let n := runIndex v r
  have hn : 2 ∣ n := dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
  change C ≤ Real.exp (runCenter n * (c-b)) at hr
  change C * Real.exp (evenEdgeCenter n * b) < riseAt v r
  rw [evenEdgeCenter,if_pos hn]
  apply lt_of_le_of_lt _ hp
  refine (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, mul_sub, sub_add_cancel]

private theorem edge_block {b C : ℝ} (hb : 0 ≤ b) (hd : maximalDisplacement ≤ b)
    (hC : 0 < C) :
    LongRuns (fun n => ¬ edgeRise C b n) := by
  let Y := sampled runReading
  have blocks : LongRuns (fun n =>
      |Y n - 1/2| < C/2 * Real.exp (runCenter n * b) ∧
      (runSlope n = 4 → |Y n - 1/2| < C/2)) := by
    apply longRuns_fixed (p := fun j t =>
      |runReading j t - 1/2| < C/2 * Real.exp (t*b) ∧
      (j = 4 → |runReading j t - 1/2| < C/2))
    intro j hj
    have ht := (runTrace_small hj hd).abs
    rw [abs_zero] at ht
    have hr := Metric.tendsto_nhds.mp (prime_comparison j hj) (C/4) (by positivity)
    have ho := Metric.tendsto_nhds.mp
      (prime_limit_of_checked (by norm_num) checkedBelow_evenGrid
        (j := 4) le_rfl (by norm_num)) (C/2) (by positivity)
    filter_upwards [ht.eventually_lt_const (show 0 < C/4 by positivity),hr,ho,
      eventually_ge_atTop (0:ℝ)] with t ht' hr' ho' ht0
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_mul_eq_div,
      div_lt_iff₀ (Real.exp_pos _)] at ht'
    rw [Real.dist_eq] at hr' ho'
    refine ⟨?_,fun he => by subst j; exact ho'⟩
    have hc := le_mul_of_one_le_right (show 0 ≤ C/4 by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg ht0 hb))
    rw [abs_lt] at hr' ht' ⊢
    constructor <;> linarith
  have hodd (n : ℕ) (hn : ¬ 2 ∣ n) : runSlope n = 4 := by
    rw [runSlope,Nat.factorization_eq_zero_of_not_dvd hn]
    simp
  intro L
  obtain ⟨a,ha⟩ := blocks (L+1)
  refine ⟨a,fun n hn hn' => ?_⟩
  obtain ⟨h₁,h₂⟩ := ha n hn (by omega)
  obtain ⟨h₃,h₄⟩ := ha (n+1) (by omega) (by omega)
  have hscale (m : ℕ) := le_mul_of_one_le_right (half_pos hC).le
    (Real.one_le_exp_iff.mpr (mul_nonneg ((Nat.cast_nonneg m).trans (le_runCenter m)) hb))
  apply not_lt.mpr
  change Y (n+1) - Y n ≤ C * Real.exp (evenEdgeCenter n * b)
  by_cases he : 2 ∣ n
  · rw [evenEdgeCenter,if_pos he]
    have h := abs_lt.mp (h₄ (hodd _ (by omega)))
    have h' := abs_lt.mp h₁
    linarith only [h,h',hscale n]
  · rw [evenEdgeCenter,if_neg he]
    have h := abs_lt.mp (h₂ (hodd _ he))
    have h' := abs_lt.mp h₃
    linarith only [h,h',hscale (n+1)]

theorem edgeRise_sparse_iff_strip {C b : ℝ} (hC : 0 < C) (hb : 0 ≤ b) :
    (∀ ε : ℝ, 0 < ε → ∀ A K : ℕ, ∃ a N : ℕ, A ≤ a ∧ K < N ∧
      runFraction (edgeRise C b) a N < ε) ↔ maximalDisplacement ≤ b := by
  rw [← longRuns_iff_sparse_intervals]
  exact ⟨fun h => le_of_not_gt fun hd => gaps_not_long (edgeRise_gaps hb hd C) h,
    fun hd => edge_block hb hd hC⟩

theorem edgeRise_sparse_iff_RH {C : ℝ} (hC : 0 < C) :
    (∀ ε : ℝ, 0 < ε → ∀ A K : ℕ, ∃ a N : ℕ, A ≤ a ∧ K < N ∧
      runFraction (edgeRise C 0) a N < ε) ↔ RiemannHypothesis := by
  rw [edgeRise_sparse_iff_strip hC le_rfl, ← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun h => le_antisymm h maximalDisplacement_nonneg, fun h => h.le⟩

#print axioms edgeRise_gaps
#print axioms edgeRise_sparse_iff_strip
#print axioms edgeRise_sparse_iff_RH

end RiemannResearch.Analysis.PrimeRuns
