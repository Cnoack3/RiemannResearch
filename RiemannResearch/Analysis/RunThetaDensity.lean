import RiemannResearch.Analysis.RunRiseArithmetic
import RiemannResearch.Analysis.RunRiseDensity
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.RunIncrementSpectrum
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A sparse count criterion for the signed prime cancellation

Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Sections 7 and 9.
One chosen progression per slope suffices if the count of successful
signed tests exceeds the explicit exceptional bound by an unbounded amount.
-/
noncomputable section
open Filter
open scoped Topology NNReal ENNReal
namespace RiemannResearch.Analysis.PrimeRuns

open scoped Classical in
def thetaSlopes (k : ℕ → ℕ) (J : ℕ) :=
  (Finset.Icc 4 J).filter fun j =>
    Tendsto (thetaTerm j (testValuation j (k j)) (1/(j:ℝ))) atTop (𝓝 0)

theorem thetaSlopes_subset (k : ℕ → ℕ) (J : ℕ) :
    thetaSlopes k J ⊆ successfulSlopes J := by
  classical
  intro j hj
  obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hj
  have h4 := (Finset.mem_Icc.mp hm).1
  obtain ⟨hv,he⟩ := testValuation_spec h4 (k j)
  have hp : 0 < j := by omega
  have h := (theta_iff_term hv he (by positivity : 0 < 1/(j:ℝ))).mp ht
  refine Finset.mem_filter.mpr ⟨hm,k j,?_⟩
  unfold riseRadius
  rw [← ENNReal.coe_one]
  apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
  simpa only [FormalMultilinearSeries.ofScalars_norm,NNReal.coe_one,one_pow,mul_one,
    norm_zero] using h.norm

theorem thetaSlopes_log_bound (k : ℕ → ℕ) (h : ¬RiemannHypothesis) :
    ∃ N : ℕ, ∀ᶠ J : ℕ in atTop, ((thetaSlopes k J).card:ℝ) ≤
      N + 2 * Real.sqrt J * Real.log (2 * Real.sqrt J) := by
  obtain ⟨N,hN⟩ := successfulSlopes_log_bound h
  refine ⟨N,?_⟩
  filter_upwards [hN] with J hJ
  exact (Nat.cast_le.mpr (Finset.card_le_card (thetaSlopes_subset k J))).trans hJ


private theorem all_thetaSlopes (k : ℕ → ℕ) (h : RiemannHypothesis) (J : ℕ) :
    thetaSlopes k J = Finset.Icc 4 J := by
  classical
  ext j
  refine Finset.mem_filter.trans ⟨And.left,fun hm => ⟨hm,?_⟩⟩
  have hj := (Finset.mem_Icc.mp hm).1
  have hp : 0 < j := by omega
  obtain ⟨hv,he⟩ := testValuation_spec hj (k j)
  exact (theta_iff_term hv he (by positivity : 0 < 1/(j:ℝ))).mpr
    (rise_summable_of_radius (all_progressions_of_RH h hj (k j))).tendsto_atTop_zero

theorem sparse_theta_iff_RH (k : ℕ → ℕ) :
    (∀ N : ℕ, ∃ᶠ J : ℕ in atTop, (N:ℝ) + 2 * Real.sqrt J * Real.log (2 * Real.sqrt J) <
      ((thetaSlopes k J).card:ℝ)) ↔ RiemannHypothesis := by
  constructor
  · intro hg
    by_contra h
    obtain ⟨N,hN⟩ := thetaSlopes_log_bound k h
    obtain ⟨J,hJ,hJ'⟩ := ((hg N).and_eventually hN).exists
    exact hJ.not_ge hJ'
  intro h N
  have ht : Tendsto (fun J : ℕ => 2 * Real.sqrt J) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 2)
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  apply Eventually.frequently
  filter_upwards [(hl.comp ht).eventually_lt_const (by norm_num : (0:ℝ) < 1/8),
    eventually_gt_atTop (2*N+8)] with J hJ hJ'
  have hp : 0 < J := by omega
  change Real.log (2 * Real.sqrt J) / (2 * Real.sqrt J) < 1/8 at hJ
  rw [div_lt_iff₀ (by positivity)] at hJ
  have hl' := mul_lt_mul_of_pos_left hJ (by positivity : 0 < 2 * Real.sqrt J)
  rw [all_thetaSlopes k h,Nat.card_Icc]
  have hN : 2*N + J < 2*(J+1-4) := by omega
  have hN' : (2:ℝ)*N + J < 2*((J+1-4:ℕ):ℝ) := by exact_mod_cast hN
  nlinarith only [hN',hl',Real.sq_sqrt (Nat.cast_nonneg J : (0:ℝ) ≤ J)]

#print axioms sparse_theta_iff_RH
end RiemannResearch.Analysis.PrimeRuns
