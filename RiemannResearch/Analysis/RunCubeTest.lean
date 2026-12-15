import RiemannResearch.Analysis.RunRecurrentCube
import RiemannResearch.Analysis.RunCubeSpectrum
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunTrough
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunObservationDensity
import RiemannResearch.Analysis.RunUniformDensity
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A finite progression budget at every slope

The shifts, starting positions and density constants can depend on the
progression. Only cofinally many slopes need pass. The arithmetic
existence of those slopes remains open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def cubeBudget (j : ℕ) := 2 * ((j-2) / 5)

def cubeTest (j : ℕ) (u : ℝ) : Prop :=
  ∀ k < cubeBudget j, recurrentCube
    (fun r => jumpLog (runIndex (testValuation j k) r) ≤ u) (cubeBudget j - 1)

theorem cubeTest_bound {j : ℕ} (hj : 4 ≤ j) {u : ℝ} (hu : 0 ≤ u)
    (h : cubeTest j u) : slopeRate j ≤ u := by
  by_contra! hp
  obtain ⟨B,hB,hbad⟩ := subcritical_cube_exceptions hj (hu.trans_lt hp)
  have hc : (signedLeaders j).card ≤ cubeBudget j := by
    have ht := leading_test_budget hj (slopeRate_nonneg j)
    rw [signedLeaders_card,cubeBudget]
    omega
  have hsub : (Finset.range (cubeBudget j)).image (testValuation j) ⊆ B := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hv,hs⟩ := testValuation_spec hj k
    by_contra hn
    exact hbad _ hn hv hs u hu hp _ (by omega : (signedLeaders j).card ≤ cubeBudget j - 1 + 1)
      (h k (Finset.mem_range.mp hk))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (testValuation_strictMono j).injective,
    Finset.card_range] at hle
  omega

theorem cubeTest_of_lt {j : ℕ} (hj : 4 ≤ j) {u : ℝ} (hu : slopeRate j < u) :
    cubeTest j u := by
  intro k _
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (jumpLog_upper hv hs hu)
  apply recurrentCube_of_blocks
  intro A
  exact ⟨A+N,by omega,fun i _ => (hN _ (by omega)).le⟩

theorem cubeTest_rate_iff {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 ≤ b) :
    (∀ u : ℝ, b < u → cubeTest j u) ↔ slopeRate j ≤ b := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨u,hu,hu'⟩ := exists_between hlt
    exact hu'.not_ge (cubeTest_bound hj (hb.trans hu.le) (h u hu))
  · exact fun h u hu => cubeTest_of_lt hj (h.trans_lt hu)

/-- Even at a tied slope a bounded number of progressions has to be
excluded, uniformly over all subcritical thresholds. -/
theorem subcritical_uniform_all_slopes {j : ℕ} (hj : 4 ≤ j) (hp : 0 < slopeRate j) :
    ∃ B : Finset ℕ, B.card < (signedLeaders j).card ∧
      ∀ v ∉ B, 0 < v → 4 + (v + 1).factorization 2 = j →
        ∀ u : ℝ, 0 ≤ u → u < slopeRate j →
          UniformNegligible (fun r => jumpLog (runIndex v r) ≤ u) := by
  obtain ⟨B,hB,hs⟩ := subcritical_cube_exceptions hj hp
  refine ⟨B,hB,?_⟩
  intro v hn hv he u hu hu'
  by_contra h
  exact hs v hn hv he u hu hu' (signedLeaders j).card (by omega)
    (recurrentCube_of_not_uniform h _)

theorem cubeTest_cofinal_iff_strip {b : ℝ} (hb : 0 ≤ b) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 b)) (hlo : ∀ᶠ j in atTop, b < β j) :
    (∃ᶠ j : ℕ in atTop, cubeTest j (β j)) ↔ maximalDisplacement ≤ b := by
  constructor
  · intro h
    by_contra! hd
    obtain ⟨u,hu,hu'⟩ := exists_between hd
    obtain ⟨j,hj,h₄,hl,ht,hr⟩ := (h.and_eventually ((eventually_ge_atTop 4).and
      (hlo.and ((hβ.eventually_lt_const hu).and
        (slopeRate_tendsto.eventually_const_lt hu'))))).exists
    exact hr.not_ge ((cubeTest_bound h₄ (hb.trans hl.le) hj).trans ht.le)
  · intro hd
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 4,hlo] with j hj hl
    exact cubeTest_of_lt hj ((slopeRate_le_displacement hj).trans_lt (hd.trans_lt hl))

/-- The threshold zero for the log jump is the unit threshold for both
incident rises on the positive even centers. -/
theorem unit_jump_eventually_of_RH (h : RiemannHypothesis) {j v : ℕ}
    (hj : 4 ≤ j) (hv : 0 < v) (hs : 4 + (v + 1).factorization 2 = j) :
    ∀ᶠ r : ℕ in atTop, jumpLog (runIndex v r) ≤ 0 := by
  have hlim (i : ℕ) (hi : 4 ≤ i) (_ : i ≤ j) :
      Tendsto (runReading i) atTop (𝓝 (1/2)) := by
    apply prime_limit_of_neg_rates hi
    intro z hz
    exact (rate_lt hi hz).trans_le ((le_abs_self _).trans ((displacement_le_maximal hz).trans
      (maximalDisplacement_eq_zero_iff_RH.mpr h).le))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (band_of_limits hlim (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [eventually_ge_atTop (N+1)] with r hr
  let n := runIndex v r
  have he : 2 ∣ n := dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
  have hl : N+1 ≤ n := (show N+1 ≤ 2*r+1 by omega).trans (runIndex_lower v r)
  have h4 (i : ℕ) (ho : ¬ 2 ∣ i) : runSlope i ≤ j := by
    simpa [runSlope, Nat.factorization_eq_zero_of_not_dvd ho] using hj
  have ha := (abs_lt.mp (hN (n-1) (by omega) (h4 _ (by omega)))).1
  have hb := (abs_lt.mp (hN (n+1) (by omega) (h4 _ (by omega)))).2
  obtain ⟨hc,hd⟩ := abs_lt.mp (hN n (by omega) ((runSlope_on v r).trans hs).le)
  have hsmall : adjacentRises n := ⟨by linarith only [ha,hd],by linarith only [hb,hc]⟩
  have hone : jumpSize n = 1 := max_eq_left (max_le hsmall.1 hsmall.2)
  change Real.log (jumpSize n) / runCenter n ≤ 0
  rw [hone,Real.log_one,zero_div]

theorem cofinal_unit_cubes_iff_RH :
    (∃ᶠ j : ℕ in atTop, cubeTest j 0) ↔ RiemannHypothesis := by
  constructor
  · intro h
    by_contra hn
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    obtain ⟨j,hj,h₄,hp⟩ := (h.and_eventually ((eventually_ge_atTop 4).and
      (slopeRate_tendsto.eventually_const_lt hd))).exists
    exact hp.not_ge (cubeTest_bound h₄ le_rfl hj)
  · intro h
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 4] with j hj
    intro k _
    obtain ⟨hv,hs⟩ := testValuation_spec hj k
    obtain ⟨N,hN⟩ := eventually_atTop.mp (unit_jump_eventually_of_RH h hj hv hs)
    apply recurrentCube_of_blocks
    intro A
    exact ⟨A+N,by omega,fun i _ => hN _ (by omega)⟩

theorem cofinal_unit_density_iff_RH :
    (∃ᶠ j : ℕ in atTop, ∀ k < cubeBudget j,
      ¬ UniformNegligible (fun r => jumpLog (runIndex (testValuation j k) r) ≤ 0)) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply cofinal_unit_cubes_iff_RH.mp
    exact h.mono fun j hj k hk => recurrentCube_of_not_uniform (hj k hk) _
  · intro h
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 4] with j hj
    intro k _
    obtain ⟨hv,hs⟩ := testValuation_spec hj k
    exact (PositiveUpperDensity.of_eventually (unit_jump_eventually_of_RH h hj hv hs)).not_uniform

#print axioms cubeTest_rate_iff
#print axioms subcritical_uniform_all_slopes
#print axioms cubeTest_cofinal_iff_strip
#print axioms cofinal_unit_cubes_iff_RH
#print axioms cofinal_unit_density_iff_RH
end RiemannResearch.Analysis.PrimeRuns
