/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunBanachDensity
import RiemannResearch.Analysis.RunIntervalSaving
import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.Analysis.RunVerifiedHeight
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunTriangleWindows
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Lower bounds from single finite prime sums

Only the even reading enters the overshoot test. The following odd reading
has slope four and converges unconditionally. A positive fixed buffer below
one half absorbs its error. The checked finite range does not imply the
required recurrence on unbounded bands.

At k = 0 count the r for which the finite prime sum at the even center
exceeds its main term plus c times the normalization. At c = 0 this is
just the sign of the prime error. For c < 1/2 an outgoing unit jump
eventually requires such an excess. A higher positive c makes excesses
less frequent and improves the lower bound. For -1/2 < c < 1/2 the
criterion for RH is that these lower bounds reach 2M on unbounded bands.
No proof of this recurrence is assumed in the comparison.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray JumpWindow

def primeExcessFlag (j k : ℕ) (c : ℝ) (r : ℕ) : ℝ :=
  let h := runCenter (runIndex (testValuation j k) r)
  if runMain j h + c * runScale j h < runPrimeSum j h then 1 else 0

theorem primeExcess_range (j k : ℕ) (c : ℝ) (r : ℕ) :
    0 ≤ primeExcessFlag j k c r ∧ primeExcessFlag j k c r ≤ 1 := by
  unfold primeExcessFlag
  dsimp only
  split <;> norm_num

private theorem primeExcess_zero (j k : ℕ) (c : ℝ) (r : ℕ) :
    primeExcessFlag j k c r = 0 ↔
      -c ≤ runReading j (runCenter (runIndex (testValuation j k) r)) := by
  unfold primeExcessFlag runReading
  dsimp only
  rw [le_div_iff₀ (Real.exp_pos _)]
  unfold runScale
  split <;> constructor <;> intro h <;> linarith

theorem jump_le_primeExcess {j : ℕ} (hj : 4 ≤ j) (k : ℕ) {c : ℝ} (hc : c < 1 / 2) :
    ∀ᶠ r in atTop, jumpTest j k 0 r ≤ primeExcessFlag j k c r := by
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  let v := testValuation j k
  have hodd (r : ℕ) : runSlope (runIndex v r + 1) = 4 := by
    have hd : 2 ∣ runIndex v r :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
    rw [runSlope,Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ runIndex v r + 1)]
    simp
  have hsucc : Tendsto (fun r => runIndex v r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ (runIndex v r)) (runIndex_tendsto v)
  have hlim := (prime_limit_of_checked (by norm_num) checkedBelow_edge_grid
    (j := 4) le_rfl (by norm_num)).comp (runCenter_tendsto.comp hsucc)
  filter_upwards [hlim.eventually_lt_const (show (1:ℝ)/2 < 1-c by linarith)] with r hr
  by_cases hz : primeExcessFlag j k c r = 0
  · have hlow := (primeExcess_zero j k c r).mp hz
    have hsmall : riseAt v r ≤ 1 := by
      simp only [riseAt,runDifference,sampled,hodd,runSlope_on,show
        4 + (v+1).factorization 2 = j from hs]
      change runReading 4 (runCenter (runIndex v r + 1)) < 1-c at hr
      change -c ≤ runReading j (runCenter (runIndex v r)) at hlow
      linarith only [hr,hlow]
    rw [hz,jumpTest,jumpFlag,mul_zero,Real.exp_zero,if_neg (not_lt.mpr hsmall)]
  · have he : primeExcessFlag j k c r = 1 ∨ primeExcessFlag j k c r = 0 := by
      unfold primeExcessFlag
      dsimp only
      split <;> simp
    rw [he.resolve_right hz]
    exact (jumpTest_range _ _ _ _).2

/-- Only one prescribed progression per slope, with no adjacent reading. -/
def primeScore (j : ℕ) (c : ℝ) : ℝ :=
  max (1 / 2 - lowerDensity (primeExcessFlag j 0 c)) 0

def primeBand (M : ℕ) (c : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc M (M^2), primeScore j c

theorem primeBand_le {M : ℕ} (hm : 4 ≤ M) {c : ℝ} (hc : c < 1 / 2) :
    primeBand M c ≤ bandSaving M (fun _ => 0) := by
  apply Finset.sum_le_sum
  intro j hj
  have h := density_tail_le (jumpTest_range j 0 0) (primeExcess_range j 0 c)
    (jump_le_primeExcess (hm.trans (Finset.mem_Icc.mp hj).1) 0 hc)
  exact (max_le_max (sub_le_sub_left h _) le_rfl).trans (rowSaving_le_best j 0 0)

private theorem primeScore_full {j : ℕ} {c : ℝ} (hc : -1 / 2 < c)
    (h : Tendsto (runReading j) atTop (𝓝 (1 / 2))) :
    primeScore j c = 1 / 2 := by
  have ht := h.comp (runCenter_tendsto.comp (runIndex_tendsto (testValuation j 0)))
  have hz : lowerDensity (primeExcessFlag j 0 c) = 0 := by
    apply density_eventually_zero (primeExcess_range _ _ _)
    filter_upwards [ht.eventually_const_lt (show -c < 1 / 2 by linarith)] with r hr
    exact (primeExcess_zero _ _ _ _).mpr hr.le
  rw [primeScore,hz]
  norm_num

/-- Unconditional arithmetic contribution of every checked slope in the band. -/
theorem primeBand_checked (M : ℕ) {c : ℝ} (hc : -1 / 2 < c) :
    ((Finset.Icc M (M^2) ∩ Finset.Icc 4 252).card : ℝ) / 2 ≤ primeBand M c := by
  let F := Finset.Icc M (M^2) ∩ Finset.Icc 4 252
  have he (j : ℕ) (hj : j ∈ F) : primeScore j c = 1 / 2 := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hj).2
    have hu' : (j:ℝ) ≤ 252 := by exact_mod_cast hu
    exact primeScore_full hc (prime_limit_of_checked (by norm_num) checkedBelow_edge_grid
      hl (by linarith))
  calc
    _ = ∑ _j ∈ F, (1:ℝ)/2 := by rw [Finset.sum_const,nsmul_eq_mul]; unfold F; ring
    _ = ∑ j ∈ F, primeScore j c := Finset.sum_congr rfl fun j hj => (he j hj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left)
      (fun _ _ _ => le_max_right _ _)

/-- On RH even the individual prescribed progression attains the ceiling.
The exceptional initial segment can depend on j and k. -/
theorem rowSaving_of_RH (h : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) (k : ℕ)
    {b : ℝ} (hb : 0 ≤ b) : rowSaving j k b = 1 / 2 := by
  have ht := (prime_limit_of_RH h hj).comp
    (runCenter_tendsto.comp (runIndex_tendsto (testValuation j k)))
  have hz : jumpDensity j k b = 0 := by
    apply density_eventually_zero (jumpTest_range _ _ _)
    filter_upwards [ht.eventually_const_lt (show -(0:ℝ) < 1 / 2 by norm_num),
      jump_le_primeExcess hj k (show (0:ℝ) < 1 / 2 by norm_num)] with r hr hle
    rw [(primeExcess_zero j k 0 r).mpr hr.le] at hle
    have hm : jumpTest j k b r ≤ jumpTest j k 0 r := by
      have hn : 0 ≤ runCenter (runIndex (testValuation j k) r) :=
        (Nat.cast_nonneg _).trans (le_runCenter _)
      have he := Real.one_le_exp (mul_nonneg hn hb)
      unfold jumpTest jumpFlag
      rw [mul_zero,Real.exp_zero]
      split <;> split <;> linarith
    exact le_antisymm (hm.trans hle) (jumpTest_range _ _ _ _).1
  rw [rowSaving,hz]
  norm_num

private theorem band_card {M : ℕ} (hm : 4 ≤ M) :
    ((Finset.Icc M (M^2)).card : ℝ) = (M:ℝ)^2 - M + 1 := by
  rw [Nat.card_Icc,Nat.cast_sub (by nlinarith : M ≤ M^2 + 1)]
  push_cast
  ring

/-- The two numerical scores agree with the full band count. The prime
threshold has no upper restriction and the jump thresholds may vary. -/
theorem saturation_of_RH (h : RiemannHypothesis) {M : ℕ} (hm : 4 ≤ M)
    {c : ℝ} (hc : -1 / 2 < c) {d : ℕ → ℝ}
    (hd : ∀ j ∈ Finset.Icc M (M ^ 2), 0 ≤ d j) :
    primeBand M c = ((M:ℝ)^2 - M + 1) / 2 ∧
    bandSaving M d = ((M:ℝ)^2 - M + 1) / 2 := by
  have count : (∑ _j ∈ Finset.Icc M (M^2), (1:ℝ)/2) =
      ((M:ℝ)^2 - M + 1) / 2 := by
    rw [Finset.sum_const,nsmul_eq_mul,band_card hm]
    ring
  constructor
  · exact (Finset.sum_congr rfl fun j hj => primeScore_full hc
      (prime_limit_of_RH h (hm.trans (Finset.mem_Icc.mp hj).1))).trans count
  · apply Eq.trans _ count
    apply Finset.sum_congr rfl
    intro j hj
    exact le_antisymm (bestSaving_bounds _ _).2
      ((rowSaving_of_RH h (hm.trans (Finset.mem_Icc.mp hj).1) 0 (hd j hj)).symm.trans_le
        (rowSaving_le_best _ _ _))

/-- Exact saturation of the original unit-jump test and prime test. -/
theorem exact_saturation (h : RiemannHypothesis) {M : ℕ} (hm : 4 ≤ M)
    {c : ℝ} (hc : -1 / 2 < c) :
    primeBand M c = bandSaving M (fun _ => 0) ∧
    bandSaving M (fun _ => 0) = ((M:ℝ)^2 - M + 1) / 2 := by
  obtain ⟨hp,hs⟩ := saturation_of_RH h hm hc (d := fun _ => 0) (fun _ _ => le_rfl)
  exact ⟨hp.trans hs.symm,hs⟩

theorem primeBand_iff_RH {c : ℝ} (hl : -1 / 2 < c) (hu : c < 1 / 2) :
    (∃ᶠ M : ℕ in atTop, 2*(M:ℝ) ≤ primeBand M c) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply bandSaving_iff_RH.mp
    intro s hs
    apply (h.and_eventually (eventually_ge_atTop 4)).mono
    rintro M ⟨hm,h4⟩
    have h4' : (4:ℝ) ≤ M := by exact_mod_cast h4
    calc
      _ ≤ (2*(M:ℝ))^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
      _ ≤ _ := by rw [Real.rpow_one]; exact hm.trans (primeBand_le h4 hu)
  · intro h
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (6:ℕ)] with M hm
    have hm' : (6:ℝ) ≤ M := by exact_mod_cast hm
    have hs := saturation_of_RH h (show 4 ≤ M by omega) hl
      (d := fun _ => 0) (fun _ _ => le_rfl)
    rw [hs.1]
    nlinarith

/-- A checked-height result for all progressions. At the unit threshold
this covers 4 through 252. Above that range the sufficient threshold
increases to 1/2, outside the limit hypothesis of the strip criterion. -/
def checkedThreshold (j : ℕ) : ℝ :=
  max 0 ((2 * (j : ℝ) + 3 / 4 - (22467 / 1000 : ℝ)^2) / (4 * (j : ℝ)))

theorem checked_row_full {j : ℕ} (hj : 4 ≤ j) (k : ℕ) {b : ℝ}
    (hb : checkedThreshold j ≤ b) : rowSaving j k b = 1 / 2 := by
  obtain ⟨h0,h1⟩ := max_le_iff.mp hb
  have hp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hc := (div_le_iff₀ (by positivity : 0 < 4 * (j : ℝ))).mp h1
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  have ht := rise_small_of_rates hv hs h0 (fun _ hz =>
    rate_lt_of_checked (by norm_num) checkedBelow_edge_grid hj h0 (by linarith only [hc]) hz)
  have hz : jumpDensity j k b = 0 := by
    apply density_eventually_zero (jumpTest_range _ _ _)
    filter_upwards [ht.eventually_lt_const zero_lt_one] with r hr
    rw [Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _),one_mul] at hr
    rw [jumpTest,jumpFlag,if_neg (not_lt.mpr hr.le)]
  rw [rowSaving,hz]
  norm_num

theorem checked_band_full {M : ℕ} (hm : 4 ≤ M) {d : ℕ → ℝ}
    (hd : ∀ j ∈ Finset.Icc M (M ^ 2), checkedThreshold j ≤ d j) :
    bandSaving M d = ((Finset.Icc M (M^2)).card : ℝ) / 2 := by
  calc
    _ = ∑ _j ∈ Finset.Icc M (M^2), (1:ℝ)/2 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact le_antisymm (bestSaving_bounds _ _).2
        ((checked_row_full (hm.trans (Finset.mem_Icc.mp hj).1) 0 (hd j hj)).symm.trans_le
          (rowSaving_le_best _ _ _))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

#print axioms exact_saturation
#print axioms saturation_of_RH
#print axioms checked_row_full
#print axioms checked_band_full
#print axioms jump_le_primeExcess
#print axioms primeBand_le
#print axioms primeBand_checked
#print axioms primeBand_iff_RH

end RiemannResearch.Analysis.PrimeRuns
