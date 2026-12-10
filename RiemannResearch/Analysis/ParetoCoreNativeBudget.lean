import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.ConsecutiveRatioGapDecoder
import RiemannResearch.RH.MellinPrefixBudget

/-!
# A full native prime prefix with a vanishing microscopic occupation trace

Use the first omitted prime as a complete conductor cutoff. It covers every
prime used in the native row-major array, so a unit-occupation head retains
all coefficients required for exact recovery. Bertrand's logarithmic bound
for the first primes and the existing Fourier-mode schedule budget show
that its log rank is negligible compared with log height.

Consequently the actual prefix-budget compression tends to zero in nuclear
norm on windows whose frequency mass is O(1 / log height), even while all
native rewards remain exactly recoverable. This separates finite arithmetic
recovery from a nontrivial microscopic particle limit.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
open ActualInfinitePrimeTorus PrimeOrbitCosine SharedArray
open RiemannResearch.RH.Pareto
open MellinFrequency PositiveOccupations

/-- The first omitted prime is a convenient complete conductor cutoff. -/
def nativePrefixRank (n m : ℕ) : ℕ := orderedPrime (dimension n m)

theorem nativePrime_lt_prefixRank (n m : ℕ) (j : Fin n) (r : ℕ) (hr : r < 3 * m) :
    (orderedPrime (j.val * (3 * m) + r) : ℕ) < nativePrefixRank n m := by
  change (orderedPrime (j.val * (3 * m) + r) : ℕ) < (orderedPrime (dimension n m) : ℕ)
  apply orderedPrime_strictMono
  calc
    j.val * (3 * m) + r < j.val * (3 * m) + 3 * m := Nat.add_lt_add_left hr _
    _ = (j.val + 1) * (3 * m) := by ring
    _ ≤ n * (3 * m) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
    _ = dimension n m := by unfold dimension; ring

/-- Every core coefficient needed by every native cell lies in the unit head. -/
theorem nativePrime_prefixBudget_unit (n m : ℕ) (j : Fin n) (r : ℕ)
    (hr : r < 3 * m)
    (k : Fin ((orderedPrime (j.val * (3 * m) + r) : ℕ) - 2 + 1)) :
    prefixBudgetOccupation (nativePrefixRank n m) k.val = 1 := by
  apply prefixBudgetOccupation_head
  exact lt_of_le_of_lt
    ((Nat.lt_succ_iff.mp k.isLt).trans (Nat.sub_le _ _))
    (nativePrime_lt_prefixRank n m j r hr)

theorem nativePrefixRank_log_bound (n m : ℕ) :
    Real.log ((nativePrefixRank n m : ℝ) + 1) ≤ (dimension n m : ℝ) + 2 := by
  have hmem : (orderedPrime (dimension n m) : ℕ) ∈ firstPrimes (dimension n m + 1) := by
    unfold firstPrimes
    apply Finset.mem_image.mpr
    exact ⟨dimension n m, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
  have hp := ((firstPrimes_spec (dimension n m + 1)).2 _ hmem).2
  have hN1 : (1 : ℝ) ≤ nativePrefixRank n m := by
    exact_mod_cast (orderedPrime (dimension n m)).property.one_le
  have hN0 : (0 : ℝ) < nativePrefixRank n m := zero_lt_one.trans_le hN1
  calc
    _ ≤ Real.log (2 * (nativePrefixRank n m : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log (nativePrefixRank n m : ℝ) :=
      Real.log_mul (by norm_num) hN0.ne'
    _ ≤ _ := by
      have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      change Real.log (nativePrefixRank n m : ℝ) ≤ ((dimension n m + 1 : ℕ) : ℝ) at hp
      push_cast at hp
      linarith

private theorem natCast_le_two_pow (D : ℕ) : (D : ℝ) ≤ (2 : ℝ)^D := by
  induction D with
  | zero => norm_num
  | succ D ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ)^D := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    nlinarith

private theorem dimension_le_mode_numerator {n m : ℕ} (hn : 1 ≤ n) :
    (dimension n m : ℝ) ≤ (2 * (cutoff n : ℝ) + 1) ^ (dimension n m) := by
  have hn0 : 0 < n := Nat.succ_le_iff.mp hn
  have hcut : (1 : ℝ) ≤ (cutoff n : ℝ) := by
    have hc : 0 < cutoff n := by unfold cutoff; positivity
    exact_mod_cast (Nat.succ_le_of_lt hc)
  exact (natCast_le_two_pow _).trans
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith) _)

/-- The existing mode-error budget already pays for the complete prime
conductor prefix. No new prime-counting asymptotic is needed. -/
theorem nativePrefixRank_log_div_log_tendsto {r m : ℝ → ℕ}
    (hs : ScheduleLimits r m) :
    Tendsto (fun T => Real.log ((nativePrefixRank (r T) (m T) : ℝ) + 1) /
      Real.log T) atTop (𝓝 0) := by
  have hd : Tendsto (fun T => (dimension (r T) (m T) : ℝ) / Real.log T)
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hs.modes
    · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0] with T hT
      exact div_nonneg (Nat.cast_nonneg _) hT
    · filter_upwards [hs.rows_atTop.eventually_ge_atTop 1,
        Real.tendsto_log_atTop.eventually_ge_atTop 0] with T hn hT
      exact div_le_div_of_nonneg_right (dimension_le_mode_numerator hn) hT
  have hc : Tendsto (fun T : ℝ => (2 : ℝ) / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hu : Tendsto (fun T => ((dimension (r T) (m T) : ℝ) + 2) / Real.log T)
      atTop (𝓝 0) := by simpa only [add_div, zero_add] using hd.add hc
  apply squeeze_zero' _ _ hu
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0] with T hT
    apply div_nonneg _ hT
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (nativePrefixRank (r T) (m T))])
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0] with T hT
    exact div_le_div_of_nonneg_right (nativePrefixRank_log_bound (r T) (m T)) hT

/-- The budget expression vanishes under the GUE frequency-mass bound,
while the unit head still covers every native prime. For finite windows,
the compression theorem turns this budget into nuclear-norm convergence. -/
theorem nativePrefixBudget_mass_budget_tendsto_zero
    (height : ℕ → ℝ) (hheight : Tendsto height atTop atTop)
    (B : ℕ → Set ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hwindow : ∀ᶠ k : ℕ in atTop,
      frequencyMeasure.real (B k) ≤ C / Real.log (height k)) :
    Tendsto (fun k => frequencyMeasure.real (B k) *
      (4 * Real.log ((nativePrefixRank (rows (height k)) (mesh (height k)) : ℝ) + 1) + 258))
      atTop (𝓝 0) := by
  let N := fun k => nativePrefixRank (rows (height k)) (mesh (height k))
  have hr : Tendsto (fun k => Real.log ((N k : ℝ) + 1) / Real.log (height k))
      atTop (𝓝 0) :=
    (nativePrefixRank_log_div_log_tendsto cubic_schedule_limits).comp hheight
  have hc : Tendsto (fun k => (258 : ℝ) / Real.log (height k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hheight)
  have hu : Tendsto (fun k => (C / Real.log (height k)) *
      (4 * Real.log ((N k : ℝ) + 1) + 258)) atTop (𝓝 0) := by
    have hh := ((hr.const_mul 4).add hc).const_mul C
    simp only [mul_zero, zero_add] at hh
    apply hh.congr'
    exact Eventually.of_forall fun k => by simp only [div_eq_mul_inv]; ring
  have hcost (k : ℕ) : 0 ≤ 4 * Real.log ((N k : ℝ) + 1) + 258 := by
    have hl := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (N k)] :
      (1 : ℝ) ≤ (N k : ℝ) + 1)
    linarith
  have hbudget : Tendsto (fun k => frequencyMeasure.real (B k) *
      (4 * Real.log ((N k : ℝ) + 1) + 258)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hu
    · exact Eventually.of_forall fun k => mul_nonneg (by positivity) (hcost k)
    · filter_upwards [hwindow,
        (Real.tendsto_log_atTop.comp hheight).eventually_ge_atTop 0] with k hk hlog
      exact mul_le_mul hk le_rfl (hcost k) (div_nonneg hC hlog)
  exact hbudget

end RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
