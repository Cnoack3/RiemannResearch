import RiemannResearch.Analysis.ReflectedRowTraceBounds
import RiemannResearch.Analysis.SimultaneousPrimeRows

/-!
# Exact horizontal displacement from a fixed-height signed row trace

Fix the positive-height zero prefix through H. The largest absolute
horizontal displacement in this finite set is exactly the growth exponent
of its maximum signed prime-row trace. The logarithmic denominator is the
log of the largest prime in the current n by 3n³ array. The trace uses the
central n³ primes of a row. The maximum includes 1 to define its logarithm
even when the prefix is empty. All limits are in n with H fixed.

For the lower bound, simultaneous recurrence for the finitely many ordinate
phases and the prime number theorem produce one row whose cells are positive
for the whole prefix and whose log primes are within a constant of the
largest. Dropping all summands except a zero with maximum displacement gives
the matching lower power. The constants and onset may depend on H.

As a local criterion, a bounded signed trace across all rows along a
cofinal sequence is equivalent to criticality of every zero in this fixed
prefix. Applying this equivalence at an unbounded family of fixed heights
still requires proving the arithmetic bounds there. This proof does not
use the sampled Airy law or a limiting assumption about prime phases.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- Every sufficiently large array has a row exposing any given off-line
zero in the fixed prefix, with no cancellation from other zeros. -/
theorem eventually_rowTrace_exceeds_of_offline {H : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) (hoff : ρ.re ≠ 1/2) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ j : Fin n, B < reflectedPrimeRowTrace H n j := by
  let d := |ρ.re - 1/2|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hoff)
  obtain ⟨C,_,hr⟩ := simultaneousPrefixRow H
  filter_upwards [hr,reflectedTopLog_tendsto_atTop.eventually_ge_atTop (C + 4*B/d)] with n hj hL
  obtain ⟨j,hj⟩ := hj
  let L := logCell (n^3) n 0 - C
  have hl : 4*B ≤ L*d := (div_le_iff₀ hd).mp (by dsimp [L]; linarith)
  have hpow : B < Real.exp (d*L)/4 := by nlinarith only [hl, Real.add_one_le_exp (d*L)]
  exact ⟨j,hpow.trans_le (reflectedPrimeRowTrace_lower_of_aligned j hj hρ)⟩

theorem reflectedPrimeRowTrace_le_count_of_prefix {H : ℝ}
    (hc : ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2) {n : ℕ} (j : Fin n) :
    reflectedPrimeRowTrace H n j ≤ (Ncount 0 H:ℝ) := by
  have h := reflectedPrimeRowTrace_upper H j
  rw [(fixedPrefixDisplacement_eq_zero_iff_critical H).mpr hc,zero_mul,Real.exp_zero,mul_one] at h
  exact (le_abs_self _).trans h

/-- Local equivalence. Only the signed upper bound on the chosen prefix
is tested. There is no assumption on the earlier prefix bounds. -/
theorem fixedReflectedRowTraceBound_iff_critical (H : ℝ) :
    (∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ j : Fin n, reflectedPrimeRowTrace H n j ≤ B) ↔
    ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  constructor
  · rintro ⟨B,hB⟩ ρ hρ
    by_contra hoff
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_rowTrace_exceeds_of_offline hρ hoff B)
    obtain ⟨n,hn,hu⟩ := hB N
    obtain ⟨j,hj⟩ := hN n hn
    exact (not_lt.mpr (hu j)) hj
  · intro h
    exact ⟨(Ncount 0 H:ℝ), fun N => ⟨N,le_rfl,reflectedPrimeRowTrace_le_count_of_prefix h⟩⟩

private def rowTraceScores (H : ℝ) (n : ℕ) : Finset ℝ :=
  insert 1 (Finset.univ.image (reflectedPrimeRowTrace H n))

/-- Maximum of 1 and the signed central row traces in the n-row array. -/
def reflectedRowTraceMax (H : ℝ) (n : ℕ) : ℝ :=
  (rowTraceScores H n).max' ⟨1,Finset.mem_insert_self _ _⟩

theorem one_le_reflectedRowTraceMax (H : ℝ) (n : ℕ) : 1 ≤ reflectedRowTraceMax H n :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem reflectedPrimeRowTrace_le_max (H : ℝ) {n : ℕ} (j : Fin n) :
    reflectedPrimeRowTrace H n j ≤ reflectedRowTraceMax H n := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem reflectedRowTraceMax_upper (H : ℝ) (n : ℕ) :
    reflectedRowTraceMax H n ≤ ((Ncount 0 H:ℝ)+1) * Real.exp (fixedPrefixDisplacement H * lastLog n) := by
  let y := Real.exp (fixedPrefixDisplacement H * lastLog n)
  have hy : 1 ≤ y := Real.one_le_exp (mul_nonneg (fixedPrefixDisplacement_nonneg H) (lastLog_pos n).le)
  have hn : (0:ℝ) ≤ Ncount 0 H := Nat.cast_nonneg _
  change _ ≤ ((Ncount 0 H:ℝ)+1)*y
  apply Finset.max'_le
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hj
  · exact hy.trans (by nlinarith)
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    have h := (le_abs_self _).trans (reflectedPrimeRowTrace_upper H j)
    change reflectedPrimeRowTrace H n j ≤ (Ncount 0 H:ℝ)*y at h
    nlinarith

/-- The lower constant depends on the fixed prefix. The full exponent is attained. -/
theorem eventually_reflectedRowTraceMax_lower (H : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.exp (fixedPrefixDisplacement H * lastLog n) ≤ reflectedRowTraceMax H n := by
  rcases eq_or_lt_of_le (fixedPrefixDisplacement_nonneg H) with hd | hd
  · refine ⟨1,one_pos,?_⟩
    filter_upwards with n
    simpa only [← hd,zero_mul,Real.exp_zero,one_mul] using one_le_reflectedRowTraceMax H n
  · obtain ⟨ρ,hρ,hw⟩ := exists_max_fixedPrefixDisplacement hd
    obtain ⟨C,_,hr⟩ := simultaneousPrefixRow H
    let d := fixedPrefixDisplacement H
    refine ⟨Real.exp (-(d*C)) / 4, by positivity, ?_⟩
    filter_upwards [hr] with n hj
    obtain ⟨j,hj⟩ := hj
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    have h₁ := reflectedPrimeRowTrace_lower_of_aligned j hj hρ
    rw [hw] at h₁
    calc
      _ = Real.exp (d * (lastLog n - C)) / 4 := by
        change (Real.exp (-(d*C))/4) * Real.exp (d * lastLog n) = _
        rw [div_mul_eq_mul_div, ← Real.exp_add, show -(d*C) + d * lastLog n = d*(lastLog n-C) by ring]
      _ ≤ Real.exp (d * (logCell (n^3) n 0 - C)) / 4 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (lastLog_le_omitted hn) C) hd.le
      _ ≤ reflectedPrimeRowTrace H n j := h₁
      _ ≤ _ := reflectedPrimeRowTrace_le_max H j

/-- For every fixed H the maximum signed trace has growth exponent equal
to the largest absolute displacement in that prefix. -/
theorem reflectedRowTraceMax_log_growth (H : ℝ) :
    Tendsto (fun n : ℕ => Real.log (reflectedRowTraceMax H n) / lastLog n)
      atTop (𝓝 (fixedPrefixDisplacement H)) := by
  obtain ⟨c,hc,hl⟩ := eventually_reflectedRowTraceMax_lower H
  apply log_growth_of_positive_exponential_bounds hc (show (0:ℝ) < (Ncount 0 H:ℝ)+1 by positivity)
  filter_upwards [hl] with n hn
  exact ⟨hn,reflectedRowTraceMax_upper H n⟩

theorem reflectedRowTraceMax_zero_growth_iff_critical (H : ℝ) :
    Tendsto (fun n : ℕ => Real.log (reflectedRowTraceMax H n) / lastLog n) atTop (𝓝 0) ↔
    ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  rw [← fixedPrefixDisplacement_eq_zero_iff_critical H]
  have h := reflectedRowTraceMax_log_growth H
  exact ⟨tendsto_nhds_unique h,fun he => by rwa [he] at h⟩

#print axioms fixedReflectedRowTraceBound_iff_critical
#print axioms reflectedRowTraceMax_log_growth
#print axioms reflectedRowTraceMax_zero_growth_iff_critical

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
