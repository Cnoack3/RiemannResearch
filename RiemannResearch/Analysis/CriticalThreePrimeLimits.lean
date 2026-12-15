/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.CriticalPrimeGapEnergy
import RiemannResearch.Analysis.GapBlockEquicontinuity
import RiemannResearch.Analysis.ThreePrimeGapParseval
import RiemannResearch.Analysis.UnfoldedBlockCompactness
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.Ring

/-! # Critical limits for moving triples of consecutive primes

Source: the Compact Orbit microscopic two-gap question. Keep the
difference between valid-start and count normalization. A single
subsequence works for every limiting frequency and every prime schedule.
The limiting probability is extracted, without identifying it as a
particular random matrix law.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate ZeroOrdinate

/-- Two coordinates in the order of the gaps. -/
def gapPairVector (ξ η : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ξ, η]

/-- Exact count-to-probability normalization, including the two omitted starts. -/
theorem unfoldedAdjacentGapTransform_charFun {T : ℝ} (h : 2 < Ncount 0 T) (ξ η : ℝ) :
    unfoldedAdjacentGapTransform T ξ η =
      charFun (unfoldedBlockLaw T 2 : Measure (EuclideanSpace ℝ (Fin 2))) (gapPairVector ξ η) *
        (validFraction T 2 : ℂ) := by
  have hv : (validFraction T 2 : ℂ) ≠ 0 := by
    simp only [validFraction, Complex.ofReal_div, Complex.ofReal_natCast]
    exact div_ne_zero (by exact_mod_cast (Nat.sub_pos_of_lt h).ne')
      (by exact_mod_cast (Nat.zero_lt_of_lt h).ne')
  rw [charFun_unfoldedBlockLaw h, validBlockTransform_eq h, div_mul_cancel₀ _ hv]
  unfold unfoldedAdjacentGapTransform markedAdjacentGapMean gapBlockTransform
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_mul, Fin.sum_univ_two, gapPairVector, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Nat.add_zero,
    phase, OrdinateLagPhase.phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem unfolded_pair_limit {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))}
    (hμ : Tendsto (fun n => unfoldedBlockLaw (T n) 2) atTop (𝓝 μ)) (ξ η : ℝ) :
    Tendsto (fun n => unfoldedAdjacentGapTransform (T n) ξ η) atTop
      (𝓝 (charFun (μ : Measure (EuclideanSpace ℝ (Fin 2))) (gapPairVector ξ η))) := by
  have h := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ) (gapPairVector ξ η)
  have hv := (validFraction_fixed_limit 2).comp ht
  have hl := h.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hv)
  rw [Complex.ofReal_one, mul_one] at hl
  apply hl.congr'
  filter_upwards [ht.eventually (valid_eventually (fun _ => 2)
    (validFraction_fixed_limit 2))] with n hn
  exact (unfoldedAdjacentGapTransform_charFun (by omega : 2 < Ncount 0 (T n)) ξ η).symm

/-- Stability for arbitrary moving integer orders, measured in unfolded units.
No adjacency requirement is needed for this implication. -/
theorem critical_orders_limit {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))}
    (hμ : Tendsto (fun n => unfoldedBlockLaw (T n) 2) atTop (𝓝 μ))
    (p q r : ℕ → Nat.Primes) (k l : ℕ → ℤ) {ξ η : ℝ}
    (hk : Tendsto (fun n => (k n : ℝ) * logPrimeStep (p n) (q n) /
      (Real.log (T n) / (2 * Real.pi))) atTop (𝓝 ξ))
    (hl : Tendsto (fun n => (l n : ℝ) * logPrimeStep (q n) (r n) /
      (Real.log (T n) / (2 * Real.pi))) atTop (𝓝 η)) :
    Tendsto (fun n => resonantThreePrimeSample (T n) (p n) (q n) (r n) (k n) (l n))
      atTop (𝓝 (charFun (μ : Measure (EuclideanSpace ℝ (Fin 2))) (gapPairVector ξ η))) := by
  have hc := (((hk.sub (tendsto_const_nhds (x := ξ))).abs).add
    ((hl.sub (tendsto_const_nhds (x := η))).abs)).mul
      ((GapBlockEquicontinuity.coefficient_tendsto_one 0).comp ht)
  simp only [sub_self, abs_zero, add_zero, zero_mul] at hc
  have he : Tendsto (fun n => resonantThreePrimeSample (T n) (p n) (q n) (r n) (k n) (l n) -
      unfoldedAdjacentGapTransform (T n) ξ η) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hc
    filter_upwards [ht.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
    let s := Real.log (T n) / (2 * Real.pi)
    have hs : 0 < s := div_pos (Real.log_pos hn) (by positivity)
    have hu := unfoldedAdjacentGapTransform_lipschitz hn.le
      ((k n : ℝ) * logPrimeStep (p n) (q n) / s)
      ((l n : ℝ) * logPrimeStep (q n) (r n) / s) ξ η
    rw [resonantThreePrimeSample_eq]
    have hs' : Real.log (T n) / (2 * Real.pi) ≠ 0 := hs.ne'
    simp only [unfoldedAdjacentGapTransform, s, div_mul_cancel₀ _ hs'] at hu
    simpa only [unfoldedAdjacentGapTransform, GapBlockEquicontinuity.coefficient,
      Nat.sub_zero, Function.comp_apply, mul_div_assoc] using hu
  simpa using he.add (unfolded_pair_limit ht hμ ξ η)

/-- One subsequence independent of both real frequencies, and the moving primes. -/
theorem critical_three_prime_subseq (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    ∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => unfoldedBlockLaw (T (φ n)) 2) atTop (𝓝 μ) ∧
      ∀ p q r : ℕ → Nat.Primes, (∀ n, NextPrime (p n) (q n)) →
        (∀ n, NextPrime (q n) (r n)) →
        ∀ ξ η : ℝ, Tendsto (fun n => roundedThreePrimeSample (T (φ n))
          (p n) (q n) (r n) ξ η) atTop
            (𝓝 (charFun (μ : Measure (EuclideanSpace ℝ (Fin 2))) (gapPairVector ξ η))) := by
  obtain ⟨μ,φ,hφ,hμ⟩ := unfoldedBlockLaw_subseq 2 T ht
  refine ⟨μ,φ,hφ,hμ,?_⟩
  intro p q r hp hq ξ η
  have hT : Tendsto (fun n => T (φ n)) atTop atTop := ht.comp hφ.tendsto_atTop
  have hc := (tendsto_height_div_zero_count.comp hT).const_mul (Real.log 2)
  rw [mul_zero] at hc
  have he : Tendsto (fun n => roundedThreePrimeSample (T (φ n)) (p n) (q n) (r n) ξ η -
      unfoldedAdjacentGapTransform (T (φ n)) ξ η) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hc
    filter_upwards [hT.eventually (eventually_ge_atTop 0)] with n hn
    exact roundedThreePrimeSample_error_consecutive hn (hp n) (hq n) ξ η
  simpa using he.add (unfolded_pair_limit hT hμ ξ η)

/-- Exact boundary for translating a one-gap test by one occurrence. -/
theorem unfolded_pair_boundary (T ξ : ℝ) :
    unfoldedAdjacentGapTransform T 0 ξ - unfoldedAdjacentGapTransform T ξ 0 =
      let u := ξ * (Real.log T / (2 * Real.pi))
      (phase u (cutoffGap T (Ncount 0 T - 2)) - phase u (cutoffGap T 0)) /
        (Ncount 0 T : ℂ) := by
  simp only [unfoldedAdjacentGapTransform, markedAdjacentGapMean, zero_mul, phase_zero, one_mul,
    mul_one, ← sub_div, ← Finset.sum_sub_distrib]
  exact congrArg (fun z => z / (Ncount 0 T : ℂ))
    (Finset.sum_range_sub (fun j => phase (ξ * (Real.log T / (2 * Real.pi)))
      (cutoffGap T j)) (Ncount 0 T - 2))

theorem unfolded_pair_translate_limit (ξ : ℝ → ℝ) :
    Tendsto (fun T => unfoldedAdjacentGapTransform T 0 (ξ T) -
      unfoldedAdjacentGapTransform T (ξ T) 0) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ tendsto_height_div_zero_count
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T ht
  rw [unfolded_pair_boundary]
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [phase_norm, phase_norm]
  linarith

/-- Every possible limiting law has identical one-gap characteristic functions. -/
theorem critical_limit_marginals {T : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))}
    (hμ : Tendsto (fun n => unfoldedBlockLaw (T n) 2) atTop (𝓝 μ)) (ξ : ℝ) :
    charFun (μ : Measure (EuclideanSpace ℝ (Fin 2))) (gapPairVector 0 ξ) =
      charFun (μ : Measure (EuclideanSpace ℝ (Fin 2))) (gapPairVector ξ 0) :=
  sub_eq_zero.mp (tendsto_nhds_unique
    ((unfolded_pair_limit ht hμ 0 ξ).sub (unfolded_pair_limit ht hμ ξ 0))
    ((unfolded_pair_translate_limit (fun _ => ξ)).comp ht))

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.critical_limit_marginals'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms critical_limit_marginals

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.unfoldedAdjacentGapTransform_charFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unfoldedAdjacentGapTransform_charFun

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.critical_orders_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms critical_orders_limit

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.critical_three_prime_subseq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms critical_three_prime_subseq

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
