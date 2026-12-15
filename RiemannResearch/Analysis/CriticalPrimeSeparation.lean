/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ClippedGapMass
import RiemannResearch.Analysis.CriticalThreePrimeLimits
import RiemannResearch.Analysis.ZeroDPPCollisionLoss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Critical three-prime samples stay away from one

Source: the Compact Orbit growing-orders question. The phase bound uses
the clipped first gap to see positive mass, and the full first moment
to control phase wrapping. Both frequencies can be nonzero.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate ZeroOrdinate ZeroDPPCollisionLoss

/-- The actual phase argument on two successive unfolded gaps. -/
def adjacentAngle (T ξ η : ℝ) (j : ℕ) : ℝ :=
  ξ * scaledGap T j + η * scaledGap T (j + 1)

/-- Exact signed deficit, retaining the two end starts. -/
theorem adjacent_cosine_identity {T : ℝ} (hn : 0 < Ncount 0 T) (ξ η : ℝ) :
    ∑ i ∈ Finset.range (Ncount 0 T - 2), (1 - Real.cos (adjacentAngle T ξ η i)) =
      ((Ncount 0 T - 2 : ℕ) : ℝ) -
      (unfoldedAdjacentGapTransform T ξ η).re * (Ncount 0 T : ℝ) := by
  have hN : (0 : ℝ) < Ncount 0 T := by exact_mod_cast hn
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  congr 1
  unfold unfoldedAdjacentGapTransform markedAdjacentGapMean
  rw [Complex.div_natCast_re, div_mul_cancel₀ _ hN.ne', Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [phase_zero, one_mul]
  simp only [phase, ← Complex.exp_add, Complex.exp_re, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im, zero_mul, mul_zero, sub_zero, add_zero, mul_one, zero_add, Real.exp_zero,
    one_mul, adjacentAngle, scaledGap, mul_assoc]

private theorem phase_clip {δ b w x : ℝ} (hd : 0 < δ) (hb : 0 < b)
    (hw : 0 ≤ w) (hx : b * x ≤ w) :
    (1 - Real.cos (b * δ)) * min 1 x ≤
      (1 - Real.cos (b * δ)) * (δ + w) + (1 - Real.cos w) := by
  have hq := sub_nonneg.mpr (Real.cos_le_one (b * δ))
  by_cases he : min 1 x ≤ δ + w
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left he hq)
      (sub_nonneg.mpr (Real.cos_le_one w))
  have hu : w ≤ Real.pi := by linarith only [he, min_le_left (1 : ℝ) x, hd, Real.pi_gt_three]
  have hδ : δ ≤ x := by linarith only [he, min_le_right (1 : ℝ) x, hw]
  have hl := Real.cos_le_cos_of_nonneg_of_le_pi (mul_pos hb hd).le hu
    ((mul_le_mul_of_nonneg_left hδ hb.le).trans hx)
  refine (mul_le_of_le_one_right hq (min_le_left _ _)).trans ?_
  exact le_add_of_nonneg_of_le (mul_nonneg hq (add_nonneg hd.le hw))
    (sub_le_sub_left hl 1)

private theorem gap_sum_bound {T : ℝ} (ht : 1 < T) (hn : 2 < Ncount 0 T) (r : ℕ)
    (hr : r ≤ 1) :
    (∑ i ∈ Finset.range (Ncount 0 T - 2), scaledGap T (i + r)) ≤ normalizer T := by
  have hp : 0 ≤ Real.log T / (2 * Real.pi) := div_nonneg (Real.log_pos ht).le (by positivity)
  have h : (∑ i ∈ Finset.range (Ncount 0 T - 2), cutoffGap T (i + r)) =
      cutoffOrdinate T (Ncount 0 T - 2 + r) - cutoffOrdinate T r := by
    simpa only [cutoffGap, Nat.zero_add, Nat.add_right_comm _ 1 r] using
      Finset.sum_range_sub (fun i => cutoffOrdinate T (i + r)) (Ncount 0 T - 2)
  unfold scaledGap
  rw [← Finset.mul_sum, h]
  refine (mul_le_mul_of_nonneg_left (le_trans (sub_le_self _
    (cutoffOrdinate_bounds (T := T) (show r < Ncount 0 T by omega)).1.le)
    (cutoffOrdinate_le T _)) hp).trans_eq ?_
  unfold normalizer
  ring

private theorem adjacent_angle_sum {T δ ξ η : ℝ} (ht : 1 < T) (hn : 2 < Ncount 0 T)
    (hnorm : normalizer T ≤ 2 * (Ncount 0 T : ℝ)) (hξ : ξ ∈ Icc 0 (δ/4))
    (hη : η ∈ Icc 0 (δ/4)) :
    (∑ i ∈ Finset.range (Ncount 0 T - 2), adjacentAngle T ξ η i) ≤
      δ * (Ncount 0 T : ℝ) := by
  have h1 := (gap_sum_bound ht hn 0 (by norm_num)).trans hnorm
  have h2 := (gap_sum_bound ht hn 1 le_rfl).trans hnorm
  unfold adjacentAngle
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Nat.add_zero] at h1
  have hc : 0 ≤ 2 * (Ncount 0 T : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left h1 hξ.1, mul_le_mul_of_nonneg_left h2 hη.1,
    mul_le_mul_of_nonneg_right hξ.2 hc, mul_le_mul_of_nonneg_right hη.2 hc]

/-- A whole rectangle of *nonzero microscopic frequencies* is separated
from the trivial value one. The two targets need not be equal. -/
theorem adjacent_transform_separation :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      ∀ ξ ∈ Icc b (2*b), ∀ η ∈ Icc 0 (2*b),
        (unfoldedAdjacentGapTransform T ξ η).re ≤ 1 - 2*c := by
  obtain ⟨δ,hd,hd',hm⟩ := clipped_gap_mass
  let b := δ / 8
  let q := 1 - Real.cos (b * δ)
  have hb : 0 < b := by unfold b; positivity
  have hq : 0 < q := by
    have hp : b * δ ≤ Real.pi :=
      (mul_le_of_le_one_right hb.le hd').trans (by unfold b; linarith only [hd', Real.pi_gt_three])
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hp (mul_pos hb hd)
    rw [Real.cos_zero] at h
    exact sub_pos.mpr h
  refine ⟨b, q*δ, hb, mul_pos hq hd, ?_⟩
  filter_upwards [hm, eventual_normalizer_upper, eventually_gt_atTop (1 : ℝ),
    valid_eventually (fun _ => 2) (validFraction_fixed_limit 2)] with T hm hnorm ht hn
  have hn' : 2 < Ncount 0 T := by omega
  have hn0 : 0 < Ncount 0 T := by omega
  have hpos : (0 : ℝ) < Ncount 0 T := by exact_mod_cast hn0
  intro ξ hξ η hη
  have hx := hb.le.trans hξ.1
  have hb' : 2 * b = δ / 4 := by unfold b; ring
  have hA := adjacent_angle_sum (δ := δ) ht hn' hnorm
    ⟨hx, hξ.2.trans_eq hb'⟩ ⟨hη.1, hη.2.trans_eq hb'⟩
  have hrow (j : ℕ) :
      q * min 1 (scaledGap T j) ≤ q * (δ + adjacentAngle T ξ η j) +
        (1 - Real.cos (adjacentAngle T ξ η j)) := by
    have hs := scaledGap_nonneg ht.le j
    have hv := mul_nonneg hη.1 (scaledGap_nonneg ht.le (j+1))
    exact phase_clip hd hb (add_nonneg (mul_nonneg hx hs) hv)
      ((mul_le_mul_of_nonneg_right hξ.1 hs).trans (le_add_of_nonneg_right hv))
  have hs := Finset.sum_le_sum (s := Finset.range (Ncount 0 T - 2)) (fun i _ => hrow i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    adjacent_cosine_identity hn0] at hs
  have hc : ((Ncount 0 T - 2 : ℕ) : ℝ) ≤ (Ncount 0 T : ℝ) := by exact_mod_cast Nat.sub_le _ 2
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hs, hc, mul_le_mul_of_nonneg_left hm hq.le,
    mul_le_mul_of_nonneg_left hA hq.le, mul_le_mul_of_nonneg_right hc (mul_pos hq hd).le]

/-- Uniformly over all consecutive triples, including arbitrarily rapidly
growing prime ranks. Rounding allows the orders to vary with both T and the primes. -/
theorem critical_prime_separation :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      ∀ p q r : Nat.Primes, NextPrime p q → NextPrime q r →
      ∀ ξ ∈ Icc b (2*b), ∀ η ∈ Icc 0 (2*b),
        (roundedThreePrimeSample T p q r ξ η).re ≤ 1 - c := by
  obtain ⟨b,c,hb,hc,h⟩ := adjacent_transform_separation
  have hl := tendsto_height_div_zero_count.const_mul (Real.log 2)
  rw [mul_zero] at hl
  refine ⟨b,c,hb,hc,?_⟩
  filter_upwards [h, hl.eventually_lt_const hc, eventually_ge_atTop (0 : ℝ)] with T ht he ht'
  intro p q r hp hq ξ hξ η hη
  have hu := (Complex.re_le_norm _).trans
    ((roundedThreePrimeSample_error_consecutive ht' hp hq ξ η).trans he.le)
  rw [Complex.sub_re] at hu
  linarith only [hu, ht ξ hξ η hη]

/-- A single pair of constants works for all weak limit points. In
particular the origin point mass cannot be a weak limit. -/
theorem critical_limit_separation :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
      ∀ μ : MeasureTheory.ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)),
        Tendsto (fun n => unfoldedBlockLaw (T n) 2) atTop (𝓝 μ) →
        ∀ ξ ∈ Icc b (2*b), ∀ η ∈ Icc 0 (2*b),
          (MeasureTheory.charFun (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
            (gapPairVector ξ η)).re ≤ 1 - c := by
  obtain ⟨b,c,hb,hc,h⟩ := adjacent_transform_separation
  refine ⟨b,2*c,hb,by positivity,?_⟩
  intro T ht μ hμ ξ hξ η hη
  apply le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (unfolded_pair_limit ht hμ ξ η))
  filter_upwards [ht.eventually h] with n hn
  exact hn ξ hξ η hη

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.critical_limit_separation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms critical_limit_separation

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.adjacent_cosine_identity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adjacent_cosine_identity

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.adjacent_transform_separation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adjacent_transform_separation

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.critical_prime_separation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms critical_prime_separation

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
