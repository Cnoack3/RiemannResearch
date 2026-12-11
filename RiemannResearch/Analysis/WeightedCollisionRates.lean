import RiemannResearch.Analysis.WeightedCollisions
import RiemannResearch.Analysis.StopLossWideIngham
import RiemannResearch.Analysis.InghamCollisionStrip
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.SparseFactorialSimplicity
import RiemannResearch.Analysis.FujiiThirdMomentConsequences

/-! # Rates for the integrated exterior count

Source: user-provided comparison with the wide Ingham estimate and Cauchy
rows. Only the upper bounds use a moving split. The statistic itself has
no width parameter. All rates in this file retain the occurrence denominator.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators Asymptotics
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open GLSSHorizontalThirdMoment ContourWindowExclusion MontgomeryPositiveGap
open MontgomeryLocalMass MontgomeryPoisson

/-- The integrated two-row bound. This also gives a finite comparison
with any upper control on the unweighted horizontal energy. -/
theorem weightedCollisions_le_rows (T : ℝ) {B : ℝ}
    (hr : ∀ i : Copies T, (∑ j : Copies T,
      cauchyWeight (copyOrdinate T i - copyOrdinate T j)) ≤ B) :
    weightedCollisions T ≤ (2*B) * horizontalEnergy T := by
  rw [weightedCollisions_eq_integral, horizontalEnergy_eq_strictTail_integral,
    ← intervalIntegral.integral_const_mul]
  have hI := FiniteStrictTail.intervalIntegrable_tail_mul (tiedRootPairs T)
    (copyPairRadius T) (fun t => 2*t) (by fun_prop) 0 (1/2)
  simp only [tiedRootPairs_tail] at hI
  have hj := FiniteStrictTail.intervalIntegrable_tail_mul Finset.univ
    (copyDisplacement T) (fun t => 2*t) (by fun_prop) 0 (1/2)
  apply intervalIntegral.integral_mono_on (by norm_num) hI (hj.const_mul (2*B))
  intro d hd
  have he := omittedCollisions_le_two_rows T (outsideStrip d) hr
  rw [← outside_label_count] at he
  unfold strictTail at he
  exact (mul_le_mul_of_nonneg_right he (mul_nonneg (by norm_num) hd.1)).trans_eq (by ring)

theorem weightedCollisions_le_split (T d : ℝ) :
    weightedCollisions T ≤ d^2 * (distinctZeroCollision T : ℝ) +
      (1/4) * (omittedCollisions T (outsideStrip d) : ℝ) := by
  rw [weightedCollisions_eq_sum, distinctZeroCollision_eq_sum_pairWeights, omittedCollisions]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  apply Finset.sum_le_sum
  intro w hw
  by_cases h : z ∈ outsideStrip d ∨ w ∈ outsideStrip d
  · have hu : collisionRadius z w ≤ 1/2 :=
      max_le (displacement_lt_half hz).le (displacement_lt_half hw).le
    have hl : 0 ≤ collisionRadius z w := (abs_nonneg _).trans (le_max_left _ _)
    have hs : collisionRadius z w ^ 2 ≤ 1/4 := by
      exact (pow_le_pow_left₀ hl hu 2).trans_eq (by norm_num)
    simp only [if_pos h]
    rw [mul_comm (distinctZeroPairWeight z w : ℝ)]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
  · have hu : collisionRadius z w ≤ d := le_of_not_gt (by
      simpa only [collisionRadius, lt_max_iff, outsideStrip, mem_ofPred_eq] using h)
    have hl : 0 ≤ collisionRadius z w := (abs_nonneg _).trans (le_max_left _ _)
    simp only [if_neg h, mul_zero, add_zero]
    rw [mul_comm (distinctZeroPairWeight z w : ℝ)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2)
      (Nat.cast_nonneg _)

/-- Relative mass with the same occurrence count as the corrected stop-loss. -/
def weightedCollisionRatio (T : ℝ) : ℝ :=
  weightedCollisions T / (Ncount 0 T : ℝ)

/-- Ratio on the squared Ingham width scale. -/
def inghamScaledCollisions (T : ℝ) : ℝ :=
  weightedCollisionRatio T * (Real.log T / Real.log (Real.log T)) ^ 2

theorem weightedCollisionRatio_nonneg (T : ℝ) : 0 ≤ weightedCollisionRatio T :=
  div_nonneg (weightedCollisions_nonneg T) (Nat.cast_nonneg _)

/-- Choosing g = 2 log log T leaves a bounded error after multiplication
by log² T. No third moment or HMH is needed for this estimate. -/
theorem inghamScaledCollisions_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      inghamScaledCollisions T ≤ (15/4 : ℝ)^2 *
        ((distinctZeroCollision T : ℝ) / (Ncount 0 T : ℝ)) + K / (Real.log (Real.log T))^2 := by
  obtain ⟨K, hK, hb⟩ := omittedCollisions_wideIngham_bound
  refine ⟨K/4, by positivity, ?_⟩
  filter_upwards [hb, (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
    eventually_gt_atTop (1 : ℝ)] with T h hℓ ht
  let L := Real.log T
  let ℓ := Real.log L
  let d := inghamVoidBandEdge T (2*ℓ) - 1/2
  have hL : 0 < L := Real.log_pos ht
  change 0 < ℓ at hℓ
  have hd : d = (15/4) * ℓ/L := by unfold d inghamVoidBandEdge; dsimp [ℓ, L]; ring
  have he : Real.exp (-(2*ℓ)) = (L^2)⁻¹ := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hL, sq]
  have ho := h (2*ℓ) (by positivity)
  rw [he] at ho
  let D : ℝ := Ncount 0 T
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hsplit := div_le_div_of_nonneg_right (weightedCollisions_le_split T d) hD
  rw [add_div, mul_div_assoc, mul_div_assoc (1/4 : ℝ)] at hsplit
  have hu := hsplit.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ho
    (by norm_num : (0 : ℝ) ≤ 1/4)))
  apply (mul_le_mul_of_nonneg_right hu (sq_nonneg (L/ℓ))).trans_eq
  change (d^2 * ((distinctZeroCollision T : ℝ) / D) + 1/4 * (K * (L^2)⁻¹)) * (L/ℓ)^2 =
    (15/4 : ℝ)^2 * ((distinctZeroCollision T : ℝ) / D) + K/4 / ℓ^2
  rw [hd]
  field_simp [hL.ne', hℓ.ne']

private theorem ingham_error_small {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ T : ℝ in atTop, K / (Real.log (Real.log T))^2 ≤ K := by
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T h
  exact div_le_self hk (one_le_pow₀ h)

theorem weightedCollisionRatio_isBigO :
    Asymptotics.IsBigO atTop weightedCollisionRatio horizontalLogRate := by
  obtain ⟨K, hk, hb⟩ := inghamScaledCollisions_le
  obtain ⟨B, hB, hex⟩ := collision_excess_le_count_log
  let A := (15/4 : ℝ)^2 * (2*B) + K
  apply Asymptotics.IsBigO.of_bound A
  filter_upwards [hb, ingham_error_small hk, eventually_count_pos,
    eventually_ge_atTop (3 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0]
    with T h he hn ht hl hℓ
  have hT : 0 < T := by linarith
  have hN : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
  have hlo : 0 < Real.log T := by linarith
  change 0 < Real.log (Real.log T) at hℓ
  have hlog : Real.log (T+3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T*T) := Real.log_le_log (by positivity) (by nlinarith only [ht])
      _ = _ := by rw [Real.log_mul hT.ne' hT.ne']; ring
  have hc : (distinctZeroCollision T : ℝ) / (Ncount 0 T : ℝ) ≤ 2*B*Real.log T := by
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ (occurrenceExcess (copyOrdinate T) : ℝ) := by
        exact_mod_cast distinctZeroCollision_le_ties T
      _ ≤ _ := hex T hT.le
      _ ≤ (Ncount 0 T : ℝ) * (B * (2 * Real.log T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hB.le) hN.le
      _ = _ := by ring
  have hh : inghamScaledCollisions T ≤ A * Real.log T := by
    apply h.trans
    unfold A
    rw [add_mul, mul_assoc ((15/4 : ℝ)^2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
      (he.trans (le_mul_of_one_le_right hk hl))
  rw [Real.norm_of_nonneg (weightedCollisionRatio_nonneg T),
    Real.norm_of_nonneg (show 0 ≤ horizontalLogRate T by unfold horizontalLogRate; positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (div_pos hlo hℓ))
  apply hh.trans_eq
  unfold horizontalLogRate
  field_simp

theorem weightedCollisionRatio_tendsto_zero :
    Tendsto weightedCollisionRatio atTop (𝓝 0) :=
  weightedCollisionRatio_isBigO.trans_tendsto horizontalLogRate_tendsto_zero

/-- Fujii's third moment removes the factor log T in the unconditional
rate, without a Selberg density assumption. -/
theorem inghamScaledCollisions_bounded_of_fujii (hF : FujiiThirdMomentAt 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, inghamScaledCollisions T ≤ A := by
  obtain ⟨K,hk,hb⟩ := inghamScaledCollisions_le
  obtain ⟨B,hB,hf⟩ := omittedCollisions_fujii_bound hF
  refine ⟨(15/4 : ℝ)^2 * B + K, by positivity, ?_⟩
  filter_upwards [hb, hf, ingham_error_small hk, eventually_count_pos] with T h f he hn
  have hN : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hc : (distinctZeroCollision T : ℝ) / (Ncount 0 T : ℝ) ≤ B := by
    have ha : omittedCollisions T Set.univ = distinctZeroCollision T := by
      simp [omittedCollisions, distinctZeroCollision_eq_sum_pairWeights]
    have hl : omittedLabels T Set.univ = Finset.univ := by simp [omittedLabels]
    have hh := f Set.univ
    rwa [ha, hl, Finset.card_univ, card_copies, div_self hN, Real.sqrt_one, mul_one] at hh
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hc (sq_nonneg _)) he)

/-- HMH gives little-o on the squared Ingham width scale. -/
theorem inghamScaledCollisions_of_hmh
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ))) :
    Tendsto inghamScaledCollisions atTop (𝓝 0) := by
  obtain ⟨K, _, hb⟩ := inghamScaledCollisions_le
  have ht := (horizontalMultiplicity_iff_excess_ratio.mp hm).const_mul ((15/4 : ℝ)^2)
  have he : Tendsto (fun T : ℝ => K / (Real.log (Real.log T))^2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, inv_pow, one_mul,
      zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (((tendsto_inv_atTop_zero.comp
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).pow 2).const_mul K)
  have hu := ht.add he
  simp only [mul_zero, zero_add] at hu
  apply squeeze_zero' (Eventually.of_forall fun T =>
    mul_nonneg (weightedCollisionRatio_nonneg T) (sq_nonneg _)) _ hu
  filter_upwards [hb] with T h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast distinctZeroCollision_le_ties T)
      (Nat.cast_nonneg _)) (sq_nonneg _)) le_rfl)

theorem inghamScaledCollisions_of_sparse_second (h : SparseSecondUpper) :
    Tendsto inghamScaledCollisions atTop (𝓝 0) :=
  inghamScaledCollisions_of_hmh (hmh_and_density_of_sparse_second h).1

theorem inghamScaledCollisions_of_fujii_adjacent (hF : FujiiThirdMomentAt 2)
    (hA : Tendsto (fun T : ℝ => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto inghamScaledCollisions atTop (𝓝 0) :=
  inghamScaledCollisions_of_hmh (horizontalMultiplicity_iff_excess_ratio.mpr
    ((excess_ratio_zero_iff_ties_of_fujii_dyadic hF).mpr hA))

end RiemannResearch.Analysis.PrimeCountingWindow
