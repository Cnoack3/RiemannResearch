import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.MontgomeryFixedAnchorFejer

noncomputable section

open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.DyadicAnchoredSinePairs
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroHorizontalEnergy
open MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate
open RiemannResearch.RH.ParetoHorizontalZeroBridge

/-- One label per simple root. Under RH these are exactly the simple heights. -/
def simpleMass (T : ℝ) : ℝ :=
  ∑ z ∈ block T, if zeroMult z = 1 then (1 : ℝ) else 0

def tripleSlack (T : ℝ) : ℝ :=
  ∑ z ∈ block T, if 3 ≤ zeroMult z then
    (zeroMult z : ℝ) * (zeroMult z - 2 : ℝ) else 0

/-- Second moment of the number of companions at a uniform occurrence under RH. -/
def companionMoment (T : ℝ) : ℝ :=
  (∑ z ∈ block T, (zeroMult z : ℝ) * (zeroMult z - 1 : ℝ)^2) / mass (block T)

theorem tie_formula_RH (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T) :
    tieMean T = (∑ z ∈ block T, (zeroMult z : ℝ) * (zeroMult z - 1 : ℝ)) /
      mass (block T) := by
  have hall := cofinal_fejer_critical_line_iff.mp (cofinal_fejer_critical_line_iff_RH.mpr rh)
  have line : ∀ z ∈ block T, z.re = 1/2 := fun z hz =>
    hall (2*T) z (Finset.mem_sdiff.mp hz).1
  unfold tieMean anchoredTest pairSum
  simp only [if_true, mul_one]
  congr 1
  unfold mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_eq_single_of_mem z hz]
  · simp [mul_sub]
  · intro y hy hne
    have hn : y.im - z.im ≠ 0 := fun h =>
      hne (Complex.ext ((line y hy).trans (line z hz).symm) (sub_eq_zero.mp h))
    simp [mul_ne_zero (scale_pos ht).ne' hn]

theorem tie_slack_RH (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T)
    (hm : 0 < mass (block T)) :
    tieMean T - (1 - simpleMass T / mass (block T)) =
      tripleSlack T / mass (block T) := by
  rw [tie_formula_RH rh ht,
    show 1 - simpleMass T / mass (block T) =
      (mass (block T) - simpleMass T) / mass (block T) by rw [sub_div, div_self hm.ne']]
  rw [← sub_div]
  congr 1
  unfold mass simpleMass tripleSlack
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  generalize zeroMult z = n
  by_cases h : 3 ≤ n
  · rw [if_pos h, if_neg (show n ≠ 1 by omega)]
    ring
  · have hn : n ≤ 2 := by omega
    interval_cases n <;> norm_num

theorem repeated_le_tie_RH (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T)
    (hm : 0 < mass (block T)) :
    1 - simpleMass T / mass (block T) ≤ tieMean T := by
  apply sub_nonneg.mp
  rw [tie_slack_RH rh ht hm]
  apply div_nonneg _ hm.le
  unfold tripleSlack
  refine Finset.sum_nonneg fun z _ => ?_
  split
  · rename_i h
    have hn : (3 : ℝ) ≤ zeroMult z := by exact_mod_cast h
    exact mul_nonneg (by positivity) (by linarith)
  · exact le_rfl

/-- Cauchy via the square of a centered companion count on repeated labels. -/
theorem tie_square_RH (rh : RiemannHypothesis) {T : ℝ} (ht : 1 < T)
    (hm : 0 < mass (block T)) :
    tieMean T ^ 2 ≤ (1 - simpleMass T / mass (block T)) * companionMoment T := by
  have aux (a b : ℝ) : 0 ≤ a^2 * (mass (block T) - simpleMass T) -
      2*a*b * (∑ z ∈ block T, (zeroMult z : ℝ) * (zeroMult z - 1 : ℝ)) +
      b^2 * (∑ z ∈ block T, (zeroMult z : ℝ) * (zeroMult z - 1 : ℝ)^2) := by
    unfold mass simpleMass
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun z _ => ?_
    split
    · rename_i h
      simp [h]
    · convert mul_nonneg (Nat.cast_nonneg (α := ℝ) (zeroMult z))
        (sq_nonneg (a - b * (zeroMult z - 1 : ℝ))) using 1
      ring
  let d := mass (block T) - simpleMass T
  let s := ∑ z ∈ block T, (zeroMult z : ℝ) * (zeroMult z - 1 : ℝ)
  let v := ∑ z ∈ block T, (zeroMult z : ℝ) * (zeroMult z - 1 : ℝ)^2
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => by positivity
  have key : s^2 ≤ d*v := by
    rcases hv.eq_or_lt with h|h
    · have hh : s = 0 := by
        by_contra hn
        have ha : 0 ≤ 1^2*d - 2*1*((d+1)/(2*s))*s + ((d+1)/(2*s))^2*v :=
          aux 1 ((d+1)/(2*s))
        rw [← h, mul_zero, add_zero] at ha
        rw [show 2*1*((d+1)/(2*s))*s = d+1 by field_simp] at ha
        linarith
      rw [hh, ← h]
      simp
    · have ha : 0 ≤ v^2*d - 2*v*s*s + s^2*v := aux v s
      apply le_of_mul_le_mul_left _ h
      nlinarith only [ha]
  rw [tie_formula_RH rh ht]
  change (s / mass (block T))^2 ≤ _ * (v / mass (block T))
  dsimp [d] at key
  field_simp
  nlinarith only [key]

theorem tie_vanish_of_product_RH (rh : RiemannHypothesis)
    (h : Tendsto (fun T => (1 - simpleMass T / mass (block T)) * companionMoment T)
      atTop (𝓝 0)) : Tendsto tieMean atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun T => Real.sqrt ((1 - simpleMass T / mass (block T)) *
      companionMoment T)) atTop (𝓝 0) by simpa using h.sqrt)
    (Eventually.of_forall tieMean_nonneg)
  filter_upwards [eventually_gt_atTop (1:ℝ), block_mass_pos] with T ht hm
  exact Real.le_sqrt_of_sq_le (tie_square_RH rh ht hm)

end RiemannResearch.Analysis.DyadicAnchoredSinePairs
