import RiemannResearch.RH.ParetoTransportRate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Density-one improvement for reflected Pareto transport

The fourth-moment contribution is bounded using the actual eighth moment
and the actual fraction of off-line occurrences. Together with the outer
edge estimate this gives the little-o refinement of the squared-log rate.
The density-one hypothesis is stated on positive zeta occurrences and
includes their analytic multiplicity; no individual zero is excluded by it.
-/
noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

theorem fourthMoment_sq_le_offline_fraction_mul_eighth (T : ℝ) :
    (displacementMoment T 4)^2 ≤
      (strictTail T 0 / (Ncount 0 T : ℝ)) * displacementMoment T 8 := by
  let d : Copies T → ℝ := copyDisplacement T
  let mark (j : Copies T) : ℝ := if 0 < d j then 1 else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Copies T))
    mark (fun j => (d j)^4)
  have hm (j : Copies T) : mark j * d j^4 = d j^4 := by
    by_cases hj : 0 < d j
    · simp [mark, hj]
    · have hz : d j = 0 := le_antisymm (le_of_not_gt hj) (abs_nonneg _)
      simp [hz, mark]
  have hm2 (j : Copies T) : mark j^2 = mark j := by
    by_cases hj : 0 < d j <;> simp [mark, hj]
  have hd8 (j : Copies T) : (d j^4)^2 = d j^8 := by ring
  simp only [hm, hm2, hd8] at hcs
  have h := div_le_div_of_nonneg_right hcs (sq_nonneg (Ncount 0 T : ℝ))
  calc
    _ = (∑ j : Copies T, d j^4)^2 / (Ncount 0 T : ℝ)^2 := by rw [displacementMoment, div_pow]
    _ ≤ _ := h
    _ = (strictTail T 0 / (Ncount 0 T : ℝ)) * displacementMoment T 8 := by
      unfold strictTail FiniteStrictTail.tail displacementMoment
      rw [div_mul_div_comm, pow_two]

/-- Uniform eighth-moment control converts vanishing off-line mass into
a vanishing normalized fourth displacement moment. -/
theorem scaled_fourthMoment_zero_of_offline_fraction {a : ℝ}
    (ha : 0 < a) (hD : UniformSelbergDensity a)
    (hOff : Tendsto (fun T : ℝ => strictTail T 0 / (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => displacementMoment T 4 * (Real.log T)^4) atTop (𝓝 0) := by
  obtain ⟨M, hM, hmoment⟩ := exists_selberg_displacementMoment_bound ha hD
  let K : ℝ := M * 40320 / a^8
  have hlim : Tendsto (fun T : ℝ =>
      Real.sqrt ((strictTail T 0 / (Ncount 0 T : ℝ))*K)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto (0*K)).comp (hOff.mul_const K)
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall (fun T => mul_nonneg (displacementMoment_nonneg T 4) (by positivity))
  · filter_upwards [hmoment, eventually_gt_atTop (1 : ℝ)] with T hm hT
    let L := Real.log T
    let f := strictTail T 0 / (Ncount 0 T : ℝ)
    have hL : 0 < L := Real.log_pos hT
    have hf : 0 ≤ f := div_nonneg (strictTail_nonneg _ _) (Nat.cast_nonneg _)
    have hm8 : displacementMoment T 8 * L^8 ≤ K := by
      apply (le_div_iff₀ (pow_pos ha 8)).mpr
      calc
        _ = displacementMoment T 8 * (a * Real.log T)^8 := by dsimp [L]; ring
        _ ≤ M * 40320 := by
          have h := hm 7
          norm_num [Nat.factorial] at h ⊢
          exact h
    have hs : (displacementMoment T 4 * L^4)^2 ≤ f*K := by
      calc
        _ = (displacementMoment T 4)^2 * L^8 := by ring
        _ ≤ (f*displacementMoment T 8) * L^8 :=
          mul_le_mul_of_nonneg_right (fourthMoment_sq_le_offline_fraction_mul_eighth T)
            (pow_nonneg hL.le _)
        _ = f*(displacementMoment T 8 * L^8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm8 hf
    have hn : 0 ≤ displacementMoment T 4 * L^4 :=
      mul_nonneg (displacementMoment_nonneg _ _) (pow_nonneg hL.le _)
    calc
      _ = Real.sqrt ((displacementMoment T 4 * L^4)^2) := (Real.sqrt_sq hn).symm
      _ ≤ _ := Real.sqrt_le_sqrt hs

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis ActualZeroOrdinate

/-- Density one of critical-line zeros sharpens the actual optimal empirical
distance to little-o of the inverse square logarithm in the Pareto norm. -/
theorem actualWasserstein_little_o_inverse_log_sq {a κ : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2 - κ/Real.log T)
    (hOff : Tendsto (fun T : ℝ => strictTail T 0 / (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (Real.log T)^2 * actualWasserstein T) atTop (𝓝 0) := by
  have hm := scaled_fourthMoment_zero_of_offline_fraction ha hD hOff
  obtain ⟨C, hC, htail⟩ := eventually_normalized_strictTail_of_uniformSelberg a hD
  let M := (720*C)/(2*κ*(a/4)^6)
  let cost (T : ℝ) := (∑ j : Copies T, ReflectedPareto.radialCost (copyDisplacement T j)) /
      (Ncount 0 T : ℝ)
  have hinv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hub : Tendsto (fun T : ℝ =>
      512*(displacementMoment T 4 * (Real.log T)^4) + M*(Real.log T)⁻¹) atTop (𝓝 0) := by
    simpa using (hm.const_mul 512).add (hinv.const_mul M)
  have hcost (T : ℝ) : 0 ≤ cost T := div_nonneg
    (Finset.sum_nonneg (fun j _ => ReflectedPareto.radialCost_nonneg (copyDisplacement T j)))
    (Nat.cast_nonneg _)
  have hscaled : Tendsto (fun T => cost T * (Real.log T)^4) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hub
    · exact Eventually.of_forall (fun T => mul_nonneg (hcost T) (by positivity))
    · filter_upwards [hclear, htail, eventually_gt_atTop (1 : ℝ)] with T he ht hT
      let L := Real.log T
      have hL : 0 < L := Real.log_pos hT
      have hq : 0 < a*L*(1/4 : ℝ) := by positivity
      have hE : Real.exp (-(a*L)*(1/4)) ≤ 720 / (a*L*(1/4))^6 := by
        rw [show -(a*L)*(1/4) = -(a*L*(1/4)) by ring, Real.exp_neg, inv_eq_one_div]
        apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hq 6)).mpr
        have hh := Real.pow_div_factorial_le_exp (a*L*(1/4)) hq.le 6
        norm_num [Nat.factorial] at hh
        linarith
      have ht' := (ht (1/4) (by constructor <;> norm_num)).trans
        (mul_le_mul_of_nonneg_left hE hC)
      have hB := ReflectedPareto.meanRadialCost_le_moment_and_tail (div_pos hκ hL) he
      have htailB := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 1/(2*(κ/L)))
      calc
        _ ≤ (512*displacementMoment T 4 +
            (1/(2*(κ/L)))*(C*(720/(a*L*(1/4))^6))) * L^4 :=
          mul_le_mul_of_nonneg_right (hB.trans (add_le_add le_rfl htailB)) (pow_nonneg hL.le _)
        _ = _ := by dsimp [M, L]; field_simp [ha.ne', hκ.ne', (Real.log_pos hT).ne'] <;> ring
  have hroot : Tendsto (fun T => Real.sqrt (cost T * (Real.log T)^4)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hscaled
  apply hroot.congr'
  filter_upwards with T
  change Real.sqrt (cost T * (Real.log T)^4) = _
  rw [Real.sqrt_mul (hcost T), show (Real.log T)^4 = ((Real.log T)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _), actualWasserstein_eq]
  exact mul_comm _ _

end RiemannResearch.RH.Pareto.ReflectedTransport
end
