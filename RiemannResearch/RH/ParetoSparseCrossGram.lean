import RiemannResearch.RH.ParetoPrimePeriodPalmObstruction
import RiemannResearch.RH.CRTCarryArithmetic
import RiemannResearch.RH.NearbyDilationGram
import RiemannResearch.Analysis.FiniteHarmonicBounds

/-! # Cross terms between fixed and rescaled Pareto divisor atoms

Source: the user's head/tail estimate for the sparse composite construction in
`RiemannResearch/COMPOSITE_PARETO_PALM.md`. Sites are indexed starting at one.
The calculation uses the full Hilbert inner product, including the infinite tail.
-/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.SparseComposite
open ArithmeticCumulative
open CRTCarryArithmetic (residueFraction_nonneg residueFraction_abs_le_one)
open RiemannResearch.Analysis (harmonic_cast_range)

/-- The bound from the Euclidean remainder, valid for every positive scale. -/
theorem scaled_residue_le_site {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (n : ℕ) :
    residueFraction (p*d) n ≤ (n : ℝ) / (p : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold residueFraction
  rw [Nat.cast_mul]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_le _ _)) (by positivity)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp' (by nlinarith))

/-- Quantitative vanishing of the physical cross block. Neither primality nor
a divisibility relation between the two conductors is needed. -/
theorem cross_gram_le {e d p : ℕ} (hd : 0 < d) (hp : 0 < p) :
    |inner ℝ (actualPrimeGenerator e) (Real.sqrt (p : ℝ) • actualPrimeGenerator (p*d))| ≤
      (Real.log (p : ℝ) + 2) / Real.sqrt (p : ℝ) := by
  let f (n : ℕ) := residueFraction e n * residueFraction (p*d) n
  let a (n : ℕ) := positiveWeight n * f n
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hs : Summable a := weighted_summable_of_bounded
    (bounded_product (CRTCarryArithmetic.residueFraction_abs_le_one e) (CRTCarryArithmetic.residueFraction_abs_le_one (p*d)))
  have hnon (n : ℕ) : 0 ≤ a n :=
    mul_nonneg (positiveWeight_nonneg n)
      (mul_nonneg (residueFraction_nonneg _ _) (residueFraction_nonneg _ _))
  have hone (k n : ℕ) : residueFraction k n ≤ 1 :=
    (le_abs_self _).trans (CRTCarryArithmetic.residueFraction_abs_le_one k n)
  have hf (n : ℕ) : f n ≤ residueFraction (p*d) n :=
    mul_le_of_le_one_left (residueFraction_nonneg _ _) (hone e n)
  have hhead (n : ℕ) : a n ≤ (1 / ((n : ℝ)+1)) / (p : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a, positiveWeight]
    · calc
        a n ≤ positiveWeight n * ((n : ℝ) / p) :=
          mul_le_mul_of_nonneg_left ((hf n).trans (scaled_residue_le_site hd hp n))
            (positiveWeight_nonneg n)
        _ = _ := by
          unfold positiveWeight
          field_simp [hp'.ne', (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
  have htail : (∑' n : ℕ, a (n+p)) ≤ 1 / (p : ℝ) := by
    rw [← positiveWeight_tail_tsum p hp]
    apply ((summable_nat_add_iff p).mpr hs).tsum_le_tsum _
      ((summable_nat_add_iff p).mpr positiveWeight_summable)
    intro n
    exact mul_le_of_le_one_right (positiveWeight_nonneg _) ((hf _).trans (hone _ _))
  have hsum : (∑' n, a n) ≤ ((harmonic p : ℝ) + 1) / p := by
    rw [← hs.sum_add_tsum_nat_add p, add_div]
    apply add_le_add _ htail
    rw [harmonic_cast_range, Finset.sum_div]
    exact Finset.sum_le_sum fun n _ => hhead n
  rw [real_inner_smul_right, hilbert_inner_weighted, actualPrimeGenerator_sequence,
      actualPrimeGenerator_sequence]
  change |Real.sqrt (p : ℝ) * (∑' n, a n)| ≤ _
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg hnon))]
  calc
    _ ≤ Real.sqrt (p : ℝ) * (((harmonic p : ℝ)+1) / p) :=
      mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = ((harmonic p : ℝ)+1) / Real.sqrt (p : ℝ) := by
      field_simp [hp'.ne', (Real.sqrt_pos.mpr hp').ne']
      linear_combination ((harmonic p : ℝ) + 1) * Real.sq_sqrt hp'.le
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [harmonic_le_one_add_log p])
      (Real.sqrt_nonneg _)

theorem cross_gram_tendsto (e d : ℕ) (hd : 0 < d) :
    Tendsto (fun p : ℕ => inner ℝ (actualPrimeGenerator e)
      (Real.sqrt (p : ℝ) • actualPrimeGenerator (p*d))) atTop (𝓝 0) := by
  have hn : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun p : ℕ => Real.log (p : ℝ) / Real.sqrt (p : ℝ)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero).comp hn
  have hc : Tendsto (fun p : ℕ => (2:ℝ) / Real.sqrt (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [← add_div, add_zero] using hl.add hc)
  filter_upwards [eventually_ge_atTop 1] with p hp
  exact cross_gram_le hd hp

end RiemannResearch.RH.Pareto.SparseComposite
