import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualInverseLogFractPairs
import RiemannResearch.Analysis.ActualInfiniteConsecutiveGapPatch

/-!
# Joint inverse-logarithmic fractional parts at every signed ordinate offset

Choose the same positive root occurrence for all coordinates. The real
fractional representatives retain their integer crossings. Past and future
ordinates outside the root cutoff stay in the sample. Extending a fixed
forward block past the cutoff contributes at most its length to total variation.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualZeroOrdinate ThreePrimeFirstGap

def fraction (T t : ℝ) : ℝ := Int.fract ((1 / (2 * Real.pi * Real.log T)) * t)

def fractionPath (T : ℝ) (x : Path) (r : ℤ) : ℝ := fraction T (x r)

theorem measurable_fractionPath (T : ℝ) : Measurable (fractionPath T) := by
  apply measurable_pi_lambda _ fun r => ?_
  simp only [fractionPath, fraction, Int.fract]
  fun_prop

private theorem fraction_ordinate_eq {T : ℝ} {j : ℕ} (hj : j < Ncount 0 T) :
    fraction T (ordinate j) = inverseLogFract T j := by
  rw [ordinate_eq_cutoff hj]
  rfl

private def variation (T : ℝ) (j : ℕ) :=
  |fraction T (ordinate (j + 1)) - fraction T (ordinate j)|

private theorem extended_variation_le {T : ℝ} (hT : 1 < T) (hn : 0 < Ncount 0 T) (K : ℕ) :
    ∑ j ∈ Finset.range (Ncount 0 T + K), variation T j ≤
      2 * (1 / (2 * Real.pi * Real.log T)) * T + ((K : ℝ) + 1) := by
  have hsplit : Ncount 0 T + K = (Ncount 0 T - 1) + (K + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  apply add_le_add
  · apply (le_of_eq _).trans (sum_abs_inverseLogFract_increments_le hT (Ncount 0 T - 1))
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [variation, fraction_ordinate_eq (by omega : j + 1 < Ncount 0 T),
      fraction_ordinate_eq (by omega : j < Ncount 0 T)]
  · calc
      _ ≤ ∑ _j ∈ Finset.range (K + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        let i := Ncount 0 T - 1 + j
        change |fraction T (ordinate (i + 1)) - fraction T (ordinate i)| ≤ 1
        have hlow (t : ℝ) : 0 ≤ fraction T t := Int.fract_nonneg _
        have hhigh (t : ℝ) : fraction T t < 1 := Int.fract_lt_one _
        exact abs_le.mpr ⟨by linarith [hlow (ordinate (i + 1)), hhigh (ordinate i)],
          by linarith [hlow (ordinate i), hhigh (ordinate (i + 1))]⟩
      _ = _ := by simp

private theorem shift_sum_le (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (M K k : ℕ) (hk : k ≤ K) :
    (∑ j ∈ Finset.range M, f (j + k)) ≤ ∑ j ∈ Finset.range (M + K), f j := by
  calc
    _ ≤ ∑ j ∈ Finset.range (k + M), f j := by
      rw [Finset.sum_range_add]
      simp only [Nat.add_comm k]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hf j)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun j _ _ => hf j

private theorem forward_distance_le {d : ℕ} (a : Fin (d + 1) → ℕ) (K : ℕ) (ha : ∀ i, a i ≤ K)
    (T : ℝ) (j : ℕ) :
    dist (fun i => fraction T (ordinate (j + a i)))
        (fun _ : Fin (d + 1) => fraction T (ordinate j))
      ≤ ∑ k ∈ Finset.range K, variation T (j + k) := by
  have hnon : 0 ≤ ∑ k ∈ Finset.range K, variation T (j + k) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (dist_pi_le_iff hnon).2
  intro i
  rw [Real.dist_eq]
  let f (k : ℕ) := fraction T (ordinate (j + k))
  change |f (a i) - f 0| ≤ _
  rw [← Finset.sum_range_sub f (a i)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  change (∑ k ∈ Finset.range (a i), variation T (j + k)) ≤ _
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (ha i)) fun _ _ _ => abs_nonneg _

private theorem forward_fraction_block (d : ℕ) (a : Fin (d + 1) → ℕ) :
    Tendsto (fun T : ℝ => UniformLabels.law (Ncount 0 T)
      (fun j i => fraction T (ordinate (j + a i))))
      atTop (𝓝 (diagonal (Fin (d + 1)) unitFractionLaw)) := by
  let K := Finset.univ.sup a
  have ha (i : Fin (d + 1)) : a i ≤ K := Finset.le_sup (f := a) (Finset.mem_univ i)
  let base (T : ℝ) (j : ℕ) (_ : Fin (d + 1)) := inverseLogFract T j
  have hbase : Tendsto (fun T : ℝ => UniformLabels.law (Ncount 0 T) (base T))
      atTop (𝓝 (diagonal (Fin (d + 1)) unitFractionLaw)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      tendsto_inverseLogFract_law
      (f := fun (x : ℝ) (_ : Fin (d + 1)) => x) (continuous_pi fun _ => continuous_id)
    exact h.congr fun T =>
      UniformLabels.map_law _ _ (measurable_pi_lambda _ fun _ => measurable_id)
  apply UniformLabels.transfer _ base eventually_count_pos _ hbase
  have hscale : Tendsto (fun T : ℝ => 1 / (2 * Real.pi * Real.log T)) atTop (𝓝 0) := by
    apply (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
      Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) / Real.log T) atTop (𝓝 0)).congr
    intro T
    rw [div_div]
  have hN := (tendsto_natCast_atTop_iff (R := ℝ)).2 prefixCount_atTop
  have htail : Tendsto (fun T : ℝ => ((K : ℝ) + 1) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hb := (((hscale.const_mul 2).mul tendsto_height_div_count).add htail).const_mul (K : ℝ)
  simp only [mul_zero, zero_add] at hb
  apply squeeze_zero' _ _ hb
  · exact Eventually.of_forall fun T => div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hn
    have hsum : (∑ j ∈ Finset.range (Ncount 0 T),
        dist (fun i => fraction T (ordinate (j + a i))) (base T j)) ≤
        (K : ℝ) * (2 * (1 / (2 * Real.pi * Real.log T)) * T + ((K : ℝ) + 1)) := by
      calc
        _ ≤ ∑ j ∈ Finset.range (Ncount 0 T), ∑ k ∈ Finset.range K, variation T (j + k) := by
          apply Finset.sum_le_sum
          intro j hj
          simpa only [base, fraction_ordinate_eq (Finset.mem_range.mp hj)] using
            forward_distance_le a K ha T j
        _ = ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (Ncount 0 T), variation T (j + k) :=
          Finset.sum_comm
        _ ≤ ∑ _k ∈ Finset.range K, (2 * (1 / (2 * Real.pi * Real.log T)) * T + ((K : ℝ) + 1)) :=
          Finset.sum_le_sum fun k hk =>
            (shift_sum_le (variation T) (fun j => abs_nonneg _) _ K k
              (Finset.mem_range.mp hk).le).trans
              (extended_variation_le hT hn K)
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Ncount 0 T))).trans_eq (by ring)

/-- The joint real fractional-part limit on the entire two-sided path. -/
theorem prefix_fractionPath_tendsto :
    Tendsto (fun T : ℝ => (law 0 (Ncount 0 T)).map (measurable_fractionPath T).aemeasurable)
      atTop (𝓝 (diagonal ℤ unitFractionLaw)) := by
  have h := twoSided_diagonal_of_forward_blocks (fun _ => 0) (fun T => Ncount 0 T)
    fraction unitFractionLaw prefixCount_atTop
    (fun d a => by simpa only [Nat.zero_add] using forward_fraction_block d a) (by
      intro μ ν hf
      apply Filter.tendsto_iff_seq_tendsto.mpr
      intro t ht
      apply ThreePrimeFirstGap.tendsto_of_prefix_laws
      intro d
      exact (hf d).comp ht)
  exact h.congr fun T => (map_law _ _ (measurable_fractionPath T)).symm

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.prefix_fractionPath_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefix_fractionPath_tendsto

end RiemannResearch.Analysis.ActualOrdinatePath
