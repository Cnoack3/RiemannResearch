import RiemannResearch.Analysis.ActualInverseLogAngularLaw
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.UniformLabelLimits
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint inverse-logarithmic fractional parts of consecutive zero occurrences

This formalizes the proposed deduction from one-point equidistribution and the
telescoping chronological gap bound. Occurrences are sorted with analytic multiplicity.
Sampling from the first `Ncount 0 T - 1` labels gives precisely the genuine consecutive pairs.
-/

noncomputable section

open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology ENNReal

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Fractional part of the scaled ordinate at chronological index `j`. -/
def inverseLogFract (T : ℝ) (j : ℕ) : ℝ :=
  Int.fract ((1 / (2 * Real.pi * Real.log T)) * cutoffOrdinate T j)

/-- Lebesgue uniform probability on the half-open unit interval. -/
def unitFractionLaw : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Ico 0 1), ⟨by simp⟩⟩

/-- Signed change of real fractional representatives, including the integer crossings. -/
theorem inverseLogFract_increment (T : ℝ) (j : ℕ) :
    let a := 1 / (2 * Real.pi * Real.log T)
    inverseLogFract T (j + 1) - inverseLogFract T j =
      a * cutoffGap T j -
        ((⌊a * cutoffOrdinate T (j + 1)⌋ : ℝ) - (⌊a * cutoffOrdinate T j⌋ : ℝ)) := by
  dsimp only [inverseLogFract, Int.fract, cutoffGap]
  ring

/-- Both the unwrapped displacement and the integer crossings telescope. -/
theorem sum_abs_inverseLogFract_increments_le {T : ℝ} (hT : 1 < T) (m : ℕ) :
    (∑ j ∈ Finset.range m, |inverseLogFract T (j + 1) - inverseLogFract T j|) ≤
      2 * (1 / (2 * Real.pi * Real.log T)) * T := by
  let a := 1 / (2 * Real.pi * Real.log T)
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity [Real.log_pos hT]
  let h (j : ℕ) := a * cutoffOrdinate T j
  let k (j : ℕ) : ℝ := ⌊h j⌋
  have hm : Monotone h := fun i j hij =>
    mul_le_mul_of_nonneg_left (cutoffOrdinate_monotone T hij) ha
  have hk : Monotone k := fun i j hij => by
    change (⌊h i⌋ : ℝ) ≤ (⌊h j⌋ : ℝ)
    exact_mod_cast Int.floor_mono (hm hij)
  have h0 : 0 ≤ cutoffOrdinate T 0 := by
    by_cases hn : 0 < Ncount 0 T
    · exact (cutoffOrdinate_bounds hn).1.le
    · rw [cutoffOrdinate_of_count_le (by omega : Ncount 0 T ≤ 0)]
      linarith
  have hh0 : 0 ≤ h 0 := mul_nonneg ha h0
  have hk0 : 0 ≤ k 0 := by
    change (0 : ℝ) ≤ (⌊h 0⌋ : ℝ)
    exact_mod_cast Int.floor_nonneg.mpr hh0
  calc
    _ ≤ ∑ j ∈ Finset.range m, ((h (j + 1) - h j) + (k (j + 1) - k j)) := by
      apply Finset.sum_le_sum
      intro j _
      have h1 := sub_nonneg.mpr (hm (Nat.le_succ j))
      have h2 := sub_nonneg.mpr (hk (Nat.le_succ j))
      change |(h (j + 1) - k (j + 1)) - (h j - k j)| ≤ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = (h m - h 0) + (k m - k 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub, Finset.sum_range_sub]
    _ ≤ 2 * a * T := by
      have hkm : k m ≤ h m := Int.floor_le _
      have htop : h m ≤ a * T := mul_le_mul_of_nonneg_left (cutoffOrdinate_le T m) ha
      linarith

private theorem unitFractionLaw_prefix (x : ℝ) :
    (unitFractionLaw : Measure ℝ).real (Iio x) = max 0 (min x 1) := by
  change (volume.restrict (Ico (0 : ℝ) 1)).real (Iio x) = _
  rw [measureReal_restrict_apply measurableSet_Iio]
  have he : Iio x ∩ Ico (0 : ℝ) 1 = Ico 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff, mem_Iio, mem_Ico, lt_min_iff]
    tauto
  rw [he, Real.volume_real_Ico, sub_zero, max_comm]

private theorem prefix_eq_copy_count {T : ℝ} (hn : 0 < Ncount 0 T) (x : ℝ) :
    (UniformLabels.law (Ncount 0 T) (inverseLogFract T) : Measure ℝ).real (Iio x) =
      ((Finset.univ.filter fun c : Copies T =>
        Int.fract ((1 / (2 * Real.pi * Real.log T)) * c.1.1.im) < x).card : ℝ) /
        (Ncount 0 T : ℝ) := by
  classical
  let f (t : ℝ) := (Iio x).indicator (1 : ℝ → ℝ)
    (Int.fract ((1 / (2 * Real.pi * Real.log T)) * t))
  have he := UniformLabels.integral_law (Ncount 0 T) hn (inverseLogFract T)
    ((Iio x).indicator (1 : ℝ → ℝ)) (measurable_const.indicator measurableSet_Iio)
  rw [integral_indicator_one measurableSet_Iio] at he
  rw [he]
  congr 1
  change (∑ j ∈ Finset.range (Ncount 0 T), f (cutoffOrdinate T j)) = _
  rw [cutoffOrdinate_sum]
  simp [f, copyOrdinate, Set.indicator_apply, Finset.sum_boole]

private theorem tendsto_full_fraction_prefix (x : ℝ) :
    Tendsto (fun T : ℝ =>
      (UniformLabels.law (Ncount 0 T) (inverseLogFract T) : Measure ℝ).real (Iio x))
      atTop (𝓝 ((unitFractionLaw : Measure ℝ).real (Iio x))) := by
  classical
  let v := max 0 (min x 1)
  have hv : v ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hit (y : ℝ) : Int.fract y < x ↔ Int.fract y < v := by
    simp [v, not_lt_of_ge (Int.fract_nonneg y), Int.fract_lt_one]
  rw [unitFractionLaw_prefix]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_count_pos, eventually_uniform_inverseLog_fractional_zero_count hε]
    with T hN hT
  rw [Real.dist_eq, prefix_eq_copy_count hN]
  simpa only [hit] using (show
    |((Finset.univ.filter fun c : Copies T =>
      Int.fract ((1 / (2 * Real.pi * Real.log T)) * c.1.1.im) < v).card : ℝ) /
      (Ncount 0 T : ℝ) - v| < ε from hT v hv)

/-- One-point weak convergence on the real line with the ordinary fractional representative. -/
theorem tendsto_inverseLogFract_law :
    Tendsto (fun T : ℝ => UniformLabels.law (Ncount 0 T) (inverseLogFract T))
      atTop (𝓝 unitFractionLaw) := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, s = Ico a b}
  have hp : IsPiSystem S := by
    rintro s ⟨a, b, rfl⟩ t ⟨c, d, rfl⟩ _
    exact ⟨max a c, min b d, Ico_inter_Ico⟩
  apply hp.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a, b, rfl⟩
    exact measurableSet_Ico
  · intro s hs x hx
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hs x hx
    refine ⟨Ico (x - ε / 2) (x + ε / 2), ⟨_, _, rfl⟩, Ico_mem_nhds (by linarith) (by linarith), ?_⟩
    intro y hy
    apply he
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rintro _ ⟨a, b, rfl⟩
    by_cases hab : a ≤ b
    · have diff (P : ProbabilityMeasure ℝ) :
          (P : Measure ℝ).real (Iio b) - (P : Measure ℝ).real (Iio a) =
            (P : Measure ℝ).real (Ico a b) := by
        rw [← measureReal_sdiff (Iio_subset_Iio hab) measurableSet_Iio]
        congr 1
        ext x
        simp
      have ht := (tendsto_full_fraction_prefix b).sub (tendsto_full_fraction_prefix a)
      simp only [diff] at ht
      apply NNReal.tendsto_coe.mp
      simpa only [ProbabilityMeasure.measureReal_eq_coe_coeFn] using ht
    · simp [Ico_eq_empty_of_le (le_of_not_ge hab)]

/-- The number of positive zero occurrences through the cutoff tends to infinity. -/
theorem prefixCount_atTop : Tendsto (fun T : ℝ => Ncount 0 T) atTop atTop := by
  obtain ⟨c, hc, hcount⟩ := exists_count_normalization
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact tendsto_atTop_mono' atTop hcount
    ((tendsto_id.const_mul_atTop hc).atTop_mul_atTop₀ Real.tendsto_log_atTop)

private theorem genuine_pair_fraction :
    Tendsto (fun T : ℝ => ((Ncount 0 T - 1 : ℕ) : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  have hi : Tendsto (fun T : ℝ => (1 : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_iff (R := ℝ)).2 prefixCount_atTop)
  have ho : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply (show Tendsto (fun T : ℝ => 1 - 1 / (Ncount 0 T : ℝ)) atTop (𝓝 1) from
    by simpa only [sub_zero] using ho.sub hi).congr'
  filter_upwards [eventually_count_pos] with T hn
  rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one, sub_div,
    div_self (by positivity : (Ncount 0 T : ℝ) ≠ 0)]

/-- The mean absolute displacement of genuine consecutive fractional parts vanishes on ℝ. -/
theorem tendsto_mean_abs_inverseLogFract_increment :
    Tendsto (fun T : ℝ =>
      (∑ j ∈ Finset.range (Ncount 0 T - 1), |inverseLogFract T (j + 1) - inverseLogFract T j|) /
        ((Ncount 0 T - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hscale : Tendsto (fun T : ℝ => 1 / (2 * Real.pi * Real.log T)) atTop (𝓝 0) := by
    apply (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
      Tendsto (fun T : ℝ => (1 / (2 * Real.pi)) / Real.log T) atTop (𝓝 0)).congr
    intro T
    rw [div_div]
  have hheight : Tendsto (fun T : ℝ => T / ((Ncount 0 T - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_height_div_count.div genuine_pair_fraction one_ne_zero
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [eventually_count_pos] with T hn
    exact div_div_div_cancel_right₀ (by positivity : (Ncount 0 T : ℝ) ≠ 0) _ _
  apply squeeze_zero' _ _ (by simpa only [mul_zero] using (hscale.const_mul 2).mul hheight)
  · exact Eventually.of_forall fun T => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    calc
      _ ≤ (2 * (1 / (2 * Real.pi * Real.log T)) * T) / ((Ncount 0 T - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (sum_abs_inverseLogFract_increments_le hT _) (Nat.cast_nonneg _)
      _ = _ := by ring

/-- The empirical joint law on the genuine pairs. At cutoffs with fewer than two
occurrences the label sampler uses its default, which is irrelevant to the limit. -/
def inverseLogFractPairLaw (T : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  UniformLabels.law (Ncount 0 T - 1) (fun j => (inverseLogFract T j, inverseLogFract T (j + 1)))

/-- The law of `(U,U)` for one Lebesgue-uniform random variable on the unit interval. -/
def diagonalUnitFractionLaw : ProbabilityMeasure (ℝ × ℝ) :=
  unitFractionLaw.map (f := fun u => (u, u))
    (continuous_id.prodMk continuous_id).measurable.aemeasurable

/-- Genuine consecutive fractional parts converge jointly to the diagonal uniform law. -/
theorem tendsto_inverseLogFractPairLaw :
    Tendsto inverseLogFractPairLaw atTop (𝓝 diagonalUnitFractionLaw) := by
  have hm := ((tendsto_sub_atTop_nat 1).comp prefixCount_atTop).eventually_gt_atTop 0
  have hx := UniformLabels.trim inverseLogFract
    (hm.mono fun T h => ⟨h, Nat.sub_le _ _⟩) genuine_pair_fraction tendsto_inverseLogFract_law
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx
    (continuous_id.prodMk continuous_id)
  have hd : Tendsto (fun T : ℝ => UniformLabels.law (Ncount 0 T - 1)
      (fun j => (inverseLogFract T j, inverseLogFract T j)))
      atTop (𝓝 diagonalUnitFractionLaw) := by
    apply hmap.congr
    intro T
    exact UniformLabels.map_law _ _ (continuous_id.prodMk continuous_id).measurable
  apply UniformLabels.transfer _ _ hm _ hd
  have hmax (r : ℝ) : max 0 |r| = |r| := max_eq_right (abs_nonneg r)
  simpa only [Function.comp_apply, Prod.dist_eq, dist_self, Real.dist_eq, hmax] using
    tendsto_mean_abs_inverseLogFract_increment

/-- For thresholds in the unit interval the limiting joint CDF is their minimum. -/
theorem tendsto_inverseLogFract_pair_count {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun T : ℝ =>
      (((Finset.range (Ncount 0 T - 1)).filter fun j =>
        inverseLogFract T j < x ∧ inverseLogFract T (j + 1) < y).card : ℝ) /
        ((Ncount 0 T - 1 : ℕ) : ℝ)) atTop (𝓝 (min x y)) := by
  classical
  let S := Iio x ×ˢ Iio y
  have hS : MeasurableSet S := measurableSet_Iio.prod measurableSet_Iio
  have hdiag : Measurable (fun u : ℝ => (u, u)) := (continuous_id.prodMk continuous_id).measurable
  have hnull : (diagonalUnitFractionLaw : Measure (ℝ × ℝ)) (frontier S) = 0 := by
    rw [diagonalUnitFractionLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hdiag isClosed_frontier.measurableSet, ← compl_mem_ae_iff]
    have hn (b : ℝ) : ∀ᵐ u ∂(unitFractionLaw : Measure ℝ), u ≠ b :=
      ae_restrict_of_ae (volume.ae_ne b)
    filter_upwards [hn x, hn y] with u hux huy
    change (u, u) ∉ frontier (Iio x ×ˢ Iio y)
    rw [frontier_prod_eq, frontier_Iio, frontier_Iio]
    rintro (hm | hm)
    · exact huy hm.2
    · exact hux hm.1
  have hpre : (fun u : ℝ => (u, u)) ⁻¹' S = Iio (min x y) := by
    ext u
    change (u < x ∧ u < y) ↔ u < min x y
    exact lt_min_iff.symm
  have hlim : (diagonalUnitFractionLaw : Measure (ℝ × ℝ)).real S = min x y := by
    rw [Measure.real_def, diagonalUnitFractionLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hdiag hS, hpre, ← Measure.real_def, unitFractionLaw_prefix]
    rw [min_eq_left ((min_le_left x y).trans hx.2), max_eq_right (le_min hx.1 hy.1)]
  have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      tendsto_inverseLogFractPairLaw hnull)
  change Tendsto (fun T => (inverseLogFractPairLaw T : Measure (ℝ × ℝ)).real S)
    atTop (𝓝 ((diagonalUnitFractionLaw : Measure (ℝ × ℝ)).real S)) at h
  rw [hlim] at h
  apply h.congr'
  filter_upwards [prefixCount_atTop.eventually_ge_atTop 2] with T hn
  have hm : 0 < Ncount 0 T - 1 := by omega
  have he := UniformLabels.integral_law _ hm
    (fun j => (inverseLogFract T j, inverseLogFract T (j + 1)))
    (S.indicator (1 : (ℝ × ℝ) → ℝ)) (measurable_const.indicator hS)
  rw [integral_indicator_one hS] at he
  rw [inverseLogFractPairLaw, he]
  simp only [S, Set.indicator_apply, mem_prod, mem_Iio, Pi.one_apply, Finset.sum_boole]

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_inverseLogFractPairLaw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_inverseLogFractPairLaw

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_inverseLogFract_pair_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_inverseLogFract_pair_count

end RiemannResearch.Analysis.ActualZeroOrdinate
