import RiemannResearch.Analysis.ActualOrdinatePairPartition
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.GLSSZeroCounts

/-!
# Two different asymptotic scales for ordered ordinate pairs

For two different uniformly sampled occurrence labels the chance of getting
two different ordinates tends to one without RH, HMH or pair correlation.
The unit-interval bound and the Riemann--von Mangoldt lower count give an
O(1 / T) upper bound for the probability of a tie. Multiplication of that
probability by N(T) - 1 gives the per-occurrence scale of GLSS HMH exactly.
For the horizontal multiplicity convention see https://arxiv.org/abs/2503.15449, §7.
-/

noncomputable section
open Filter Zeta23 Asymptotics
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate
open ActualZeroOrdinate OrdinateCollisionCertificate MontgomeryLocalMass MontgomeryPoisson

/-- Probability of unequal ordinates for a uniformly sampled ordered pair of
different labels. The quotient is zero when there are fewer than two labels. -/
def unequalOrdinatePairFraction (T : ℝ) : ℝ :=
  let S := actualOrdinateSupport T
  let m := actualOrdinateMultiplicity T
  ((∑ t ∈ S, ∑ u ∈ S.erase t, m t * m u : ℕ) : ℝ) /
    ((Ncount 0 T : ℝ) * ((Ncount 0 T : ℝ) - 1))

theorem unequalOrdinatePairFraction_defect {T : ℝ} (hN : 2 ≤ Ncount 0 T) :
    1 - unequalOrdinatePairFraction T =
      ((actualCollision T - Ncount 0 T : ℕ) : ℝ) /
        ((Ncount 0 T : ℝ) * ((Ncount 0 T : ℝ) - 1)) := by
  let n : ℝ := Ncount 0 T
  let u : ℕ := ∑ t ∈ actualOrdinateSupport T, ∑ v ∈ (actualOrdinateSupport T).erase t,
    actualOrdinateMultiplicity T t * actualOrdinateMultiplicity T v
  let e : ℕ := actualCollision T - Ncount 0 T
  have h1 : 1 ≤ Ncount 0 T := by omega
  have hn : (2 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast hN
  have hd : n * (n - 1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  have hh := congrArg (fun k : ℕ => (k : ℝ)) (ordered_distinct_label_pairs_split T)
  change ((Ncount 0 T * (Ncount 0 T - 1) : ℕ) : ℝ) = ((u + e : ℕ) : ℝ) at hh
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_add] at hh
  change n * (n - 1) = (u : ℝ) + (e : ℝ) at hh
  change 1 - (u : ℝ) / (n * (n - 1)) = (e : ℝ) / (n * (n - 1))
  calc
    _ = (n * (n - 1)) / (n * (n - 1)) - (u : ℝ) / (n * (n - 1)) := by rw [div_self hd]
    _ = (n * (n - 1) - (u : ℝ)) / (n * (n - 1)) := (sub_div _ _ _).symm
    _ = _ := by rw [show n * (n - 1) - (u : ℝ) = (e : ℝ) by linarith]

private theorem pair_height_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T → ∀ t : ℝ,
      (actualOrdinateMultiplicity T t : ℝ) ≤ C * Real.log (T + 3) := by
  obtain ⟨C, hC, hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨C, hC, fun T hT t => le_trans ?_ (hrow T hT t)⟩
  classical
  unfold actualOrdinateMultiplicity OrdinateCollisionCertificate.ordinateMultiplicity
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases he : copyOrdinate T j = t
  · norm_num [he, cauchyWeight]
  · simpa [he] using cauchyWeight_nonneg (t - copyOrdinate T j)

theorem eventually_two_ordinate_labels : ∀ᶠ T : ℝ in atTop, 2 ≤ Ncount 0 T := by
  obtain ⟨c, hc, hl⟩ := exists_count_normalization
  filter_upwards [hl, eventually_ge_atTop (2 / c), eventually_ge_atTop (Real.exp 1)]
    with T hlo ht hlog
  have hpos : 0 < T := (Real.exp_pos _).trans_le hlog
  have h1 : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) hlog
  have h2 : 2 ≤ c * T := by simpa [mul_comm] using (div_le_iff₀ hc).mp ht
  have hn : (2 : ℝ) ≤ (Ncount 0 T : ℝ) :=
    h2.trans ((le_mul_of_one_le_right (mul_pos hc hpos).le h1).trans hlo)
  exact_mod_cast hn

/-- On the full ordered-pair scale the missing fraction is O(1 / T)
unconditionally, even though a single tied pair contributes positively. -/
theorem eventually_unequalOrdinatePairFraction_error :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      0 ≤ 1 - unequalOrdinatePairFraction T ∧
      1 - unequalOrdinatePairFraction T ≤ K / T := by
  obtain ⟨C, hC, hu⟩ := pair_height_upper
  obtain ⟨c, hc, hl⟩ := exists_count_normalization
  refine ⟨4 * C / c, by positivity, ?_⟩
  filter_upwards [hl, eventually_two_ordinate_labels, eventually_ge_atTop (9 : ℝ)]
    with T hlow htwo ht
  let n : ℝ := Ncount 0 T
  let e : ℝ := ((actualCollision T - Ncount 0 T : ℕ) : ℝ)
  have htpos : 0 < T := by linarith
  have hn : (2 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast htwo
  have hnpos : 0 < n := by linarith
  have hd : 0 < n * (n - 1) := mul_pos hnpos (by linarith)
  have hn2 : n ≤ 2 * (n - 1) := by linarith
  have hlog : Real.log (T + 3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T * T) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_mul htpos.ne' htpos.ne']; ring
  have hcT : T * Real.log T ≤ n / c := (le_div_iff₀ hc).mpr (by
    change T * Real.log T * c ≤ (Ncount 0 T : ℝ)
    linarith only [hlow])
  have hs : n = ∑ t ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T t : ℝ) := by
    dsimp only [n]
    exact_mod_cast actualCount_eq_sum_ordinateMultiplicity T
  have hE : e ≤ 2 * C * Real.log T * n := by
    calc
      _ ≤ (actualCollision T : ℝ) := by
        dsimp only [e]
        exact_mod_cast Nat.sub_le (actualCollision T) (Ncount 0 T)
      _ = ∑ t ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T t : ℝ)^2 := by
        exact_mod_cast actualCollision_eq_sum_multiplicity_sq T
      _ ≤ ∑ t ∈ actualOrdinateSupport T, (2 * C * Real.log T) * (actualOrdinateMultiplicity T t : ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        rw [pow_two]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        calc
          _ ≤ C * Real.log (T + 3) := hu T htpos.le t
          _ ≤ C * (2 * Real.log T) := mul_le_mul_of_nonneg_left hlog hC.le
          _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum, ← hs]
  rw [unequalOrdinatePairFraction_defect htwo]
  change 0 ≤ e / (n * (n - 1)) ∧ e / (n * (n - 1)) ≤ (4 * C / c) / T
  refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_div_iff₀ hd htpos).mpr ?_⟩
  calc
    e * T ≤ (2 * C * Real.log T * n) * T := mul_le_mul_of_nonneg_right hE htpos.le
    _ = (2 * C * n) * (T * Real.log T) := by ring
    _ ≤ (2 * C * n) * (n / c) := mul_le_mul_of_nonneg_left hcT (by positivity)
    _ = (2 * C / c * n) * n := by ring
    _ ≤ (2 * C / c * n) * (2 * (n - 1)) := mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ = (4 * C / c) * (n * (n - 1)) := by ring

theorem tendsto_unequalOrdinatePairFraction :
    Tendsto unequalOrdinatePairFraction atTop (𝓝 1) := by
  obtain ⟨K, _, he⟩ := eventually_unequalOrdinatePairFraction_error
  have hu : Tendsto (fun T : ℝ => K / T) atTop (𝓝 0) := by
    have hi : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using hi.const_mul K
  have hz := squeeze_zero' (he.mono fun _ h => h.1) (he.mono fun _ h => h.2) hu
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz

/-- Multiplying the missing pair fraction by N - 1 recovers exactly HMH's
per-occurrence normalization. This stronger limit remains open. -/
theorem horizontalMultiplicity_iff_scaled_pair_defect :
    ((fun T : ℝ => ∑ t ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T t : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) ↔
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℝ) - 1) * (1 - unequalOrdinatePairFraction T))
      atTop (𝓝 0) := by
  rw [horizontalMultiplicity_iff_excess_ratio]
  apply tendsto_congr'
  filter_upwards [eventually_two_ordinate_labels] with T ht
  have hn : (2 : ℝ) ≤ (Ncount 0 T : ℝ) := by exact_mod_cast ht
  have hn0 : (Ncount 0 T : ℝ) ≠ 0 := by linarith
  have hn1 : (Ncount 0 T : ℝ) - 1 ≠ 0 := by linarith
  have h := occurrenceCollision_eq_card_add_excess (copyOrdinate T)
  rw [← actualCollision, card_copies] at h
  rw [unequalOrdinatePairFraction_defect ht,
    show actualCollision T - Ncount 0 T = occurrenceExcess (copyOrdinate T) by omega]
  field_simp [hn0, hn1]

/-- info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.eventually_unequalOrdinatePairFraction_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_unequalOrdinatePairFraction_error
/-- info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.tendsto_unequalOrdinatePairFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_unequalOrdinatePairFraction
/-- info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.horizontalMultiplicity_iff_scaled_pair_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizontalMultiplicity_iff_scaled_pair_defect

end RiemannResearch.Analysis.ActualZeroCollisionCertificate
