import RiemannResearch.Analysis.AriasRodgersDyadicFirstGap
import RiemannResearch.Analysis.ActualCenteredConsecutiveGapPatch

/-!
# The joint law of the physical gaps on either side of a dyadic zero

A uniform occurrence in (T,2T] uses its global predecessor and successor.
The centered spacing formulation and its forward equivalent are those of
Arias de Reyna and Rodgers, Theorem 26, https://arxiv.org/abs/2311.13441.
For bounded Lipschitz tests the two boundary labels cost at most twice the
oscillation. The interior errors telescope to O(T), before normalization.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AriasRodgersSpacing
open ThreePrimeFirstGap ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap
open AriasRodgersHeight

/-- Distances from the root to its immediately preceding and following positions. -/
def adjacentPair (z : ℤ → ℝ) : ℝ × ℝ := (-z (-1), z 1)

theorem continuous_adjacentPair : Continuous adjacentPair :=
  (continuous_apply (-1 : ℤ)).neg.prodMk (continuous_apply (1 : ℤ))

/-- The pair of gaps in units of the physical dyadic mean spacing. -/
def physicalGapPair (T : ℝ) (j : ℕ) : ℝ × ℝ :=
  (unfoldingScale T * (ordinate j - ordinate (j - 1)),
   unfoldingScale T * (ordinate (j + 1) - ordinate j))

/-- Sample every occurrence label with ordinate in (T,2T]. -/
def dyadicGapPairLaw (T : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  UniformLabels.law (Ncount T (2 * T)) (fun i => physicalGapPair T (Ncount 0 T + i))

def palmGapPairLaw (Q : ProbabilityMeasure (ℤ → ℝ)) : ProbabilityMeasure (ℝ × ℝ) :=
  Q.map continuous_adjacentPair.measurable.aemeasurable

private theorem dyadic_count_pos' :
    ∀ᶠ T : ℝ in atTop, 0 < Ncount T (2 * T) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), DyadicAnchoredSinePairs.block_mass_pos] with T ht hm
  rw [DyadicAnchoredSinePairs.block_mass ht] at hm
  exact_mod_cast hm

private theorem dyadic_law_of_prefix {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (x : ℕ → E) {μ : ProbabilityMeasure E}
    (hx : Tendsto (fun N => labelLaw N x) atTop (𝓝 μ)) :
    Tendsto (fun T => UniformLabels.law (Ncount T (2 * T)) (fun i => x (Ncount 0 T + i)))
      atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  obtain ⟨L, hL⟩ := hl
  have h := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hx f hb ⟨L, hL⟩).comp
    count_sub_one_tendsto_atTop
  let F (T : ℝ) := ∑ j ∈ Finset.range (Ncount 0 T), f (x j)
  have hp : Tendsto (fun T => F T / (Ncount 0 T : ℝ)) atTop (𝓝 (∫ z, f z ∂μ)) := by
    apply h.congr'
    filter_upwards [eventually_count_pos] with T ht
    exact UniformLabels.integral_law _ ht x f hL.continuous.measurable
  apply (prefix_difference_div_dyadic_count hp).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ), dyadic_count_pos'] with T ht hd
  rw [UniformLabels.integral_law _ hd _ f hL.continuous.measurable]
  unfold F
  rw [Ncount_add (a := 0) (b := T) ht (by linarith), Finset.sum_range_add, add_sub_cancel_left]

private theorem ordinate_mono' : Monotone ordinate := fun i j hij =>
  (ordinate_le_iff_count i _).mpr (hij.trans_lt ((ordinate_le_iff_count j _).mp le_rfl))

private theorem smoothPair_succ (j : ℕ) :
    adjacentPair (centeredPositions (j + 1)) = (positions j 0, positions (j + 1) 0) := by
  apply Prod.ext
  · simp [adjacentPair, centeredPositions_neg_one_succ]
  · have h := congrFun (forwardPositions_centeredPositions (j + 1)) 0
    simpa [adjacentPair, forwardPositions] using h

private theorem gap_error {T C x y : ℝ} (h : ∀ u ∈ Icc T (2 * T), |mu u - unfoldingScale T| ≤ C)
    (hx : T ≤ x) (hy : y ≤ 2 * T) (hxy : x ≤ y) :
    |unfoldingScale T * (y - x) - (smoothCount y - smoothCount x)| ≤ C * (y - x) := by
  have hi := (RvM.mu_continuous gammaFacts).intervalIntegrable (μ := volume) x y
  have hc (k : ℝ) : IntervalIntegrable (fun _ : ℝ => k) volume x y :=
    continuous_const.intervalIntegrable _ _
  have hh (u : ℝ) (hu : u ∈ Icc x y) := abs_le.mp (h u ⟨hx.trans hu.1, hu.2.trans hy⟩)
  have hlo := intervalIntegral.integral_mono_on hxy (hc (unfoldingScale T - C)) hi
    (fun u hu => by linarith only [(hh u hu).1])
  have hup := intervalIntegral.integral_mono_on hxy hi (hc (unfoldingScale T + C))
    (fun u hu => by linarith only [(hh u hu).2])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hup
  rw [smoothCount_sub, abs_le]
  constructor <;> linarith only [hlo, hup]

private theorem sum_comparison (d : ℕ) (p q y : ℕ → ℝ) {T H A : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hym : Monotone y) (hy : ∀ i, y i ∈ Icc T (2 * T))
    (hb : ∀ i, |p i - q i| ≤ H)
    (hi : ∀ i, 0 < i → i + 1 < d → |p i - q i| ≤ A * (y (i + 2) - y i)) :
    |(∑ i ∈ Finset.range d, p i) - (∑ i ∈ Finset.range d, q i)| ≤ 2 * H + A * (2 * T) := by
  have hpt (i : ℕ) (hm : i ∈ Finset.range d) : |p i - q i| ≤
      (if i = 0 then H else 0) + (if i = d - 1 then H else 0) + A * (y (i + 2) - y i) := by
    have hn := Finset.mem_range.mp hm
    have hnn : 0 ≤ A * (y (i + 2) - y i) := mul_nonneg hA (sub_nonneg.mpr (hym (by omega)))
    split_ifs with h₁ h₂ h₃
    · linarith only [hb i, hH, hnn]
    · linarith only [hb i, hnn]
    · linarith only [hb i, hnn]
    · simpa only [zero_add] using hi i (by omega) (by omega)
  have hend (n : ℕ) : (∑ i ∈ Finset.range d, if i = n then H else 0) ≤ H := by
    rw [Finset.sum_ite_eq']
    split <;> simp_all
  have hspan : (∑ i ∈ Finset.range d, (y (i + 2) - y i)) ≤ 2 * T := by
    rw [OrdinateLagPhase.lag_gap_sum_identity]
    calc
      _ ≤ ∑ _i ∈ Finset.range 2, T := Finset.sum_le_sum fun i _ => by
        linarith only [(hy (d + i)).2, (hy i).1]
      _ = _ := by simp [two_mul]
  rw [← Finset.sum_sub_distrib]
  have h := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [h, hend 0, hend (d - 1), mul_le_mul_of_nonneg_left hspan hA]

private theorem physical_test_error (f : ℝ × ℝ → ℝ) {H : ℝ} {L : NNReal}
    (hH : ∀ x y, dist (f x) (f y) ≤ H) (hL : LipschitzWith L f) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      |(∑ i ∈ Finset.range (Ncount T (2 * T)), f (physicalGapPair T (Ncount 0 T + i))) -
        ∑ i ∈ Finset.range (Ncount T (2 * T)), f (adjacentPair (centeredPositions (Ncount 0 T + i)))| ≤
        2 * H + C * (2 * T) := by
  obtain ⟨K, hK, hμ⟩ := dyadic_gammaDensity_error
  refine ⟨(L : ℝ) * K, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_count_pos] with T ht hm
  let m := Ncount 0 T
  let d := Ncount T (2 * T)
  let u (i : ℕ) := ordinate (m - 1 + i)
  let y (i : ℕ) := min (2 * T) (max T (u i))
  have um : Monotone u := fun _ _ h => ordinate_mono' (Nat.add_le_add_left h _)
  have ym : Monotone y := monotone_const.min (monotone_const.max um)
  have yb (i : ℕ) : y i ∈ Icc T (2 * T) :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have hsplit : Ncount 0 (2 * T) = m + d := Ncount_add (by linarith) (by linarith)
  have hM : 0 < m := hm
  have heq (i : ℕ) (h₁ : 0 < i) (h₂ : i ≤ d) : y i = u i := by
    have hn : m ≤ m - 1 + i ∧ m - 1 + i < Ncount 0 (2 * T) := by omega
    have hloc := mem_dyadicGapStarts_iff.mp
      (show m - 1 + i ∈ dyadicGapStarts T from Finset.mem_Ico.mpr hn)
    change min (2 * T) (max T (u i)) = u i
    rw [max_eq_right (show T ≤ u i from hloc.1.le), min_eq_right (show u i ≤ 2 * T from hloc.2)]
  have h0 : 0 ≤ H := by simpa using hH (0, 0) (0, 0)
  apply sum_comparison d _ _ y h0 (mul_nonneg L.coe_nonneg hK) ym yb
    (fun i => by simpa only [Real.dist_eq] using hH _ _)
  intro i hi hj
  have h₀ := heq i hi (by omega)
  have h₂ := heq (i + 2) (by omega) (by omega)
  have hb₀ := yb i
  have hb₂ := yb (i + 2)
  rw [h₀] at hb₀
  rw [h₂] at hb₂
  have hu₁ := um (show i ≤ i + 1 by omega)
  have hu₂ := um (show i + 1 ≤ i + 2 by omega)
  have hbound (u : ℝ) (hu : u ∈ Icc T (2 * T)) := hμ ht hu
  have hleft := gap_error hbound hb₀.1 (hu₂.trans hb₂.2) hu₁
  have hright := gap_error hbound (hb₀.1.trans hu₁) hb₂.2 hu₂
  let n := m - 1 + i
  have hmid : m + i = n + 1 := by dsimp [n]; omega
  have hid : dist (physicalGapPair T (m + i)) (adjacentPair (centeredPositions (m + i))) ≤
      K * (u (i + 2) - u i) := by
    rw [hmid, smoothPair_succ, Prod.dist_eq]
    apply max_le
    · change |unfoldingScale T * (ordinate (n + 1) - ordinate n) - positions n 0| ≤ _
      have he : ordinate (n + 1) = u (i + 1) := rfl
      simp only [positions, Nat.add_zero, he]
      exact hleft.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu₂ _) hK)
    · change |unfoldingScale T * (ordinate (n + 1 + 1) - ordinate (n + 1)) - positions (n + 1) 0| ≤ _
      have he : ordinate (n + 1) = u (i + 1) := rfl
      have he' : ordinate (n + 1 + 1) = u (i + 2) := rfl
      simp only [positions, Nat.add_zero, he, he']
      exact hright.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hu₁ _) hK)
  rw [h₀, h₂, ← Real.dist_eq]
  exact (hL.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left hid L.coe_nonneg).trans_eq
    (by ring))

/-- Full weak convergence of the two genuine neighboring gaps on the
dyadic physical scale, counting every occurrence of a zero. -/
theorem dyadicGapPairLaw_tendsto {Q : ProbabilityMeasure (ℤ → ℝ)} (h : CenteredGUEBlocks Q) :
    Tendsto dyadicGapPairLaw atTop (𝓝 (palmGapPairLaw Q)) := by
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (actual_centeredPositions_tendsto h) continuous_adjacentPair
  have hprefix : Tendsto (fun N => labelLaw N (fun j => adjacentPair (centeredPositions j)))
      atTop (𝓝 (palmGapPairLaw Q)) := hp.congr fun N => labelLaw_map _ _ _
        continuous_adjacentPair.measurable
  have hsmooth := dyadic_law_of_prefix _ hprefix
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  have hy := tendsto_iff_forall_lipschitz_integral_tendsto.mp hsmooth f hb hl
  obtain ⟨H, hH⟩ := hb
  obtain ⟨L, hL⟩ := hl
  obtain ⟨C, hC⟩ := physical_test_error f hH hL
  have hheight : Tendsto (fun T : ℝ => T / (Ncount T (2 * T) : ℝ)) atTop (𝓝 0) := by
    have hh := prefix_difference_div_dyadic_count (f := fun t => t) tendsto_height_div_count
    simpa only [show ∀ t : ℝ, 2 * t - t=t by intro t; ring] using hh
  have hbound := (dyadic_count_inv_tendsto_zero.const_mul (2 * H)).add
    (hheight.const_mul (2 * C))
  simp only [mul_zero, add_zero] at hbound
  have hd : Tendsto (fun T => (∫ z, f z ∂dyadicGapPairLaw T) -
      ∫ z, f z ∂UniformLabels.law (Ncount T (2 * T))
        (fun i => adjacentPair (centeredPositions (Ncount 0 T + i)))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hbound
    filter_upwards [hC, dyadic_count_pos'] with T ht hD
    rw [dyadicGapPairLaw, UniformLabels.integral_law _ hD _ _ hL.continuous.measurable,
      UniformLabels.integral_law _ hD _ _ hL.continuous.measurable, ← sub_div, Real.norm_eq_abs,
      abs_div, Nat.abs_cast]
    exact (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)).trans_eq (by ring)
  simpa using hd.add hy

theorem centeredGUEBlocks_of_conditionIV {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable))
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure _) Q) :
    CenteredGUEBlocks Q := by
  apply centeredGUEBlocks_of_forward_limit _ hshift
  apply tendsto_of_prefix_laws
  intro d
  exact ((conditionIV_iff_blocks _).mp hIV d).congr fun N =>
    (labelLaw_map N positions (projectBlock d) (continuous_projectBlock d).measurable).symm

theorem dyadicGapPairLaw_of_conditionIV {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable))
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure _) Q) :
    Tendsto dyadicGapPairLaw atTop (𝓝 (palmGapPairLaw Q)) :=
  dyadicGapPairLaw_tendsto (centeredGUEBlocks_of_conditionIV hIV hshift)

end RiemannResearch.Analysis.AriasRodgersSpacing
