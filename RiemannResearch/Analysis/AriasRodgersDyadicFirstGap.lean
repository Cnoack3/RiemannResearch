import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.DyadicHorizontalMultiplicityMoments
import RiemannResearch.Analysis.AriasRodgersHeightCondition

/-!
# Dyadic consecutive zeta gaps under GUE

Sample a starting occurrence with ordinate in (T, 2T] and use its true
successor in the global occurrence list. The gap is multiplied by log T/(2π).
The normalization counts all occurrences with multiplicity. Condition (iv)
of Arias de Reyna and Rodgers gives the consecutive spacing limit in the
gamma-density unfolding. A prefix subtraction and a uniform Stirling bound
give the stated law on the dyadic interval in the physical scale.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.AriasRodgersSpacing

open ActualZeroOrdinate ActualZeroDiscrepancy ThreePrimeFirstGap
open AriasRodgersHeight MontgomeryPositiveGap SinePalmGapBlockSieve

/-- Starting occurrence labels in the right-closed dyadic height interval. -/
def dyadicGapStarts (T : ℝ) : Finset ℕ := Finset.Ico (Ncount 0 T) (Ncount 0 (2 * T))

theorem mem_dyadicGapStarts_iff {T : ℝ} {j : ℕ} :
    j ∈ dyadicGapStarts T ↔ T < ordinate j ∧ ordinate j ≤ 2 * T := by
  rw [dyadicGapStarts, Finset.mem_Ico]
  exact and_congr (by rw [← not_lt, ← ordinate_le_iff_count, not_le])
    (ordinate_le_iff_count _ _).symm

private def hit (s x : ℝ) : ℝ := if x ≤ s then 1 else 0

/-- The fraction of dyadic starts whose specified gap is at most s. -/
def dyadicFirstGapFraction (g : ℕ → ℝ) (T s : ℝ) : ℝ :=
  (∑ j ∈ dyadicGapStarts T, hit s (g j)) / (Ncount T (2 * T) : ℝ)

/-- The empirical CDF of consecutive zeta gaps, in physical units of mean
spacing. The last label in the dyadic block uses its global successor. -/
def dyadicConsecutiveGapCDF (T s : ℝ) : ℝ :=
  dyadicFirstGapFraction (fun j => unfoldingScale T * (ordinate (j + 1) - ordinate j)) T s

theorem dyadicConsecutiveGapCDF_eq_card (T s : ℝ) :
    dyadicConsecutiveGapCDF T s =
      (((dyadicGapStarts T).filter (fun j =>
        unfoldingScale T * (ordinate (j + 1) - ordinate j) ≤ s)).card : ℝ) /
        (Ncount T (2 * T) : ℝ) := by
  classical
  simp [dyadicConsecutiveGapCDF, dyadicFirstGapFraction, hit, Finset.sum_boole]

theorem count_sub_one_tendsto_atTop :
    Tendsto (fun T : ℝ => Ncount 0 T - 1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  obtain ⟨B, hb, _⟩ := exists_cutoff_ordinate (k + 1)
  filter_upwards [eventually_ge_atTop B] with T hT
  have ht := hb.trans_le (Ncount_mono le_rfl hT)
  omega

private theorem prefix_firstGapFraction_tendsto {P : ProbabilityMeasure (ℕ → ℝ)}
    (h : GUESpacings P) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T : ℝ =>
      (∑ j ∈ Finset.range (Ncount 0 T), hit s (positions j 0)) / (Ncount 0 T : ℝ))
      atTop (𝓝 (palmFirstGapCDF s)) := by
  have hfront : (firstPalmLaw P : Measure ℝ) (frontier (Iic s)) = 0 := by
    rw [frontier_Iic]
    exact firstPalmLaw_singleton_eq_zero h hs
  have hraw := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (actual_firstGap_tendsto h) hfront
  have hreal := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hraw).comp
    count_sub_one_tendsto_atTop
  change Tendsto (fun T : ℝ =>
    (UniformLabels.law (Ncount 0 T) (fun j => positions j 0) : Measure ℝ).real (Iic s))
    atTop (𝓝 ((firstPalmLaw P : Measure ℝ).real (Iic s))) at hreal
  rw [firstPalmLaw_cdf_eq_fredholm h hs] at hreal
  apply hreal.congr'
  filter_upwards [eventually_count_pos] with T ht
  have he := UniformLabels.integral_law (Ncount 0 T) ht (fun j => positions j 0)
    ((Iic s).indicator (1 : ℝ → ℝ)) (measurable_const.indicator measurableSet_Iic)
  rw [integral_indicator_one measurableSet_Iic] at he
  simpa [hit, Set.indicator_apply] using he

/-- The dyadic consecutive-gap law in the exact gamma-density unfolding. -/
theorem dyadic_smoothFirstGap_tendsto_of_gue {P : ProbabilityMeasure (ℕ → ℝ)}
    (h : GUESpacings P) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => dyadicFirstGapFraction (fun j => positions j 0) T s)
      atTop (𝓝 (palmFirstGapCDF s)) := by
  apply (prefix_difference_div_dyadic_count (prefix_firstGapFraction_tendsto h hs)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T ht
  have hcount : Ncount 0 T ≤ Ncount 0 (2 * T) := Ncount_mono le_rfl (by linarith)
  simp only [dyadicFirstGapFraction, dyadicGapStarts, Finset.sum_Ico_eq_sub _ hcount]

/-- The gamma density differs from the fixed dyadic scale by a bounded amount. -/
theorem dyadic_gammaDensity_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T t : ℝ}, 1 ≤ T → t ∈ Icc T (2 * T) →
      |mu t - unfoldingScale T| ≤ C := by
  obtain ⟨c, hc⟩ := gammaFacts.stirling
  let p := 2 * Real.pi
  let B := (Real.log 2 + |Real.log p|) / p
  have hp : 0 < p := by dsimp [p]; positivity
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨|c| + B, add_nonneg (abs_nonneg _) (div_nonneg
    (add_nonneg hlog2 (abs_nonneg _)) hp.le), ?_⟩
  intro T t hT ht
  have h1 := hT.trans ht.1
  have ht0 : 0 < t := zero_lt_one.trans_le h1
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  let v := (1 / p) * Real.log (t / p)
  have h₁ : |mu t - v| ≤ |c| := by
    have h := hc t (by rwa [abs_of_pos ht0])
    rw [abs_of_pos ht0] at h
    exact h.trans ((div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (div_le_self (abs_nonneg _) (one_le_pow₀ h1)))
  have h₂ : 0 ≤ Real.log t - Real.log T :=
    sub_nonneg.mpr (Real.log_le_log hT0 ht.1)
  have he : Real.log (2 * T) = Real.log 2 + Real.log T :=
    Real.log_mul (by norm_num) hT0.ne'
  have h₃ : Real.log t - Real.log T ≤ Real.log 2 := by
    have hh := Real.log_le_log ht0 ht.2
    linarith only [hh, he]
  have hv : v - unfoldingScale T = ((Real.log t - Real.log T) - Real.log p) / p := by
    change 1 / p * Real.log (t / p) - Real.log T / p = _
    rw [Real.log_div ht0.ne' hp.ne']
    ring
  have h₄ : |v - unfoldingScale T| ≤ B := by
    rw [hv, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (by rw [abs_of_nonneg h₂]; exact add_le_add h₃ le_rfl)) hp.le
  calc
    _ = |(mu t - v) + (v - unfoldingScale T)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₄)

private theorem eventually_gap_scale_comparison {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ j ∈ dyadicGapStarts T, j + 1 < Ncount 0 (2 * T) →
      let g := unfoldingScale T * (ordinate (j + 1) - ordinate j)
      (1 - η) * g ≤ positions j 0 ∧ positions j 0 ≤ (1 + η) * g := by
  obtain ⟨C, _, hC⟩ := dyadic_gammaDensity_error
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    DyadicAnchoredSinePairs.scale_grow.eventually_ge_atTop (C / η)] with T hT hL
  intro j hj hnext
  have hjHeight := mem_dyadicGapStarts_iff.mp hj
  have hnHeight := (ordinate_le_iff_count _ _).mpr hnext
  have hmono : ordinate j ≤ ordinate (j + 1) := (ordinate_le_iff_count j _).mpr
    (Nat.le_succ j |>.trans_lt ((ordinate_le_iff_count (j + 1) _).mp le_rfl))
  have hL' : C ≤ η * unfoldingScale T := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hL
  have hm (u : ℝ) (hu : u ∈ Icc (ordinate j) (ordinate (j + 1))) :
      (1 - η) * unfoldingScale T ≤ mu u ∧ mu u ≤ (1 + η) * unfoldingScale T := by
    have hb := abs_le.mp ((hC hT ⟨hjHeight.1.le.trans hu.1, hu.2.trans hnHeight⟩).trans hL')
    constructor <;> linarith only [hb.1, hb.2]
  have hμ := (RvM.mu_continuous gammaFacts).intervalIntegrable
    (μ := volume) (ordinate j) (ordinate (j + 1))
  have hi (k : ℝ) : IntervalIntegrable (fun _ : ℝ => k) volume (ordinate j) (ordinate (j + 1)) :=
    continuous_const.intervalIntegrable _ _
  change (1 - η) * _ ≤ smoothCount (ordinate (j + 1)) - smoothCount (ordinate j) ∧
    smoothCount (ordinate (j + 1)) - smoothCount (ordinate j) ≤ (1 + η) * _
  rw [smoothCount_sub]
  have hlo := intervalIntegral.integral_mono_on hmono (hi ((1 - η) * unfoldingScale T)) hμ
    (fun u hu => (hm u hu).1)
  have hhi := intervalIntegral.integral_mono_on hmono hμ (hi ((1 + η) * unfoldingScale T))
    (fun u hu => (hm u hu).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact ⟨by convert hlo using 1 <;> ring, by convert hhi using 1 <;> ring⟩

private theorem hit_nonneg (s x : ℝ) : 0 ≤ hit s x := by unfold hit; split <;> norm_num

private theorem hit_le_one (s x : ℝ) : hit s x ≤ 1 := by unfold hit; split <;> norm_num

private theorem hit_le_of_imp {s t x y : ℝ} (h : x ≤ s → y ≤ t) : hit s x ≤ hit t y := by
  by_cases hx : x ≤ s
  · simp [hit, hx, h hx]
  · simpa [hit, hx] using hit_nonneg t y

private theorem eventual_dyadicCDF_sandwich {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) (s : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      dyadicFirstGapFraction (fun j => positions j 0) T ((1 - η) * s) ≤
        dyadicConsecutiveGapCDF T s + (Ncount T (2 * T) : ℝ)⁻¹ ∧
      dyadicConsecutiveGapCDF T s ≤
        dyadicFirstGapFraction (fun j => positions j 0) T ((1 + η) * s) +
          (Ncount T (2 * T) : ℝ)⁻¹ := by
  filter_upwards [eventually_gap_scale_comparison hη] with T h
  let a (j : ℕ) := hit ((1 - η) * s) (positions j 0)
  let b (j : ℕ) := hit s (unfoldingScale T * (ordinate (j + 1) - ordinate j))
  let c (j : ℕ) := hit ((1 + η) * s) (positions j 0)
  let E (j : ℕ) : ℝ := if j = Ncount 0 (2 * T) - 1 then 1 else 0
  have hpt (j : ℕ) (hj : j ∈ dyadicGapStarts T) :
      a j ≤ b j + E j ∧ b j ≤ c j + E j := by
    have hj' := (Finset.mem_Ico.mp hj).2
    by_cases hn : j + 1 < Ncount 0 (2 * T)
    · have he : E j = 0 := if_neg (by omega)
      rw [he, add_zero, add_zero]
      obtain ⟨hl, hu⟩ := h j hj hn
      exact ⟨hit_le_of_imp (fun hgap =>
        le_of_mul_le_mul_left (hl.trans hgap) (by linarith : 0 < 1 - η)),
        hit_le_of_imp (fun hgap =>
          hu.trans (mul_le_mul_of_nonneg_left hgap (by linarith : 0 ≤ 1 + η)))⟩
    · have he : E j = 1 := if_pos (by omega)
      rw [he]
      exact ⟨(hit_le_one _ _).trans (le_add_of_nonneg_left (hit_nonneg _ _)),
        (hit_le_one _ _).trans (le_add_of_nonneg_left (hit_nonneg _ _))⟩
  have hE : (∑ j ∈ dyadicGapStarts T, E j) ≤ 1 := by
    simp only [E, Finset.sum_ite_eq']
    split <;> norm_num
  have hsum (u v : ℕ → ℝ) (huv : ∀ j ∈ dyadicGapStarts T, u j ≤ v j + E j) :
      (∑ j ∈ dyadicGapStarts T, u j) / (Ncount T (2 * T) : ℝ) ≤
        (∑ j ∈ dyadicGapStarts T, v j) / (Ncount T (2 * T) : ℝ) +
          (Ncount T (2 * T) : ℝ)⁻¹ := by
    rw [← one_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (Finset.sum_le_sum huv).trans (by
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl hE)
  exact ⟨hsum a b (fun j hj => (hpt j hj).1), hsum b c (fun j hj => (hpt j hj).2)⟩

theorem dyadic_count_inv_tendsto_zero :
    Tendsto (fun T : ℝ => (Ncount T (2 * T) : ℝ)⁻¹) atTop (𝓝 0) := by
  have hdbl : Tendsto (fun T : ℝ => 2 * T) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [eventually_ge_atTop (x / 2)] with T ht
    linarith
  have hN : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_height_div_count.mul tendsto_inv_atTop_zero
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    field_simp [ht.ne']
  have h := DyadicHMHContour.total_count_div_dyadic_count.mul (hN.comp hdbl)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hdbl.eventually eventually_count_pos] with T hT
  change (Ncount 0 (2 * T) : ℝ) / (Ncount T (2 * T) : ℝ) * (Ncount 0 (2 * T) : ℝ)⁻¹ = _
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hT.ne'), one_mul]

/-- Under GUE, the empirical CDF of true consecutive zeta gaps anchored in
(T, 2T] converges at every nonnegative threshold to the sine-Palm Fredholm CDF. -/
theorem dyadic_consecutiveGapCDF_tendsto_of_gue {P : ProbabilityMeasure (ℕ → ℝ)}
    (h : GUESpacings P) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => dyadicConsecutiveGapCDF T s) atTop (𝓝 (palmFirstGapCDF s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₄ : 0 < ε / 4 := by linarith
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousWithinAt_iff.mp (continuousOn_palmFirstGapCDF s hs) (ε / 4) hε₄
  let η := min (1 / 2 : ℝ) (δ / (2 * (s + 1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hη₁ : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηs : η * s < δ := by
    have he := (le_div_iff₀ (show 0 < 2 * (s + 1) by positivity)).mp (min_le_right
      (1 / 2 : ℝ) (δ / (2 * (s + 1))))
    change η * (2 * (s + 1)) ≤ δ at he
    linarith only [he, hδ, hη]
  have hsub : 0 ≤ (1 - η) * s := mul_nonneg (sub_nonneg.mpr hη₁.le) hs
  have hadd : 0 ≤ (1 + η) * s := mul_nonneg (by positivity) hs
  have hc₁ := hcont (show (1 - η) * s ∈ Ici 0 from hsub) (by
    rw [Real.dist_eq, show (1 - η) * s - s = -(η * s) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hη.le hs)]
    exact hηs)
  have hc₂ := hcont (show (1 + η) * s ∈ Ici 0 from hadd) (by
    rw [Real.dist_eq, show (1 + η) * s - s = η * s by ring,
      abs_of_nonneg (mul_nonneg hη.le hs)]
    exact hηs)
  filter_upwards [eventual_dyadicCDF_sandwich hη hη₁ s,
    Metric.tendsto_nhds.mp (dyadic_smoothFirstGap_tendsto_of_gue h hsub) (ε / 4) hε₄,
    Metric.tendsto_nhds.mp (dyadic_smoothFirstGap_tendsto_of_gue h hadd) (ε / 4) hε₄,
    dyadic_count_inv_tendsto_zero.eventually (gt_mem_nhds hε₄)] with T hT h₁ h₂ h₃
  rw [Real.dist_eq] at hc₁ hc₂ h₁ h₂ ⊢
  obtain ⟨hl, hu⟩ := hT
  exact abs_lt.mpr ⟨by linarith only [hl, (abs_lt.mp h₁).1, (abs_lt.mp hc₁).1, h₃, hε],
    by linarith only [hu, (abs_lt.mp h₂).2, (abs_lt.mp hc₂).2, h₃, hε]⟩

/-- The same consecutive-gap law from the test-function form of GUE (iv). -/
theorem dyadic_consecutiveGapCDF_tendsto_of_conditionIV {P : ProbabilityMeasure (ℕ → ℝ)}
    (hp : SinePalmForwardLaw P) (h : ConditionIV P) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => dyadicConsecutiveGapCDF T s) atTop (𝓝 (palmFirstGapCDF s)) :=
  dyadic_consecutiveGapCDF_tendsto_of_gue ((gueSpacings_iff_conditionIV hp).mpr h) hs

#print axioms dyadic_consecutiveGapCDF_tendsto_of_conditionIV
#print axioms palmFirstGapCDF_div_cube_tendsto

end RiemannResearch.Analysis.AriasRodgersSpacing
