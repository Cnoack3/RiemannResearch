import RiemannResearch.Analysis.MicroscopicCountTail
import RiemannResearch.Analysis.MicroscopicSquareTailCriteria
import RiemannResearch.Analysis.MicroscopicWindowTailVariance
import RiemannResearch.Analysis.ZeroDPPWindowLattice
import RiemannResearch.Analysis.MontgomeryMicroscopicCovariance

/-! # From the limiting distribution of a zero count to Dyson pair correlation

A relative second-moment bound on long windows supplies uniform integrability
of the squared local counts. Weak convergence at positive rational widths to
laws with sine-process second moments then implies strict positive-gap PCC
and density one of simple critical-line zeros. The weak count laws remain
an analytic hypothesis. See Arias de Reyna
and Rodgers, arXiv:2311.13441, for the full point-process equivalences.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroWindowVariance ActualZeroCollisionCertificate
open MicroscopicCountTail MicroscopicRankCover MicroscopicSquareTailCriteria
open OrdinateWindowVariance ZeroDPPRankVacancy

/-- Bounded continuous tests for the translated count distribution. Subtracting
the value at zero permits integration over the line, since the count vanishes
outside the sampling interval. Its uniform probability measure has mass one. -/
def WindowCountWeakLimitAlong (heights : Filter ℝ) (q : ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 →
    (∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B) →
    Tendsto (fun T => (∫ t : ℝ, f (actualWindowCount T
      (q / (Real.log T / (2*Real.pi))) t)) / T) heights (𝓝 (∫ x, f x ∂ν))

/-- The weak count law along the full height limit. -/
def WindowCountWeakLimit (q : ℝ) (ν : Measure ℝ) : Prop :=
  WindowCountWeakLimitAlong atTop q ν

private theorem model_capped_square_limit (ν : Measure ℝ)
    (h₂ : Integrable (fun x : ℝ => x^2) ν) :
    Tendsto (fun n : ℕ => ∫ x : ℝ, min (x^2) ((n:ℝ)+1) ∂ν) atTop
      (𝓝 (∫ x : ℝ, x^2 ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ => x^2)
  · intro n
    exact (show Continuous (fun x : ℝ => min (x^2) ((n:ℝ)+1)) by fun_prop).aestronglyMeasurable
  · exact h₂
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (by positivity))]
    exact min_le_left _ _
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (⌈x^2⌉₊)] with n hn
    have hle : x^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact (min_eq_left (by linarith : x^2 ≤ (n:ℝ)+1)).symm

/-- After fixing the width, the finite zero cutoff introduces no error at the
bottom endpoint for all sufficiently large heights. -/
theorem eventually_window_energy_eq_count_square (q : ℝ) :
    ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T q =
      (∫ t : ℝ, (actualWindowCount T (q/(Real.log T/(2*Real.pi))) t)^2)/T := by
  obtain ⟨d,hd,hfloor⟩ := exists_ordinate_floor
  have hw : Tendsto (fun T : ℝ => q/(Real.log T/(2*Real.pi))) atTop (𝓝 0) := by
    simp_rw [div_div_eq_mul_div]
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (q*(2*Real.pi))
  filter_upwards [hw.eventually (gt_mem_nhds hd)] with T hT
  rw [integral_actualWindowCount_sq T _ (fun c => hT.le.trans (hfloor T c))]
  rfl

/-- Uniform integrability of the squared counts is enough to transfer the
second moment of a weak count limit along any height filter tending to infinity. -/
theorem window_energy_of_weak_count_limit_of_squareTail {heights : Filter ℝ}
    (hheights : heights ≤ atTop) {q : ℝ} {ν : Measure ℝ}
    (hw : WindowCountWeakLimitAlong heights q ν) (htail : VanishingTranslatedSquareTail q)
    (hν : Integrable (fun x : ℝ => x ^ 2) ν) :
    Tendsto (fun T => unfoldedWindowEnergy T q) heights (𝓝 (∫ x, x ^ 2 ∂ν)) := by
  let K (T : ℝ) := actualWindowCount T (q / (Real.log T / (2 * Real.pi)))
  let E (T : ℝ) := (∫ t : ℝ, (K T t) ^ 2) / T
  let cap (n : ℕ) (x : ℝ) := min (x ^ 2) ((n : ℝ) + 1)
  let B (n : ℕ) (T : ℝ) := (∫ t : ℝ, cap n (K T t)) / T
  let m (n : ℕ) := ∫ x, cap n x ∂ν
  have hB (n : ℕ) : Tendsto (B n) heights (𝓝 (m n)) := by
    apply hw.2 (cap n) (by dsimp [cap]; fun_prop) (by simp [cap] <;> positivity)
    refine ⟨(n : ℝ) + 1, fun x => ?_⟩
    rw [abs_of_nonneg (show 0 ≤ cap n x by exact le_min (sq_nonneg _) (by positivity))]
    exact min_le_right _ _
  have hcap {μ : Measure ℝ} {X : ℝ → ℝ}
      (hX : Measurable X) (h2 : Integrable (fun t => X t ^ 2) μ) (n : ℕ) :
      Integrable (fun t => cap n (X t)) μ := by
    apply h2.mono' (((hX.pow_const 2).min measurable_const).aestronglyMeasurable)
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cap n (X t) from
      le_min (sq_nonneg _) (by positivity))]
    exact min_le_left _ _
  have hm : Tendsto m atTop (𝓝 (∫ x : ℝ, x ^ 2 ∂ν)) := model_capped_square_limit ν hν
  have hE : Tendsto E heights (𝓝 (∫ x : ℝ, x ^ 2 ∂ν)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨n, hn⟩ := (hm.eventually_const_lt ha).exists
      filter_upwards [(hB n).eventually_const_lt hn,
        (eventually_gt_atTop (0 : ℝ)).filter_mono hheights] with T hl hT
      have h2 : Integrable (fun t => (K T t) ^ 2) := windowCount_sq_integrable _ _ _ _
      exact hl.trans_le (div_le_div_of_nonneg_right (integral_mono
        (hcap (actual_count_measurable T _) h2 n) h2 (fun _ => min_le_left _ _)) hT.le)
    · intro z hz
      let δ := (z - (∫ x : ℝ, x ^ 2 ∂ν)) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr hz)
      obtain ⟨J, hJ⟩ := htail δ hδ
      have hmle : m (J ^ 2) ≤ ∫ x : ℝ, x ^ 2 ∂ν :=
        integral_mono (hcap measurable_id hν _) hν (fun _ => min_le_left _ _)
      have hbelow : m (J ^ 2) < z - δ := by dsimp [δ]; linarith
      filter_upwards [hJ.filter_mono hheights, (hB (J ^ 2)).eventually_lt_const hbelow,
        (eventually_gt_atTop (0 : ℝ)).filter_mono hheights] with T htailT hBT hT
      let f := fun t => if (J : ℝ) < K T t then (K T t) ^ 2 else 0
      have hf : Integrable f := truncatedSquare_integrable (fun c : Copies T => c.1.1.im) T _ J
      have h2 : Integrable (fun t => (K T t) ^ 2) := windowCount_sq_integrable _ _ _ _
      have hi : Integrable (fun t => cap (J ^ 2) (K T t)) :=
        hcap (actual_count_measurable T _) h2 (J ^ 2)
      have hpoint (t : ℝ) : (K T t) ^ 2 ≤ cap (J ^ 2) (K T t) + f t := by
        dsimp only [f, cap]
        split_ifs with h
        · exact le_add_of_nonneg_left (le_min (sq_nonneg _) (by positivity))
        · have hs : K T t * K T t ≤ (J : ℝ) * J :=
            mul_self_le_mul_self (actual_window_nonneg T _ t) (le_of_not_gt h)
          have hs' : (K T t) ^ 2 ≤ (J : ℝ) ^ 2 := by simpa only [pow_two] using hs
          rw [Nat.cast_pow, min_eq_left (by linarith only [hs']), add_zero]
      have hI := integral_mono h2 (hi.add hf) hpoint
      change (∫ t : ℝ, (K T t) ^ 2) ≤ ∫ t : ℝ, cap (J ^ 2) (K T t) + f t at hI
      rw [integral_add hi hf] at hI
      have hsum : E T ≤ B (J ^ 2) T + truncatedWindowSecondMoment T q J := by
        simpa only [E, B, truncatedWindowSecondMoment, K, f, add_div] using
          div_le_div_of_nonneg_right hI hT.le
      linarith only [hsum, htailT, hBT]
  exact hE.congr' (((eventually_window_energy_eq_count_square q).filter_mono hheights).mono
    fun _ h => h.symm)

theorem window_energy_of_weak_count_limit {q : ℝ} {ν : Measure ℝ}
    (hw : WindowCountWeakLimit q ν) (hf : BoundedTranslatedFourthMoment q)
    (hν : Integrable (fun x : ℝ => x ^ 2) ν) :
    Tendsto (fun T => unfoldedWindowEnergy T q) atTop (𝓝 (∫ x, x ^ 2 ∂ν)) := by
  apply window_energy_of_weak_count_limit_of_squareTail le_rfl hw _ hν
  apply vanishingTranslatedSquareTail_of_third
  obtain ⟨C, hC, hfour⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfour, eventually_gt_atTop (0 : ℝ)] with T hF hT
  let h := q / (Real.log T / (2 * Real.pi))
  apply le_trans _ hF
  apply div_le_div_of_nonneg_right _ hT.le
  apply integral_mono (actual_cube_integrable T h) (actual_fourth_integrable T h)
  intro t
  change actualWindowCount T h t ^ 3 ≤ actualWindowCount T h t ^ 4
  rw [ZeroDPPCorrelation.actualWindowCount_eq_card]
  generalize ZeroDPPCorrelation.translatedWindowCard T h t = n
  cases n with
  | zero => norm_num
  | succ n =>
    have hx : 1 ≤ ((n.succ : ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    simpa only [mul_one, ← pow_succ] using
      mul_le_mul_of_nonneg_left hx (show 0 ≤ ((n.succ : ℕ):ℝ) ^ 3 by positivity)

private theorem pcc_and_simple_density_of_window_energies
    (hE : ∀ q : ℚ, 0 < q → Tendsto (fun T => unfoldedWindowEnergy T q)
      atTop (𝓝 (sineWindowEnergy q))) :
    PositiveGapPCC ∧
      Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  have hV : RationalSineWindowVariance := fun q hq =>
    (unfoldedWindowVariance_tendsto_iff (by exact_mod_cast hq.le : 0 ≤ (q : ℝ))).mpr (hE q hq)
  exact ⟨positiveGapPCC_of_rationalSineWindowVariance hV,
    (density_one_of_rationalSineWindowVariance hV).1⟩

/-- Single-interval count laws at all positive rational widths suffice for
the ordinary two-point law and density-one simplicity and criticality. -/
theorem pcc_and_simple_density_of_weak_count_laws
    (hf : ∀ q : ℚ, 0 < q → BoundedTranslatedFourthMoment q)
    (hlaw : ∀ q : ℚ, 0 < q → ∃ ν : Measure ℝ,
      WindowCountWeakLimit q ν ∧ Integrable (fun x : ℝ => x ^ 2) ν ∧
      (∫ x, x ^ 2 ∂ν) = sineWindowEnergy q) :
    PositiveGapPCC ∧
      Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply pcc_and_simple_density_of_window_energies
  intro q hq
  obtain ⟨ν, hw, hν, h2⟩ := hlaw q hq
  rw [← h2]
  exact window_energy_of_weak_count_limit hw (hf q hq) hν

/-- The relative short-window second moment alone controls the square tails
in the passage from the weak sine count laws to positive-gap PCC. -/
theorem pcc_and_simple_density_of_weak_count_laws_of_shortUpper
    (hupper : ShortWindowSecondMomentUpper)
    (hlaw : ∀ q : ℚ, 0 < q → ∃ ν : Measure ℝ,
      WindowCountWeakLimit q ν ∧ Integrable (fun x : ℝ => x ^ 2) ν ∧
      (∫ x, x ^ 2 ∂ν) = sineWindowEnergy q) :
    PositiveGapPCC ∧
      Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply pcc_and_simple_density_of_window_energies
  intro q hq
  obtain ⟨ν, hw, hν, h2⟩ := hlaw q hq
  rw [← h2]
  exact window_energy_of_weak_count_limit_of_squareTail le_rfl hw
    (MicroscopicWindowTailVariance.vanishingTranslatedSquareTail_of_shortWindowUpper
      hupper (by exact_mod_cast hq)) hν

end RiemannResearch.Analysis.MontgomeryPositiveGap
