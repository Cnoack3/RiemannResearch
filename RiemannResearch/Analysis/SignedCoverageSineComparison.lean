import RiemannResearch.Analysis.SignedCoverageEdge
import RiemannResearch.Analysis.SinePalmCoverageLoss
import RiemannResearch.Analysis.SignedCoverageRanks
import RiemannResearch.Analysis.AriasRodgersHeightCondition

/-!
# One-sided Palm comparisons for the signed zeta detector

Source: the DPP Atlas, “Central-strip stop-loss localization”. Tests at an
arbitrary positive sequence of widths approaching zero suffice for all
positive shrinking-width schedules. Only a one-sided comparison is used.
-/

noncomputable section
open Filter Set MeasureTheory Asymptotics Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SignedCoverageEdge
open AriasRodgersHeight GLSSHorizontalThirdMoment
open SignedOccurrenceSlidingDetector SignedCoverageRanks SignedCoverageTail
open SinePalmGapBlockSieve MontgomeryPositiveGap DyadicFirstGapContour
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open ThreePrimeFirstGap DyadicAnchoredSinePairs DyadicPrimeGapZeroMode DyadicHMHContour

theorem shortfall_mono_width {u v g : ℝ} (hu : 0 < u) (huv : u ≤ v) (hg : 0 ≤ g) :
    shortfall u g ≤ shortfall v g := by
  rw [shortfall_eq_triangle hu, shortfall_eq_triangle (hu.trans_le huv)]
  exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_left hg hu huv) 1) le_rfl

theorem dyadic_coverage_mono {A T u v : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (hu : 0 < u) (huv : u ≤ v) :
    coverageLoss A T (2*T) (u / unfoldingScale T) ≤ coverageLoss A T (2*T) (v / unfoldingScale T) := by
  rw [coverageLoss_eq_internalRoots hA hb hT hu, coverageLoss_eq_internalRoots hA hb hT (hu.trans_le huv)]
  apply Finset.sum_le_sum
  intro j _
  apply shortfall_mono_width hu huv
  have hm : Monotone ordinate := fun i k hik =>
    (ordinate_le_iff_count i _).mpr (hik.trans_lt ((ordinate_le_iff_count k _).mp le_rfl))
  exact mul_nonneg (scale_pos hT).le (sub_nonneg.mpr (hm (Nat.le_succ j)))

theorem shrinking_coverage_of_countable_upper {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hupper : ∀ j, ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop,
      normalizedThreeSideLoss T (r j / unfoldingScale T) ≤ palmCoverageLoss (r j) + η)
    {q : ℝ → ℝ} (hq : ∀ᶠ T in atTop, 0 < q T) (hq0 : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun T => coverageLoss A T (2*T) (q T / unfoldingScale T) / (Ncount T (2*T) : ℝ))
      atTop (𝓝 0) := by
  have hr' : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr0, Eventually.of_forall hr⟩
  have hmodel := palmCoverageLoss_tendsto_zero.comp hr'
  have hedge : Tendsto (fun T : ℝ => 4 * Real.pi * rightConstant / Real.log T) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (4 * Real.pi * rightConstant)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨j,hj⟩ := (hmodel.eventually_lt_const he).exists
  change palmCoverageLoss (r j) < ε/3 at hj
  filter_upwards [hq, hq0.eventually_lt_const (hr j), hupper j (ε/3) he,
    dyadic_coverage_sub_threeSideLoss_uniform hA hb, hedge.eventually_lt_const he,
    eventually_gt_atTop (1:ℝ)] with T hp hsmall hupperT hEdge hErr hT
  have hm := div_le_div_of_nonneg_right (dyadic_coverage_mono hA hb hT hp hsmall.le)
    (Nat.cast_nonneg (Ncount T (2*T)) : (0:ℝ) ≤ Ncount T (2*T))
  have hdiff := (abs_le.mp (hEdge (r j / unfoldingScale T) (div_pos (hr j) (scale_pos hT)))).2
  have hpos : 0 ≤ coverageLoss A T (2*T) (q T / unfoldingScale T) / (Ncount T (2*T) : ℝ) := by
    rw [coverageLoss_eq_internalRoots hA hb hT hp]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (le_max_right _ _) hp.le) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
  linarith

theorem hmh_density_of_countable_upper {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hF : FujiiThirdMomentAt 2) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hupper : ∀ j, ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop,
      normalizedThreeSideLoss T (r j / unfoldingScale T) ≤ palmCoverageLoss (r j) + η) :
    ((fun T : ℝ => ∑ t ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T t : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2*T) : ℝ)) atTop (𝓝 1) := by
  let q := fun T : ℝ => T⁻¹
  have hq : ∀ᶠ T in atTop, 0 < q T := (eventually_gt_atTop (0:ℝ)).mono fun _ ht => inv_pos.mpr ht
  have hcov := shrinking_coverage_of_countable_upper hA hb hr hr0 hupper hq
    (show Tendsto q atTop (𝓝 0) from tendsto_inv_atTop_zero)
  apply hmh_and_density_of_fujii_coverage hA hb hF (fun T => q T / unfoldingScale T)
  · filter_upwards [hq, eventually_gt_atTop (1:ℝ)] with T hp hT
    exact div_pos hp (scale_pos hT)
  · apply hcov.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
    rw [block_mass ht]

end RiemannResearch.Analysis.SignedCoverageEdge
