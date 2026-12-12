import RiemannResearch.Analysis.MicroscopicSelbergCriterion
import RiemannResearch.Analysis.MicroscopicSelbergEdge
import RiemannResearch.Analysis.MicroscopicSelbergBoundary
import RiemannResearch.Analysis.MicroscopicSelbergMeanSquare
import RiemannResearch.Analysis.MicroscopicSelbergUniformDiagonal
import RiemannResearch.Analysis.MicroscopicSelbergDiagonal
import RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance

/-! # Quantitative comparison for arbitrary Selberg prime cutoffs

Keep the same observation interval, all zero occurrences, and the physical shift
2πq/log T. Split the Landau sum at √T to exploit the bounded response at high
frequencies. Source: user-provided generalization of the trimmed comparison.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap

/-- Finite signed remainder with prime cutoff Y. -/
def cutoffTrace (T Y q : ℝ) : ℝ :=
  let s := primeCutoff Y
  let y := fun t => discrepancy t - polynomial s t
  incrementCovariance T (shift T q) y y + 2 * horizontalTrace T (shift T q) s

def cutoffLandauAbs (T Y q : ℝ) : ℝ :=
  ∑ p ∈ primeCutoff Y, |traceWeight T (shift T q) p * modeError T p|

/-- The mean-square error has coefficient minus one after combining the
mixed and pure terms. The signed Landau sum has coefficient minus two. -/
theorem cutoff_identity (T Y q : ℝ) :
    let h := shift T q
    let s := primeCutoff Y
    let X := polynomial s
    pureArgumentWidthMoment T q - (lowVariance q + cutoffTrace T Y q) =
      2 * (incrementCovariance T h discrepancy X - completeWindows T h s) -
      2 * (∑ p ∈ s, traceWeight T h p * modeError T p) -
      (incrementCovariance T h X X - primeDiagonal T h s) +
      (primeDiagonal T h s - lowVariance q) := by
  dsimp only [cutoffTrace]
  have he := mixed_covariance_sub_horizontal T (shift T q) (primeCutoff Y)
    (fun p hp => (Finset.mem_filter.mp hp).2.one_lt)
  rw [variance_identity T q (primeCutoff Y)]
  unfold modeError
  linarith only [he]

private theorem response_bound (q v : ℝ) : |response q v| ≤ 4 * Real.pi * q^2 := by
  rw [response, abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (Real.abs_sinc_le_one (Real.pi*q*v)) 2

/-- Saturation away from frequency zero. -/
theorem response_half_bound (q : ℝ) {v : ℝ} (hv : 1 / 2 ≤ v) :
    |response q v| ≤ 16 / Real.pi := by
  by_cases hq : q = 0
  · rw [hq, response]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      Real.sinc_zero, one_pow, mul_one, abs_zero]
    positivity
  have hv0 : 0 < v := by linarith
  rw [response, abs_of_nonneg (by positivity), Real.sinc_of_ne_zero
    (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hq) hv0.ne')]
  rw [show 4 * Real.pi * q^2 * (Real.sin (Real.pi*q*v) / (Real.pi*q*v))^2 =
    4 * Real.sin (Real.pi*q*v)^2 / (Real.pi*v^2) by field_simp]
  have hs := Real.sin_sq_le_one (Real.pi*q*v)
  generalize Real.sin (Real.pi*q*v) = w at hs ⊢
  field_simp
  nlinarith only [hs, hv, sq_nonneg (v - 1 / 2)]

/-- The second bound confines quadratic growth to the short prefix p ≤ √T.
Both estimates control absolute sums and need no signed cancellation. -/
theorem cutoff_landau_bounds :
    ∃ K > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, 0 ≤ Y → Y ≤ 2*T → ∀ q : ℝ,
      cutoffLandauAbs T Y q ≤ 4 * Real.pi * K * q^2 * (Y/T) ∧
      cutoffLandauAbs T Y q ≤ 4 * Real.pi * K * (q^2 / Real.sqrt T) +
        (16 / Real.pi) * K * (Y/T) := by
  obtain ⟨K,hK,hk⟩ := edge_mass_bound
  refine ⟨K,hK,?_⟩
  filter_upwards [hk, eventually_gt_atTop (1 : ℝ)] with T h ht
  intro Y hY hYT q
  have ht0 := zero_lt_one.trans ht
  have htL := Real.log_pos ht
  have hs : primeCutoff Y ⊆ primeCutoff (2*T) := by
    intro p hp
    obtain ⟨hmem,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨h0,hpY⟩ := Finset.mem_Ioc.mp hmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨h0,hpY.trans (Nat.floor_mono hYT)⟩, hp'⟩
  have hpy (p : ℕ) (hp : p ∈ primeCutoff Y) : (p : ℝ) ≤ Y :=
    (Nat.le_floor_iff hY).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have hb (s : Finset ℕ) (hs' : s ⊆ primeCutoff Y) (Z B : ℝ) (hZ : 0 ≤ Z)
      (hB : 0 ≤ B) (hz : ∀ p ∈ s, (p : ℝ) ≤ Z)
      (hc : ∀ p ∈ s, |response q (Real.log p / Real.log T)| ≤ B) :
      (∑ p ∈ s, |traceWeight T (shift T q) p * modeError T p|) ≤ B * (K * Z / T) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h s (hs'.trans hs) Z hZ hz) hB)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [traceWeight_mul_modeError ht (Finset.mem_filter.mp (hs' hp)).2, abs_mul]
    exact mul_le_mul_of_nonneg_right (hc p hp) (abs_nonneg _)
  unfold cutoffLandauAbs
  constructor
  · exact (hb _ (Finset.Subset.refl _) Y _ hY (by positivity : 0 ≤ 4 * Real.pi * q^2)
      hpy (fun _ _ => response_bound _ _)).trans_eq (by ring)
  · let small := fun p : ℕ => (p : ℝ) ≤ Real.sqrt T
    rw [← Finset.sum_filter_add_sum_filter_not (primeCutoff Y) small]
    have h1 := hb _ (Finset.filter_subset small (primeCutoff Y)) (Real.sqrt T) _
      (Real.sqrt_nonneg _) (by positivity : 0 ≤ 4 * Real.pi * q^2)
      (fun _ hp => (Finset.mem_filter.mp hp).2) (fun _ _ => response_bound _ _)
    have h2 := hb _ (Finset.filter_subset (fun p => ¬ small p) (primeCutoff Y)) Y _ hY
      (by positivity : 0 ≤ 16 / Real.pi)
      (fun p hp => hpy p (Finset.mem_filter.mp hp).1) (by
        intro p hp
        have hp' : Real.sqrt T < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
        apply response_half_bound
        apply (le_div_iff₀ htL).mpr
        have hh := Real.log_le_log (Real.sqrt_pos.mpr ht0) hp'.le
        rw [Real.log_sqrt ht0.le] at hh
        linarith)
    apply (add_le_add h1 h2).trans_eq
    have hsqrt := Real.sqrt_pos.mpr ht0
    have he : K * Real.sqrt T / T = K / Real.sqrt T := by
      apply (div_eq_div_iff ht0.ne' hsqrt.ne').mpr
      rw [mul_assoc, Real.mul_self_sqrt ht0.le]
    rw [he]
    ring

/-- On a fixed logarithmic power schedule the old small-shift estimate has
one extra logarithm compared with the absolute Landau budget. -/
theorem prime_increment_error_scaled {T Y : ℝ} (hT : 1 < T) (hY : 1 ≤ Y)
    (hYT : Y ≤ T) (q : ℝ) :
    |incrementCovariance T (shift T q) (polynomial (primeCutoff Y)) (polynomial (primeCutoff Y)) -
      primeDiagonal T (shift T q) (primeCutoff Y)| ≤
        104 * (Real.log 4 + 4) * q^2 * (Y/T) / Real.log T := by
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hy := zero_lt_one.trans_le hY
  apply (prime_increment_error ht hY (shift T q)).trans
  calc
    _ ≤ 26 * ((shift T q)^2 * ((Real.log 4 + 4) * Y * Real.log T)) /
        (Real.pi^2 * T) := by
      gcongr
    _ = _ := by
      unfold shift
      field_simp
      ring

/-- Separate parameters for the endpoint, Landau and centered diagonal constants. -/
def widthLoss (D K C T q : ℝ) : ℝ :=
  2 * (D * q / Real.sqrt T) + 8 * Real.pi * K * (q^2 / Real.sqrt T) +
    C * (q / Real.log T)^2

def cutoffLoss (A T Y : ℝ) : ℝ :=
  A * (Y/T) + 4 / Real.pi^2 * (1 - Real.log Y / Real.log T)

/-- First compare at the *actual* bandwidth. This also applies to a fixed
fractional log band, with no approximation of its continuum endpoint. -/
theorem comparison_at_band :
    ∃ D > (0 : ℝ), ∃ K > (0 : ℝ), ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, 1 < Y → Y ≤ 2*T → ∀ q : ℝ, 0 < q → shift T q ≤ δ →
        |pureArgumentWidthMoment T q -
          (lowVariance (q * (Real.log Y / Real.log T)) + cutoffTrace T Y q)| ≤
          widthLoss D K C T q + (32 / Real.pi * K + 104 / Real.pi^2) * (Y/T) := by
  obtain ⟨D,hD,δ,hδ,he⟩ := covariance_endpoint_uniform
  obtain ⟨K,hK,hk⟩ := cutoff_landau_bounds
  obtain ⟨C,hC,hc⟩ := diagonal_quadratic
  refine ⟨D,hD,K,hK,C,hC,δ,hδ,?_⟩
  filter_upwards [he,hk,eventually_gt_atTop (1 : ℝ)] with T heT hkT hT
  intro Y hY hYT q hq hs
  have hY0 := (zero_lt_one.trans hY).le
  have h1 := abs_le.mp (heT q hq hs Y hY0 hYT)
  have hl : |∑ p ∈ primeCutoff Y, traceWeight T (shift T q) p * modeError T p| ≤
      cutoffLandauAbs T Y q := Finset.abs_sum_le_sum_abs _ _
  have h2 := abs_le.mp (hl.trans (hkT Y hY0 hYT q).2)
  have h3 := abs_le.mp (prime_increment_error_uniform (zero_lt_one.trans hT) hY0 (shift T q))
  have h4 := abs_le.mp (hc hT hY hq)
  have hi := cutoff_identity T Y q
  dsimp only at hi
  unfold widthLoss
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  rw [abs_le]
  constructor
  · linarith only [hi, h1.1, h2.2, h3.2, h4.1]
  · linarith only [hi, h1.2, h2.1, h3.1, h4.2]

/-- A common threshold over the whole region √T ≤ Y ≤ T and 0 < q ≤ δ log T/(2π). -/
theorem comparison_uniform :
    ∃ D > (0 : ℝ), ∃ K > (0 : ℝ), ∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, 1 < Y → Y ≤ T → 1 / 2 ≤ Real.log Y / Real.log T →
        ∀ q : ℝ, 0 < q → shift T q ≤ δ →
        |pureArgumentWidthMoment T q - (lowVariance q + cutoffTrace T Y q)| ≤
          widthLoss D K C T q + cutoffLoss A T Y := by
  obtain ⟨D,hD,K,hK,C,hC,δ,hδ,h⟩ := comparison_at_band
  refine ⟨D,hD,K,hK,C,hC,32 / Real.pi * K + 104 / Real.pi^2,by positivity,δ,hδ,?_⟩
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with T hb hT
  intro Y hY hYT hr q hq hs
  have hr' := (div_le_one (Real.log_pos hT)).mpr (Real.log_le_log (zero_lt_one.trans hY) hYT)
  have ha := hb Y hY (by linarith) q hq hs
  have hd := lowVariance_band hq hr hr'
  apply (abs_sub_le _ (lowVariance (q * (Real.log Y / Real.log T)) + cutoffTrace T Y q) _).trans
  rw [add_sub_add_right_eq_sub, cutoffLoss, ← add_assoc]
  exact add_le_add ha hd

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
