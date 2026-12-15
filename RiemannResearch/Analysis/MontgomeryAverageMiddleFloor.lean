import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# A lower bound at every sufficiently wide interval

Use convexity at an adjustable smaller width b. The two weighted
secant errors survive as nonnegative remainders. One threshold works
for all real widths up to the unfolded height, with no deletions.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open MontgomeryPrimeTrace MicroscopicSelbergPrimeTrace

open ActualZeroOrdinate

theorem middleIntegral_secants {T b r : ℝ} (ht : 1 < T) (hb : 0 < b) (hr : b < r) :
    4*(2*r-b)*middleIntegral T r =
      b*unfoldedWindowEnergy T (2*r) - 2*r*unfoldedWindowEnergy T b +
      2*((r-b)*rightSlack T r r + r*leftSlack T r (r-b)) := by
  have he := middleIntegral_eq ht (hb.trans hr)
  unfold leftSlack rightSlack
  rw [show r-(r-b)=b by ring,← two_mul]
  linarith only [congrArg (fun x : ℝ => (2*r-b)*x) he]

theorem middleIntegral_lower {T b r : ℝ} (ht : 1 < T) (hb : 0 < b) (hr : b < r) :
    b*unfoldedWindowEnergy T (2*r) - 2*r*unfoldedWindowEnergy T b ≤
      4*(2*r-b)*middleIntegral T r := by
  rw [middleIntegral_secants ht hb hr]
  have hp := hb.trans hr
  have hl := (gapSlacks_nonneg ht (sub_pos.mpr hr) (show r-b ≤ r by linarith)).1
  have hu := (gapSlacks_nonneg ht hp le_rfl).2
  exact le_add_of_nonneg_right (by positivity)

theorem double_energy_floor {T r : ℝ} (ht : 1 < T) (hr : 0 < r)
    (hd : r ≤ unfoldedLength T) (hv : 1 / 2 ≤ copyIntensity T ^ 2) :
    2*r^2/3 ≤ unfoldedWindowEnergy T (2*r) := by
  have hp := unfoldedLength_pos ht
  have hu : 2*r/unfoldedLength T ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have hf := windowRatio_floor ht (show 0 < 2*r by positivity)
  have h : 1/6 ≤ windowRatio T (2*r) :=
    le_trans ((le_div_iff₀ (by positivity : 0 < 1+2*r/unfoldedLength T)).mpr
      (by linarith only [hu,hv])) hf
  rw [windowRatio,le_div_iff₀ (by positivity)] at h
  linarith only [h]

theorem middleIntegral_wide {T K r : ℝ} (ht : 1 < T) (hK : 1 < K)
    (hk : K ≤ r) (hd : r ≤ unfoldedLength T) (hv : 1 / 2 ≤ copyIntensity T ^ 2)
    (hu : windowRatio T (r / K) ≤ K / 6) :
    r^2/(24*K) ≤ middleIntegral T r := by
  have kp := zero_lt_one.trans hK
  have hr := kp.trans_le hk
  have hb := div_pos hr kp
  have hbr := div_lt_self hr hK
  have he := double_energy_floor ht hr hd hv
  unfold windowRatio at hu
  have h1 : unfoldedWindowEnergy T (r/K) ≤ r^2/(6*K) :=
    ((div_le_iff₀ (sq_pos_of_pos hb)).mp hu).trans_eq (by field_simp)
  have h2 := middleIntegral_lower ht hb hbr
  have h3 := mul_le_mul_of_nonneg_left he hb.le
  have h4 := mul_le_mul_of_nonneg_left h1 hr.le
  have h5 : r^3/(3*K) ≤ 8*r*middleIntegral T r := by
    have heq : r^3/(3*K) = (r/K)*(2*r^2/3) - 2*r*(r^2/(6*K)) := by field_simp; ring
    rw [heq]
    linarith only [h2,h3,h4,mul_nonneg hb.le (middleIntegral_nonneg ht hr.le)]
  apply (mul_le_mul_iff_right₀ (show 0 < 8*r by positivity)).mp
  exact le_trans (le_of_eq (by field_simp; ring)) h5

/-- A single constant and a single height threshold for the full continuum
of widths. There is no exceptional width in this estimate. -/
theorem middleIntegral_wide_uniform :
    ∃ K : ℝ, 1 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, K ≤ r → r ≤ unfoldedLength T →
      r^2/(24*K) ≤ middleIntegral T r := by
  obtain ⟨C,hc,hu⟩ := windowRatio_uniform
  have hv : Tendsto (fun T => copyIntensity T) atTop (𝓝 1) := tendsto_count_div_mainTerm
  have hk : 1 < 6*C+2 := by linarith
  refine ⟨6*C+2,hk,?_⟩
  filter_upwards [hu,(hv.pow 2).eventually_const_le (by norm_num : (1:ℝ)/2 < 1^2),
    eventually_gt_atTop (1:ℝ)] with T hT hν ht
  intro r hr hd
  exact middleIntegral_wide ht hk hr hd hν ((hT _
    ((le_div_iff₀ (by positivity)).mpr (by linarith))).trans (by linarith))

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.middleIntegral_wide_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms middleIntegral_wide_uniform

end RiemannResearch.Analysis.MontgomeryPositiveGap
