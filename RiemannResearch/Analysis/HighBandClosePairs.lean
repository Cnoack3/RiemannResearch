import RiemannResearch.Analysis.HighBandPairCriterion
import RiemannResearch.Analysis.UnfoldedSpectralTail
import RiemannResearch.Analysis.UnfoldedSpectralEnergy
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.PositiveSpectralDilation
import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.LogarithmicFejerPositiveMajorant
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.DyadicFujiiTriangle
import Mathlib.Tactic

/-! # High-frequency dilation and short actual gaps

Uniform in all widths, the retained signed integral above the plateau
threshold equals the nonnegative physical pair weight up to O(r² + 1/B).
The estimate can be divided by r even when the width varies with height.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing MarkedFourierTail TentFourierIntegral TentFourierInversion
open DyadicPrimeGapZeroMode (ranks)
open DyadicGapVarianceDuality (sineTriangle sineTriangle_bounds)

def highSigned (T r B : ℝ) := ∫ ξ in band 1 B, signedDensity T r ξ

def closePairs (T r : ℝ) := factorial T (fun u => if |u| ≤ r then 1 else 0)

def pairDilation (T r : ℝ) := factorial T (tent (2*r)) - 3/2 * factorial T (tent r)

theorem covariance_lower {T r : ℝ} (hd : 0 < countD T) (hl : 0 ≤ lengthU T)
    (hr : 0 ≤ r) :
    r + factorial T (tent r) - 2*r^2 ≤ covariance T (tent r) := by
  have hab : U T ≤ U (2*T) := sub_nonneg.mp hl
  have hrow : (∑ i ∈ ranks T, row (U T) (U (2*T)) (tent r) (position T i)) ≤
      countD T * r^2 := by
    rw [show countD T * r^2 = ∑ _i ∈ ranks T, r^2 by simp [countD]]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [row_shift hab,← integral_tent_mass r hr]
    exact setIntegral_le_integral (tent_integrable r) (ae_of_all _ fun _ => le_max_right _ _)
  have hov : 0 ≤ ∫ u, tent (lengthU T) u * tent r u :=
    integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)
  rw [covariance_exact hab (tent_continuous r) (tent_integrable r) (fun x => by simp [tent]),
    show tent r 0 = r by simp [tent,hr],factorial]
  field_simp
  linarith only [hrow,hov]

theorem tentError_bound :
    ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r →
      |tentError T r - factorial T (tent r)| ≤ 3*r^2 := by
  filter_upwards [countD_atTop.eventually (eventually_gt_atTop 0),
    lengthU_atTop.eventually (eventually_ge_atTop 0),
    lengthU_ratio.eventually_lt_const (show (1:ℝ) < 2 by norm_num)]
    with T hd hl hq
  intro r hr
  rw [tentError,(tent_error T hr).2]
  change lengthU T / countD T < 2 at hq
  exact abs_le.mpr ⟨by linarith only [covariance_lower hd hl hr,sine_le_square hr,sq_nonneg r],
    by linarith only [covariance_upper hd hl hr,(sineTriangle_bounds hr).1,
      mul_le_mul_of_nonneg_right hq.le (sq_nonneg r)]⟩

/-- A single estimate for all inner cutoffs, with absolute values inside. -/
theorem inner_absolute :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, ∀ A : ℝ, 1 ≤ A →
      (∫ ξ in core A, |signedDensity T r ξ|) ≤ K*A*r^2 := by
  obtain ⟨K,hK,h⟩ := small_majorant
  refine ⟨32*K,by positivity,?_⟩
  filter_upwards [h] with T ht
  intro r A ha
  have hp : 0 < A := by linarith
  let d := 1/(2*A)
  have hd : 0 ≤ d := by unfold d; positivity
  have hu : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hi := (majorant_integrable T hd).const_mul (64*A^2*r^2)
  have hx (ξ : ℝ) (hξ : |ξ| < A) :
      |signedDensity T r ξ| ≤ 64*A^2*r^2 * majorant T d ξ := by
    have he : d*A = 1/2 := by unfold d; field_simp
    have hl := FractionalFejer.tentTransform_lower hd
      ((mul_le_mul_of_nonneg_left hξ.le hd).trans_eq he)
    have hl' := mul_le_mul_of_nonneg_left hl (sq_nonneg A)
    rw [show A^2 * d^2 = 1/4 by rw [← mul_pow,mul_comm A,he]; norm_num] at hl'
    have hw : |weight r ξ| ≤ 64*A^2*r^2 * tentTransform d ξ := by
      unfold weight
      apply abs_le.mpr
      constructor <;> linarith only [mul_le_mul_of_nonneg_left hl' (sq_nonneg r),
        tentTransform_le_mass (2*r) ξ,tentTransform_le_mass r ξ,
        tentTransform_nonneg (2*r) ξ,tentTransform_nonneg r ξ,sq_nonneg r]
    rw [signedDensity,abs_mul,majorant,← mul_assoc]
    exact mul_le_mul hw (spectrum_abs_le T ξ) (abs_nonneg _)
      (mul_nonneg (by positivity) (tentTransform_nonneg _ _))
  refine (setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _)
    (fun x hx' => hx x hx') hi.integrableOn).trans ?_
  refine (setIntegral_le_integral hi (ae_of_all _ fun _ =>
    mul_nonneg (by positivity) (majorant_nonneg _ _ _))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (ht d hd hu) (by positivity)).trans ?_
  unfold d
  exact le_of_eq (by field_simp <;> ring)

theorem inner_quadratic :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r A : ℝ, 1 ≤ A →
      |truncated T r A| ≤ K*A*r^2 := by
  obtain ⟨K,hK,h⟩ := inner_absolute
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T ht
  intro r A ha
  rw [truncated,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact ht r A ha

theorem low_quadratic :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r →
      |truncated T r 1| ≤ K*r^2 := by
  obtain ⟨K,hK,h⟩ := inner_quadratic
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T ht
  intro r _
  simpa only [mul_one] using ht r 1 le_rfl

theorem high_signed_approximation :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ B : ℝ, 1 ≤ B →
      |highSigned T r B - pairDilation T r| ≤ K * (r^2 + 1/B) := by
  obtain ⟨A,hA,ha⟩ := low_quadratic
  obtain ⟨C,hC,hc⟩ := truncation_error
  refine ⟨A+C+17,by positivity,?_⟩
  filter_upwards [ha,hc,tentError_bound] with T h1 h2 h3
  intro r hr B hb
  have hp : 0 ≤ 2*r := by positivity
  have hu := abs_le.mp (h2 r hr B hb)
  have he : truncated T r B = truncated T r 1 + highSigned T r B :=
    core_split hb (spectral_dilation_exact T hr).1
  have hx : spectralDilation T r = tentError T (2*r) - 3/2 * tentError T r := by
    rw [(spectral_dilation_exact T hr).2,tentError,tentError,(tent_error T hp).2,
      (tent_error T hr).2]
  rw [he,hx] at hu
  have hb0 : 0 < B := zero_lt_one.trans_le hb
  have h0 : 0 ≤ (A+17)*(1/B) := by positivity
  have hl := abs_le.mp (h1 r hr)
  have hv := abs_le.mp (h3 r hr)
  have hw := abs_le.mp (h3 _ hp)
  unfold pairDilation
  rw [show (A+C+17)*(r^2+1/B) = A*r^2 + C*r^2 + 17*r^2 + C/B + (A+17)*(1/B) by ring]
  apply abs_le.mpr
  constructor <;> linarith only [hu.1,hu.2,hl.1,hl.2,hv.1,hv.2,hw.1,hw.2,
    h0,mul_nonneg hC.le (sq_nonneg r),sq_nonneg r]

theorem pairDilation_sandwich (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r/2 * closePairs T r ≤ pairDilation T r ∧
      pairDilation T r ≤ r * closePairs T (2*r) - r/2 * closePairs T 0 := by
  have h (x : ℝ) :
      r/2 * (if |x| ≤ r then 1 else 0) ≤ tent (2*r) x - 3/2 * tent r x ∧
      tent (2*r) x - 3/2 * tent r x ≤
        r * (if |x| ≤ 2*r then 1 else 0) - r/2 * (if |x| ≤ 0 then 1 else 0) := by
    by_cases hz : |x| ≤ 0
    · have h0 : |x| = 0 := le_antisymm hz (abs_nonneg _)
      simp only [tent,h0,sub_zero,if_pos (by linarith : (0:ℝ) ≤ 2*r),if_pos hr,
        if_pos le_rfl,max_eq_left hr,max_eq_left (by linarith : (0:ℝ) ≤ 2*r)]
      constructor <;> linarith
    rw [if_neg hz,mul_zero,sub_zero]
    by_cases hx : |x| ≤ r
    · have hx' : |x| ≤ 2*r := by linarith
      rw [if_pos hx,if_pos hx',tent,tent,max_eq_left (sub_nonneg.mpr hx'),
        max_eq_left (sub_nonneg.mpr hx)]
      constructor <;> linarith [abs_nonneg x]
    rw [if_neg hx,tent,tent,max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]
    by_cases hy : |x| ≤ 2*r
    · rw [if_pos hy,max_eq_left (sub_nonneg.mpr hy)]
      constructor <;> linarith
    rw [if_neg hy,max_eq_right (sub_nonpos.mpr (le_of_not_ge hy))]
    simp
  unfold closePairs pairDilation factorial pairs
  simp only [← mul_div_assoc,← sub_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  constructor
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => (h _).1) (Nat.cast_nonneg _)
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => (h _).2) (Nat.cast_nonneg _)

theorem high_signed_sandwich :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ B : ℝ, 1 ≤ B →
      r/2 * closePairs T r - K * (r^2 + 1/B) ≤ highSigned T r B ∧
        highSigned T r B ≤ r * closePairs T (2*r) - r/2 * closePairs T 0 + K * (r^2 + 1/B) := by
  obtain ⟨K,hK,h⟩ := high_signed_approximation
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T ht
  intro r hr B hb
  obtain ⟨hm,hp⟩ := abs_le.mp (ht r hr B hb)
  obtain ⟨hl,hu⟩ := pairDilation_sandwich T hr
  constructor <;> linarith only [hm,hp,hl,hu]

end RiemannResearch.Analysis.ExactDyadicUnfolding
