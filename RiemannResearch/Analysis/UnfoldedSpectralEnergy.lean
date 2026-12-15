import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.UnfoldedPairComparison
import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import Mathlib.Tactic

/-! # A uniform microscopic estimate for the actual centered spectrum

Once the block height is large, all smaller tents are controlled by a
single unit tent. The height threshold is independent of the width.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing TentFourierIntegral MarkedFourierTail TentFourierInversion
open DyadicPrimeGapZeroMode (ranks)
open DyadicGapVarianceDuality (triangle)

theorem factorial_small (T : ℝ) {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) :
    factorial T (tent r) ≤ r * factorial T (tent 1) := by
  unfold factorial pairs
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  generalize position T j - position T i = x
  unfold tent
  refine max_le ?_ (mul_nonneg hr (le_max_right _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
  linarith only [mul_le_mul_of_nonneg_right h1 (abs_nonneg x)]

theorem covariance_upper {T r : ℝ} (hd : 0 < countD T) (hl : 0 ≤ lengthU T)
    (hr : 0 ≤ r) :
    covariance T (tent r) ≤ r + factorial T (tent r) + lengthU T / countD T * r^2 := by
  have hab : U T ≤ U (2*T) := sub_nonneg.mp hl
  have hrow : 0 ≤ ∑ i ∈ ranks T, row (U T) (U (2*T)) (tent r) (position T i) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => le_max_right _ _
  have hov : (∫ u, tent (lengthU T) u * tent r u) ≤ lengthU T * r^2 := by
    rw [← integral_tent_mass r hr,← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ =>
      mul_nonneg (le_max_right _ _) (le_max_right _ _)) ((tent_integrable r).const_mul _)
    refine ae_of_all _ fun u => ?_
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (abs_nonneg _)) hl)
      (le_max_right _ _)
  rw [covariance_exact hab (tent_continuous r) (tent_integrable r) (fun x => by simp [tent]),
    show tent r 0 = r by simp [tent,hr],factorial]
  field_simp
  linarith only [hrow,hov]

theorem small_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∫ ξ, tentTransform r ξ * periodogram T ξ) ≤ K*r := by
  obtain ⟨C,hC,hb⟩ := triangle_envelope
  refine ⟨2*C+4,by positivity,?_⟩
  filter_upwards [eventually_geometry,lengthU_atTop.eventually (eventually_ge_atTop 0),
    lengthU_ratio.eventually_lt_const (show (1:ℝ) < 2 by norm_num),hb 1 zero_le_one,
    (factorial_sub_triangle zero_le_one).eventually_lt_const zero_lt_one]
    with T hg hl hq ht hf
  intro r hr h1
  change factorial T (tent 1) - triangle T 1 < 1 at hf
  change lengthU T / countD T < 2 at hq
  have hu : factorial T (tent 1) ≤ 2*C+1 := by linarith only [ht,hf]
  have hx : (∫ ξ, tentTransform r ξ * periodogram T ξ) = covariance T (tent r) :=
    spectral_identity T hr
  rw [hx]
  refine (covariance_upper (hg.1.trans_le hg.2.2.1) hl hr).trans ?_
  linarith only [factorial_small T hr h1,mul_le_mul_of_nonneg_left hu hr,
    mul_le_mul_of_nonneg_right hq.le (sq_nonneg r),mul_le_mul_of_nonneg_left h1 hr]

def majorant (T r ξ : ℝ) := tentTransform r ξ * (periodogram T ξ + 1)

theorem majorant_nonneg (T r ξ : ℝ) : 0 ≤ majorant T r ξ :=
  mul_nonneg (tentTransform_nonneg _ _) (add_nonneg (periodogram_nonneg _ _) zero_le_one)

theorem majorant_integrable (T : ℝ) {r : ℝ} (hr : 0 ≤ r) : Integrable (majorant T r) := by
  unfold majorant
  simp only [mul_add,mul_one]
  exact (periodogram_integrable T hr).add (transform_integrable r)

theorem small_majorant :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (∫ ξ, majorant T r ξ) ≤ K*r := by
  obtain ⟨K,hK,h⟩ := small_energy
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [h] with T ht
  intro r hr h1
  simp only [majorant,mul_add,mul_one]
  rw [integral_add (periodogram_integrable T hr) (transform_integrable r),integral_transform hr]
  linarith only [ht r hr h1]

theorem spectrum_abs_le (T ξ : ℝ) :
    |periodogram T ξ - formFactor ξ| ≤ periodogram T ξ + 1 := by
  have h0 : 0 ≤ formFactor ξ := le_min (abs_nonneg _) zero_le_one
  have h1 : formFactor ξ ≤ 1 := min_le_right _ _
  exact abs_le.mpr ⟨by linarith [periodogram_nonneg T ξ],by linarith⟩

theorem density_majorant (T r ξ : ℝ) :
    |signedDensity T r ξ| ≤ majorant T (2*r) ξ + 3/2 * majorant T r ξ := by
  rw [signedDensity,abs_mul]
  have hw : |weight r ξ| ≤ tentTransform (2*r) ξ + 3/2 * tentTransform r ξ := by
    have h1 := tentTransform_nonneg (2*r) ξ
    have h2 := tentTransform_nonneg r ξ
    unfold weight
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (mul_le_mul hw (spectrum_abs_le T ξ) (abs_nonneg _)
    ((abs_nonneg _).trans hw)).trans ?_
  unfold majorant
  exact le_of_eq (by ring)

/-- The estimate is simultaneous, including for any shrinking width. -/
theorem small_spectral_absolute :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1/2 →
      (∫ ξ, |signedDensity T r ξ|) ≤ K*r := by
  obtain ⟨K,hK,h⟩ := small_majorant
  refine ⟨7/2*K,by positivity,?_⟩
  filter_upwards [h] with T ht
  intro r hr hb
  have hp : 0 ≤ 2*r := by positivity
  have ha := majorant_integrable T hp
  have hd := (majorant_integrable T hr).const_mul (3/2)
  have h' := integral_mono (spectral_dilation_exact T hr).1.abs (ha.add hd)
    (density_majorant T r)
  change (∫ ξ, |signedDensity T r ξ|) ≤
    ∫ ξ, majorant T (2*r) ξ + 3/2 * majorant T r ξ at h'
  rw [integral_add ha hd,integral_const_mul] at h'
  linarith only [h',ht _ hp (by linarith),ht _ hr (by linarith)]

theorem spectral_shrinking {r : ℝ → ℝ} (hr : ∀ᶠ T in atTop, 0 ≤ r T)
    (h : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun T => spectralDilation T (r T)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := small_spectral_absolute
  have ht := h.const_mul K
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hb,hr,h.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with T hu h0 h1
  rw [spectralDilation]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact hu _ h0 h1.le

end RiemannResearch.Analysis.ExactDyadicUnfolding
