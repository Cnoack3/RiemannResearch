import RiemannResearch.Analysis.UnfoldedRawSpectrum
import RiemannResearch.Analysis.UnfoldedSpectralTail
import RiemannResearch.Analysis.UnfoldedSpectralEnergy
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.UnfoldedPairComparison
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.MarkedFourierTail
import Mathlib.Tactic

/-! # Removing the background on an arbitrary retained high band

One constant works for all upper cutoffs, even if they depend on the
height. The estimate also applies to the whole exterior of a band.
The gain over the absolute spectral tail is 1/(B √D).
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing MarkedFourierTail TentFourierInversion

theorem majorant_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ B : ℝ, 1 ≤ B →
      (∫ ξ in {x : ℝ | B ≤ |x|}, majorant T r ξ) ≤ C/B := by
  obtain ⟨K,hK,h⟩ := small_majorant
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h] with T ht
  intro r hr B hb
  refine sum_shells (majorant_integrable T hr) hK.le ?_ hb
  intro b h1
  have hp : 0 < b := by linarith
  let d := 1/(4*b)
  have hd : 0 ≤ d := by unfold d; positivity
  have hu : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hi := (majorant_integrable T hd).const_mul 4
  have hpt (ξ : ℝ) (hξ : ξ ∈ band b (2*b)) : majorant T r ξ ≤ 4 * majorant T d ξ := by
    rw [majorant,majorant,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (shell_tent hp hξ.1 hξ.2 r)
      (add_nonneg (periodogram_nonneg _ _) zero_le_one)
  refine (setIntegral_mono_on (majorant_integrable T hr).integrableOn
    hi.integrableOn (band_measurable b (2*b)) hpt).trans ?_
  refine (setIntegral_le_integral hi (ae_of_all _ fun ξ =>
    mul_nonneg (by norm_num) (majorant_nonneg _ _ _))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (ht d hd hu) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  unfold d
  exact le_of_eq (by ring)

/-- The signed and positive tests are both linear combinations of two tents. -/
def twoTents (a b r ξ : ℝ) :=
  a * tentTransform r ξ + b * tentTransform (2*r) ξ

def twoMajorant (a b T r ξ : ℝ) :=
  |a| * majorant T r ξ + |b| * majorant T (2*r) ξ

theorem twoMajorant_nonneg (a b T r ξ : ℝ) : 0 ≤ twoMajorant a b T r ξ :=
  add_nonneg (mul_nonneg (abs_nonneg _) (majorant_nonneg _ _ _))
    (mul_nonneg (abs_nonneg _) (majorant_nonneg _ _ _))

theorem twoMajorant_integrable (a b T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (twoMajorant a b T r) :=
  ((majorant_integrable T hr).const_mul _).add
    ((majorant_integrable T (show 0 ≤ 2*r by positivity)).const_mul _)

theorem twoTents_dominate (a b T r ξ : ℝ) :
    |twoTents a b r ξ| * (periodogram T ξ + 1) ≤ twoMajorant a b T r ξ := by
  have hh := abs_add_le (a * tentTransform r ξ) (b * tentTransform (2*r) ξ)
  rw [abs_mul,abs_mul,abs_of_nonneg (tentTransform_nonneg r ξ),
    abs_of_nonneg (tentTransform_nonneg (2*r) ξ)] at hh
  refine (mul_le_mul_of_nonneg_right hh (add_nonneg (periodogram_nonneg T ξ)
    zero_le_one)).trans ?_
  unfold twoMajorant majorant
  exact le_of_eq (by ring)

theorem twoMajorant_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a b r : ℝ, 0 ≤ r →
      ∀ B : ℝ, 1 ≤ B → ∀ s : Set ℝ, s ⊆ {ξ : ℝ | B ≤ |ξ|} →
        (∫ ξ in s, twoMajorant a b T r ξ) ≤ (|a|+|b|)*C/B := by
  obtain ⟨C,hC,h⟩ := majorant_tail
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T ht
  intro a b r hr B hb s hs
  refine (setIntegral_mono_set (s:=s) (t:={ξ : ℝ | B ≤ |ξ|})
    (twoMajorant_integrable a b T hr).integrableOn
    (ae_of_all _ (twoMajorant_nonneg _ _ _ _)) (ae_of_all _ fun _ hx => hs hx)).trans ?_
  have hp : 0 ≤ 2*r := by positivity
  unfold twoMajorant
  rw [integral_add ((majorant_integrable T hr).const_mul _).integrableOn
    ((majorant_integrable T hp).const_mul _).integrableOn,integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (ht r hr B hb) (abs_nonneg a))
    (mul_le_mul_of_nonneg_left (ht _ hp B hb) (abs_nonneg b))).trans ?_
  exact le_of_eq (by ring)

def bandDensity (a b T r ξ : ℝ) :=
  twoTents a b r ξ * (periodogram T ξ - formFactor ξ)

def pairDensity (a b T r ξ : ℝ) :=
  twoTents a b r ξ * offDiagonal T ξ

theorem density_bound (a b T r ξ : ℝ) :
    |bandDensity a b T r ξ| ≤ twoMajorant a b T r ξ := by
  rw [bandDensity,abs_mul]
  exact (mul_le_mul_of_nonneg_left (spectrum_abs_le T ξ)
    (abs_nonneg _)).trans (twoTents_dominate _ _ _ _ _)

theorem bandDensity_integrable (a b T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (bandDensity a b T r) := by
  have he : bandDensity a b T r = fun ξ =>
      a * (tentTransform r ξ * (periodogram T ξ - formFactor ξ)) +
        b * (tentTransform (2*r) ξ * (periodogram T ξ - formFactor ξ)) := by
    funext ξ
    rw [bandDensity,twoTents,add_mul,mul_assoc a,mul_assoc b]
  rw [he]
  exact ((tent_error T hr).1.const_mul _).add
    ((tent_error T (show 0 ≤ 2*r by positivity)).1.const_mul _)

theorem rawPower_le_count {T : ℝ} (hd : 0 < countD T) (ξ : ℝ) :
    rawPower T ξ ≤ countD T := by
  have hu : ‖raw T ξ‖ ≤ countD T := by
    unfold raw
    refine (norm_sum_le _ _).trans ?_
    simp [countD,wave_norm]
  rw [rawPower,div_le_iff₀ hd,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hu 2

theorem pairDensity_integrable (a b : ℝ) {T r : ℝ} (hd : 0 < countD T) (_hr : 0 ≤ r) :
    Integrable (pairDensity a b T r) := by
  have hi : Integrable (twoTents a b r) :=
    ((transform_integrable r).const_mul a).add ((transform_integrable (2*r)).const_mul b)
  have ho : Continuous (offDiagonal T) := by unfold offDiagonal; fun_prop
  refine (hi.norm.mul_const (countD T + 1)).mono'
    (hi.aestronglyMeasurable.mul ho.aestronglyMeasurable) ?_
  refine ae_of_all _ fun ξ => ?_
  have he := rawPower_eq hd ξ
  change ‖twoTents a b r ξ * offDiagonal T ξ‖ ≤ ‖twoTents a b r ξ‖ * (countD T + 1)
  rw [norm_mul,Real.norm_eq_abs (offDiagonal T ξ)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [rawPower_nonneg T ξ],by linarith [rawPower_le_count hd ξ]⟩) (norm_nonneg _)

theorem high_pointwise {T B ξ : ℝ} (hd : 1 ≤ countD T) (hl : 0 ≤ lengthU T)
    (hb : 1 ≤ B) (hx : B ≤ |ξ|) (a b r : ℝ) :
    |bandDensity a b T r ξ - pairDensity a b T r ξ| ≤
      (2 / (B * Real.sqrt (countD T))) * twoMajorant a b T r ξ := by
  have h0 := power_change hd hl hb hx
  have he := rawPower_eq (zero_lt_one.trans_le hd) ξ
  rw [bandDensity,pairDensity,formFactor,min_eq_right (hb.trans hx),← mul_sub,
    show periodogram T ξ - 1 - offDiagonal T ξ = periodogram T ξ - rawPower T ξ by linarith,
    abs_mul,abs_sub_comm (periodogram T ξ)]
  refine (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  have hp : 0 < B := by linarith
  exact mul_le_mul_of_nonneg_left (twoTents_dominate _ _ _ _ _) (by positivity)

/-- The complete exterior or any retained subset, with both endpoints free. -/
theorem high_band_replacement :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a b r : ℝ, 0 ≤ r →
      ∀ B : ℝ, 1 ≤ B → ∀ s : Set ℝ, s ⊆ {ξ : ℝ | B ≤ |ξ|} →
        (∫ ξ in s, |bandDensity a b T r ξ - pairDensity a b T r ξ|) ≤
          (|a|+|b|) * C / (B^2 * Real.sqrt (countD T)) := by
  obtain ⟨C,hC,h⟩ := twoMajorant_tail
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,countD_atTop.eventually (eventually_ge_atTop 1),
    lengthU_atTop.eventually (eventually_ge_atTop 0)] with T ht hd hl
  intro a b r hr B hb s hs
  have hp : 0 < B := zero_lt_one.trans_le hb
  refine (setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _)
    (fun _ hx => high_pointwise hd hl hb (hs hx) a b r)
    ((twoMajorant_integrable a b T hr).const_mul _).integrableOn).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (ht a b r hr B hb s hs) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end RiemannResearch.Analysis.ExactDyadicUnfolding
