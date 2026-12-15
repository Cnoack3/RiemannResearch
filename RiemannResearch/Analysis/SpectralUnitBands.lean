import RiemannResearch.Analysis.TranslatedTentPower
import RiemannResearch.Analysis.UnfoldedRawSpectrum
import RiemannResearch.Analysis.RetainedBandEstimate
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.UnfoldedSpectralEnergy
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.TentFourierInversion
import Mathlib.Tactic

/-! # An inverse-square estimate on each translated unit band

The frequency location, dilation width and measurable subset of the
interval can all depend on the block height.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open MarkedFourierTail TentFourierInversion

theorem periodogram_le_raw {T B ξ : ℝ} (hd : 1 ≤ countD T) (hl : 0 ≤ lengthU T)
    (hb : 1 ≤ B) (hx : B ≤ |ξ|) : periodogram T ξ + 1 ≤ 3 * (rawPower T ξ + 1) := by
  have hp : 0 < countD T := by linarith
  have h1 := raw_sub_centered hl hb hx
  have h2 := norm_sub_le (raw T ξ) (raw T ξ - Z T ξ)
  rw [sub_sub_cancel] at h2
  have h3 : ‖Z T ξ‖ ≤ ‖raw T ξ‖ + 1 := by
    linarith [(one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hb)]
  rw [periodogram,rawPower]
  field_simp
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h3 2,hd,
    sq_nonneg (‖raw T ξ‖-1),sq_nonneg ‖raw T ξ‖]

theorem twoTents_inverse_square {B ξ : ℝ} (hb : 1 ≤ B) (hx : B ≤ |ξ|) (a b r : ℝ) :
    |twoTents a b r ξ| ≤ (|a|+|b|)/(Real.pi^2 * B^2) := by
  have hp : 0 < B := zero_lt_one.trans_le hb
  have hm (v : ℝ) : tentTransform v ξ ≤ 1/(Real.pi^2 * B^2) := by
    refine (tentTransform_le_inverse_square v (abs_pos.mp (hp.trans_le hx))).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have h := pow_le_pow_left₀ hp.le hx 2
    rw [sq_abs] at h
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  rw [twoTents]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (tentTransform_nonneg r ξ),
    abs_of_nonneg (tentTransform_nonneg (2*r) ξ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hm _) (abs_nonneg a))
    (mul_le_mul_of_nonneg_left (hm _) (abs_nonneg b))).trans ?_
  exact le_of_eq (by ring)

theorem unit_band_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ a b r B u : ℝ, 1 ≤ B →
      ∀ s : Set ℝ, s ⊆ Icc u (u+1) → (∀ ξ ∈ s, B ≤ |ξ|) →
        (∫ ξ in s, |bandDensity a b T r ξ|) ≤ (|a|+|b|) * K / B^2 := by
  obtain ⟨C,hC,h⟩ := unit_power
  refine ⟨3*(C+1)/Real.pi^2,by positivity,?_⟩
  filter_upwards [h,countD_atTop.eventually (eventually_ge_atTop 1),
    lengthU_atTop.eventually (eventually_ge_atTop 0)] with T ht hd hl
  intro a b r B u hb s hs hx
  let L := (|a|+|b|)/(Real.pi^2*B^2)
  have hp : 0 ≤ L := by unfold L; positivity
  have hi : IntegrableOn (rawPower T) (Icc u (u+1)) := (rawPower_continuous T).integrableOn_Icc
  have hj : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc u (u+1)) :=
    continuous_const.integrableOn_Icc
  have hk : IntegrableOn (fun ξ => L*3 * (rawPower T ξ + 1)) (Icc u (u+1)) :=
    (hi.add hj).const_mul (L*3)
  have hpt (ξ : ℝ) (hξ : ξ ∈ s) :
      |bandDensity a b T r ξ| ≤ L*3 * (rawPower T ξ + 1) := by
    rw [bandDensity,abs_mul,mul_assoc L]
    exact mul_le_mul (twoTents_inverse_square hb (hx ξ hξ) a b r)
      ((spectrum_abs_le _ _).trans (periodogram_le_raw hd hl hb (hx ξ hξ))) (abs_nonneg _) hp
  refine (setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _) hpt
    (hk.mono_set hs)).trans ?_
  refine (setIntegral_mono_set (s:=s) (t:=Icc u (u+1)) hk (ae_of_all _ fun x =>
    mul_nonneg (by positivity) (add_nonneg (rawPower_nonneg T x) zero_le_one))
    (ae_of_all _ fun _ hu => hs hu)).trans ?_
  change (∫ ξ in Icc u (u+1), L*3 * (rawPower T ξ + 1)) ≤ _
  rw [integral_const_mul,integral_add hi hj,setIntegral_const,Real.volume_real_Icc,
    show u+1-u = 1 by ring,max_eq_left zero_le_one,smul_eq_mul,one_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (ht u) (le_refl 1)) (by positivity)).trans ?_
  unfold L
  exact le_of_eq (by ring)

end RiemannResearch.Analysis.ExactDyadicUnfolding
