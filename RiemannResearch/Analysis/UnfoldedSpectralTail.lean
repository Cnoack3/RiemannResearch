import RiemannResearch.Analysis.UnfoldedSpectralEnergy
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Uniform truncation of the signed spectral test

On a frequency shell [B,2B) in absolute value, the tent transform of
width 1/(4B) stays away from its zeros relative to the inverse-square
envelope. Sum the resulting geometric majorants before passing to the
limit in height. This bounds both frequency tails at once.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing MarkedFourierTail TentFourierInversion DyadicAnchoredSinePairs

private theorem shell_sin {B ξ : ℝ} (hb : 0 < B) (hl : B ≤ |ξ|) (hu : |ξ| < 2 * B) :
    1/2 ≤ |Real.sin (Real.pi * (1/(4*B)) * ξ)| := by
  have h := Real.le_sin_mul (show 0 ≤ |ξ| / (2*B) by positivity)
    ((div_le_one (by positivity)).mpr hu.le)
  have h' : 1/2 ≤ |ξ| / (2*B) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have ha : Real.pi / 2 * (|ξ| / (2*B)) = Real.pi * (1/(4*B)) * |ξ| := by ring
  rw [ha] at h
  have hh := h'.trans h
  rcases le_total 0 ξ with hx | hx
  · rw [abs_of_nonneg hx] at hh
    exact hh.trans (le_abs_self _)
  · rw [abs_of_nonpos hx,mul_neg,Real.sin_neg] at hh
    exact hh.trans (neg_le_abs _)

theorem shell_tent {B ξ : ℝ} (hb : 0 < B) (hl : B ≤ |ξ|) (hu : |ξ| < 2 * B) (r : ℝ) :
    tentTransform r ξ ≤ 4 * tentTransform (1/(4*B)) ξ := by
  have hx : ξ ≠ 0 := abs_pos.mp (hb.trans_le hl)
  have hs := shell_sin hb hl hu
  have hs' := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) hs
  rw [← sq,← sq,sq_abs] at hs'
  have hm : Real.sin (Real.pi*r*ξ)^2 ≤ 1 := by
    have h := mul_self_le_mul_self (abs_nonneg _) (Real.abs_sin_le_one (Real.pi*r*ξ))
    rwa [← sq,sq_abs,one_mul] at h
  rw [tentTransform,tentTransform,if_neg hx,if_neg hx,div_pow,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hs',hm]) (sq_nonneg _)

def band (B A : ℝ) := {ξ : ℝ | B ≤ |ξ| ∧ |ξ| < A}

theorem band_measurable (B A : ℝ) : MeasurableSet (band B A) :=
  (measurableSet_le measurable_const measurable_id.abs).inter
    (measurableSet_lt measurable_id.abs measurable_const)

private theorem shell_bound {K T : ℝ} (h : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    (∫ ξ, majorant T r ξ) ≤ K*r) {r B : ℝ} (hr : 0 ≤ r) (hb : 1 ≤ B) :
    (∫ ξ in band B (2*B), |signedDensity T r ξ|) ≤ (5/2*K)/B := by
  have hp : 0 < B := by linarith
  let d := 1/(4*B)
  have hd : 0 ≤ d := by unfold d; positivity
  have h1 : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hi := (majorant_integrable T hd).const_mul 10
  have hpt (ξ : ℝ) (hξ : ξ ∈ band B (2*B)) :
      |signedDensity T r ξ| ≤ 10 * majorant T d ξ := by
    have h0 := add_nonneg (periodogram_nonneg T ξ) zero_le_one
    have hu (v : ℝ) : majorant T v ξ ≤ 4 * majorant T d ξ := by
      rw [majorant,majorant,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (shell_tent hp hξ.1 hξ.2 v) h0
    linarith only [density_majorant T r ξ,hu r,hu (2*r)]
  have hle := setIntegral_mono_on (spectral_dilation_exact T hr).1.abs.integrableOn
    hi.integrableOn (band_measurable B (2*B)) hpt
  refine hle.trans ((setIntegral_le_integral hi (ae_of_all _ fun ξ =>
    mul_nonneg (by norm_num) (majorant_nonneg _ _ _))).trans ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h d hd h1) (by norm_num : (0:ℝ) ≤ 10)).trans ?_
  unfold d
  exact le_of_eq (by ring)

/-- Sum a geometric bound on successive two-sided frequency bands. -/
theorem sum_shells {f : ℝ → ℝ} (hf : Integrable f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ b : ℝ, 1 ≤ b → (∫ ξ in band b (2*b), f ξ) ≤ C / b)
    {B : ℝ} (hb : 1 ≤ B) :
    (∫ ξ in {x : ℝ | B ≤ |x|}, f ξ) ≤ 2*C/B := by
  have hp : 0 < B := by linarith
  let A := fun n : ℕ => (2:ℝ)^n * B
  have hm : Monotone A := fun m n hmn =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) hp.le
  have h0 : A 0 = B := by simp [A]
  have hle (n : ℕ) : B ≤ A n := by rw [← h0]; exact hm (Nat.zero_le n)
  have ha : Tendsto A atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hp
  have hu : (⋃ n, band B (A n)) = {x : ℝ | B ≤ |x|} := by
    ext x
    simp only [band,mem_iUnion,mem_ofPred_eq]
    exact ⟨fun ⟨_,hh,_⟩ => hh,fun hh => ((ha.eventually (eventually_gt_atTop |x|)).exists).imp
      (fun _ hx => ⟨hh,hx⟩)⟩
  have hs : Monotone (fun n => band B (A n)) :=
    fun m n hmn x hx => ⟨hx.1,hx.2.trans_le (hm hmn)⟩
  have ht := tendsto_setIntegral_of_monotone (fun n => band_measurable B (A n))
    hs hf.integrableOn
  rw [hu] at ht
  have hd (n : ℕ) : (∫ ξ in band B (A n), f ξ) + 2*C/(A n) ≤ 2*C/B := by
    induction n with
    | zero =>
      rw [h0,show band B B = ∅ by ext x; simp [band]]
      simp
    | succ n ih =>
      have hne : A (n+1) = 2*A n := by unfold A; rw [pow_succ]; ring
      have he : band B (2*A n) = band B (A n) ∪ band (A n) (2*A n) := by
        ext x
        simp only [band,mem_ofPred_eq,mem_union]
        have hb' := hle n
        constructor
        · intro hx
          rcases lt_or_ge |x| (A n) with h'|h'
          · exact Or.inl ⟨hx.1,h'⟩
          · exact Or.inr ⟨h',hx.2⟩
        · rintro (⟨hx,hy⟩|⟨hx,hy⟩)
          · exact ⟨hx,by linarith⟩
          · exact ⟨hb'.trans hx,hy⟩
      have dis : Disjoint (band B (A n)) (band (A n) (2*A n)) :=
        disjoint_left.mpr fun _ hx hy => (not_lt.mpr hy.1) hx.2
      rw [hne,he,setIntegral_union dis (band_measurable _ _) hf.integrableOn hf.integrableOn,
        show 2*C/(2*A n) = C/(A n) by ring]
      rw [mul_div_assoc 2 C (A n)] at ih
      linarith only [ih,h (A n) (hb.trans (hle n))]
  exact le_of_tendsto ht (Eventually.of_forall fun n =>
    (le_add_of_nonneg_right (div_nonneg (by positivity) (hp.le.trans (hle n)))).trans (hd n))

theorem spectral_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ B : ℝ, 1 ≤ B →
      (∫ ξ in {x : ℝ | B ≤ |x|}, |signedDensity T r ξ|) ≤ K/B := by
  obtain ⟨K,hK,h⟩ := small_majorant
  refine ⟨2*(5/2*K),by positivity,?_⟩
  filter_upwards [h] with T ht
  intro r hr B hb
  exact sum_shells (spectral_dilation_exact T hr).1.abs (by positivity)
    (fun _ h' => shell_bound ht hr h') hb

def truncated (T r B : ℝ) := ∫ ξ in {x : ℝ | |x| < B}, signedDensity T r ξ

theorem truncation_error :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ B : ℝ, 1 ≤ B →
      |spectralDilation T r - truncated T r B| ≤ K/B := by
  obtain ⟨K,hK,h⟩ := spectral_tail
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T ht
  intro r hr B hb
  have hi := (spectral_dilation_exact T hr).1
  have he := integral_add_compl (μ:=volume) (s:={x : ℝ | |x| < B})
    (measurableSet_lt measurable_id.abs measurable_const) hi
  rw [show {x : ℝ | |x| < B}ᶜ = {x : ℝ | B ≤ |x|} by ext; simp] at he
  rw [truncated,spectralDilation,← he,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact ht r hr B hb

/-- Only cofinally many fixed cutoffs per tolerance are needed. -/
def BandUpper : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, ∃ B : ℝ, A ≤ B ∧
    ∀ᶠ T : ℝ in atTop, truncated T r B ≤ ε

theorem dyadicGUE2_iff_bandUpper : DyadicGUE2 ↔ BandUpper := by
  rw [dyadicGUE2_iff_spectralUpper]
  obtain ⟨K,hK,ht⟩ := truncation_error
  have hcut : Tendsto (fun B : ℝ => K / B) atTop (𝓝 0) := tendsto_id.const_div_atTop K
  constructor
  · intro h r hr ε he A
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    obtain ⟨B,ha,hb,hc⟩ := ((eventually_ge_atTop A).and
      ((eventually_ge_atTop (1:ℝ)).and
        (hcut.eventually_lt_const (half_pos he)))).exists
    refine ⟨B,ha,?_⟩
    filter_upwards [h r hr _ (half_pos he),ht] with T hs hu
    change K / B < ε/2 at hc
    linarith only [hs,hc,(abs_le.mp (hu r hp.le B hb)).1]
  · intro h r hr ε he
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    obtain ⟨A,ha⟩ := eventually_atTop.1
      ((eventually_ge_atTop (1:ℝ)).and
        (hcut.eventually_lt_const (half_pos he)))
    obtain ⟨B,hb,hc⟩ := h r hr _ (half_pos he) A
    have hs : K / B < ε/2 := (ha B hb).2
    filter_upwards [hc,ht] with T hv hu
    linarith only [hv,hs,(abs_le.mp (hu r hp.le B (ha B hb).1)).2]

end RiemannResearch.Analysis.ExactDyadicUnfolding
