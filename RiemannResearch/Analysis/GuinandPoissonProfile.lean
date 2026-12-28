import RiemannResearch.Analysis.OrdinateBandResolvent
import RiemannResearch.Analysis.JacobiResolventStability
import RiemannResearch.Analysis.OrdinateConsecutive
import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.RH.CauchyFourierTransform
import RiemannResearch.RH.WeilExplicitFormula.Poisson.PaperFT
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Poisson representation of the Guinand profile

Source: user's band-only tridiagonal question. Multiply the compactly
supported test by exp(η|u|) before taking its Fourier transform to cancel
the Cauchy multiplier exactly. This avoids a cut on rounded eigenvalues.
-/
noncomputable section
open Filter MeasureTheory Zeta23 ProbabilityTheory
open scoped NNReal ENNReal ContDiff
namespace RiemannResearch.Analysis.OrdinateJacobi
open PrimorialProjection

def boost (f : ℝ → ℂ) (η u : ℝ) :=
  f u * Complex.exp ((η : ℂ) * (|u| : ℝ))

def profile (f : ℝ → ℂ) (η x : ℝ) :=
  (paperFT (boost f η) x).re * Real.pi⁻¹

private theorem cauchy_phase (t : ℝ) (δ : ℝ≥0) (hδ : δ ≠ 0) (u : ℝ) :
    (∫ x : ℝ, (cauchyPDFReal t δ x : ℂ) * Complex.exp (Complex.I * x * u)) =
      Complex.exp (-((δ : ℝ) : ℂ) * (|u| : ℝ) + Complex.I * t * u) := by
  have h := RiemannResearch.RH.Pareto.SpectralObstruction.cauchyMeasure_integral_exp_neg_mul
    t δ hδ (-u)
  rw [cauchyMeasure_of_scale_ne_zero t hδ,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF t δ)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  have hp (x : ℝ) : (cauchyPDF t δ x).toReal = cauchyPDFReal t δ x :=
    ENNReal.toReal_ofReal (cauchyPDF_pos t hδ x).le
  simp only [hp, Complex.real_smul, abs_neg, Complex.ofReal_neg, mul_neg, neg_mul,
    neg_neg, sub_neg_eq_add, mul_comm Complex.I] at h ⊢
  exact h

private theorem average (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (t : ℝ) (δ : ℝ≥0) (hδ : δ ≠ 0) :
    let v := fun x : ℝ => (cauchyPDFReal t δ x : ℂ) * paperFT (boost f δ) x
    Integrable v ∧ (∫ x, v x) = paperFT f t := by
  intro v
  let B := boost f δ
  have hB : Continuous B := by unfold B boost; fun_prop
  have hBc : HasCompactSupport B := hc.mul_right
  let G := fun x u : ℝ => (cauchyPDFReal t δ x : ℂ) *
    (B u * Complex.exp (Complex.I * x * u))
  have hpdf : Integrable (cauchyPDFReal t δ) := integrable_cauchyPDFReal t
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2) (volume.prod volume) := by
    have hh : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by
      have hp : Continuous (cauchyPDFReal t δ) := by
        unfold cauchyPDFReal
        have hd : 0 < (δ : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hδ)
        fun_prop (disch := intros; positivity)
      unfold G
      fun_prop
    exact hh.aestronglyMeasurable
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hiB : Integrable B (volume : Measure ℝ) := hB.integrable_of_hasCompactSupport hBc
    have hi := hpdf.norm.mul_prod hiB.norm
    refine hi.mono' hm (Eventually.of_forall fun p => ?_)
    change ‖G p.1 p.2‖ ≤ ‖cauchyPDFReal t δ p.1‖ * ‖B p.2‖
    simp [G,Complex.norm_exp]
  have hv : (fun x => ∫ u, G x u) = v := by
    funext x
    unfold G
    rw [integral_const_mul]
    rfl
  have hs := integral_integral_swap hint
  change (∫ x, ∫ u, G x u) = ∫ u, ∫ x, G x u at hs
  rw [hv] at hs
  refine ⟨?_, hs.trans ?_⟩
  · rw [← hv]
    exact hint.integral_prod_left
  rw [paperFT_def]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [G,mul_left_comm _ (B u)]
  rw [integral_const_mul,cauchy_phase t δ hδ]
  unfold B boost
  rw [mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem profile_atom (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (t : ℝ) {η : ℝ} (hη : 0 < η) :
    let w := fun x => profile f η x * ((pole x η - t)⁻¹).im
    Integrable w ∧ (∫ x, w x) = (paperFT f t).re := by
  intro w
  let δ : ℝ≥0 := ⟨η,hη.le⟩
  have hδ : δ ≠ 0 := ne_of_gt (show 0 < δ from hη)
  obtain ⟨hi,he⟩ := average f hf hc t δ hδ
  have hw : w = fun x => ((cauchyPDFReal t δ x : ℂ) * paperFT (boost f δ) x).re := by
    funext x
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change profile f η x * ((pole x η - t)⁻¹).im =
      Real.pi⁻¹ * η * ((x - t)^2 + η^2)⁻¹ * (paperFT (boost f η) x).re
    simp only [profile,pole,Complex.inv_im,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,neg_neg,div_eq_mul_inv]
    ring
  rw [hw]
  refine ⟨hi.re, ?_⟩
  exact (Complex.reCLM.integral_comp_comm hi).trans (congrArg Complex.re he)

def window (X n : ℕ) := LocalizedTwins.test (fun u => (bump u : ℂ))
  (LocalizedTwins.width X) (3 * LocalizedTwins.height X / 2) n

theorem window_props {X n : ℕ} (hx : 16 ≤ X) (hl : X < n) (hu : n ≤ 2 * X + 2) :
    Continuous (window X n) ∧ HasCompactSupport (window X n) := by
  let φ := fun u => (bump u : ℂ)
  have hf : ContDiff ℝ 2 φ := Complex.ofRealCLM.contDiff.comp bump.contDiff
  have hs : ∀ u, φ u ≠ 0 → |u| ≤ 1 := by
    intro u h
    by_contra! hn
    have hz := bump.zero_of_le_dist (x := u) (by rw [Real.dist_eq,sub_zero]; exact hn.le)
    exact h (by simp [φ,hz])
  have hb (u : ℝ) : ‖φ u‖ ≤ 1 := by
    simpa [φ,abs_of_nonneg bump.nonneg] using bump.le_one (x := u)
  have h0 : φ 0 = 1 := by
    have h := bump.one_of_mem_closedBall (x := 0)
      (Metric.mem_closedBall_self bump.rIn_pos.le)
    simp [φ,h]
  obtain ⟨ha,hc,_⟩ := LocalizedTwins.test_props hf hs hb h0 hx hl hu
    (3 * LocalizedTwins.height X / 2)
  exact ⟨ha.continuous,hc⟩

theorem window_ft {X n : ℕ} (hx : 16 ≤ X) (hl : X < n) (t : ℝ) :
    (paperFT (window X n) t).re = freeWave X n t := by
  have hx' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hw : 0 < LocalizedTwins.width X := by unfold LocalizedTwins.width; positivity
  have hg : gammaOf (criticalPoint t) = (t : ℂ) := by
    unfold gammaOf
    rw [div_eq_iff Complex.I_ne_zero]
    apply Complex.ext <;> norm_num [criticalPoint]
  have h := LocalizedTwins.test_ft (fun u => (bump u : ℂ)) hw
    (3 * LocalizedTwins.height X / 2) hn (criticalPoint t)
  rw [hg] at h
  unfold window freeWave LocalizedTwins.kernel
  rw [h]
  push_cast
  rfl

run_cmd do
  for decl in [``profile_atom,
      ``window_props,
      ``window_ft] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.OrdinateJacobi
end
