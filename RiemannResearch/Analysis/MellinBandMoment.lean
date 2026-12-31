import RiemannResearch.Analysis.MellinBandDefs
import RiemannResearch.Analysis.MellinBandSigned
import RiemannResearch.Analysis.MellinBandCopies
import RiemannResearch.Analysis.MellinSampleIndividual
import RiemannResearch.Analysis.MellinSampleHeightHole
import RiemannResearch.Analysis.MellinSampleTails
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.PrimeDirichletHighMoment
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded centered second moment for the signed microscopic statistic

At fixed dilation d ≥ 4 the band length L = log T / d permits a second
moment estimate on the entire dyadic interval. The square of the
deterministic error is bounded independently of d after taking T large.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PrimeMoment MellinSampleTails

private theorem phase_square {N X : ℕ} {p : Fin N → ℕ} {a : Fin N → ℂ}
    {T B : ℝ} (ht : 0 < T)
    (hp : ∀ j, Nat.Prime (p j)) (hi : Function.Injective p) (hx : ∀ j, p j ≤ X)
    (hlen : 52 * (X : ℝ) ≤ T) (hmass : (∑ j, ‖a j‖ ^ 2) ≤ B) :
    Integrable (fun t => ‖phaseSum p a t‖^2) (heightMeasure T) ∧
    (∫ t, ‖phaseSum p a t‖^2 ∂heightMeasure T) ≤ 2 * B := by
  let := heightMeasure_probability ht
  constructor
  · have hc : Continuous (fun t => ‖phaseSum p a t‖^2) := by
      unfold phaseSum dirichletPhase
      fun_prop
    apply (integrable_const ((∑ j, ‖a j‖)^2)).mono' hc.aestronglyMeasurable
    filter_upwards with t
    have hf : ‖phaseSum p a t‖ ≤ ∑ j, ‖a j‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, dirichletPhase, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one, le_refl]
    change ‖‖phaseSum p a t‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hf _
  · have hprime := integral_primeDirichlet_norm_pow_le_of_short_length p hp hi a 1 X hx
      T (2 * T) (by linarith) (by rw [pow_one]; linarith)
    simp only [show 2 * T-T = T by ring, Nat.factorial_one, Nat.cast_one,
      mul_one, pow_one] at hprime
    rw [expected_eq_intervalMean ht, div_le_iff₀ ht]
    exact hprime.trans (by linarith [mul_le_mul_of_nonneg_left hmass ht.le])

private theorem square_error {u B v d : ℝ} {w : ℂ} (hB : 1 ≤ B)
    (hlo : d ≤ v) (hhi : v ≤ d + 1)
    (h : |2 * u - v + w.re| ≤ 2 * B) :
    (u - d/2)^2 ≤ 9 * B^2 + ‖w‖^2 := by
  have hw := abs_le.mp (Complex.abs_re_le_norm w)
  have he := abs_le.mp h
  have hs : |2 * (u - d/2)| ≤ 3*B + ‖w‖ := by
    rw [abs_le]
    constructor <;> linarith [he.1,he.2,hw.1,hw.2]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hsq
  nlinarith [sq_nonneg (3*B - ‖w‖), sq_nonneg B, sq_nonneg ‖w‖]

private theorem bound_dyadic {T L d t B : ℝ} {w : ℂ}
    (ht : 1 < T) (hd : 4 ≤ d) (hL : d + 1 ≤ L) (he : d * L = Real.log T)
    (hb : 1 ≤ B) (hm : t ∈ Ioo T (2 * T))
    (h : |2 * statisticAt profile L t - Real.log t / L + w.re| ≤
      B * (1 + Real.log t / L ^ 2)) :
    (statisticAt profile L t - d/2)^2 ≤ 9 * B^2 + ‖w‖^2 := by
  have ht0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  have hlo : d ≤ Real.log t / L := by
    rw [le_div_iff₀ hL0, he]
    exact Real.log_le_log ht0 hm.1.le
  have hhi : Real.log t / L ≤ d + 1 := by
    have hlog := Real.log_le_log (ht0.trans hm.1) hm.2.le
    rw [Real.log_mul (by norm_num) ht0.ne'] at hlog
    rw [div_le_iff₀ hL0]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hsq : Real.log t / L ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity : 0 < L ^ 2), sq]
    exact (div_le_iff₀ hL0).mp (hhi.trans hL)
  apply square_error hb hlo hhi
  exact h.trans (by linarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ B)])

private theorem dyadic_short {T L d : ℝ}
    (ht : 1 < T) (hd : 4 ≤ d) (hL : 52 ≤ L) (he : d * L = Real.log T) :
    52 * (cutoff L : ℝ) ≤ T ∧ Real.exp L ≤ T := by
  have ht0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  have hx : (cutoff L : ℝ) ≤ Real.exp (3*L) := Nat.floor_le (Real.exp_pos _).le
  have h52 : 52 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  constructor
  · apply (mul_le_mul h52 hx (by positivity) (by positivity)).trans
    rw [← Real.exp_add, ← Real.le_log_iff_exp_le ht0]
    nlinarith
  · rw [← Real.le_log_iff_exp_le ht0]
    nlinarith

/-- One constant controls all dilations in the range indicated, before
taking the limit in the height parameter. -/
theorem signed_variance (rh : RiemannHypothesis) (he : TraceEstimate profile) :
    ∃ V : ℝ, ∀ d : ℝ, 4 ≤ d → ∀ T : ℝ, 1 < T → 52 ≤ Real.log T / d →
      d + 1 ≤ Real.log T / d →
      Integrable (fun t => (statisticAt profile (Real.log T / d) t - d/2)^2) (heightMeasure T) ∧
      (∫ t, (statisticAt profile (Real.log T / d) t - d/2)^2 ∂heightMeasure T) ≤ V := by
  obtain ⟨_,_,hs⟩ := signed_copies rh
  obtain ⟨B,hB,h⟩ := he
  refine ⟨9*B^2 + 2 * B,?_⟩
  intro d hd T ht hL hLd
  have hd0 : 0 < d := by linarith
  let L := Real.log T / d
  change 52 ≤ L at hL
  change d + 1 ≤ L at hLd
  have hc : d * L = Real.log T := mul_div_cancel₀ _ hd0.ne'
  have ht0 : 0 < T := by linarith
  let := heightMeasure_probability ht0
  have hmeas := (hs T d ht hd0).2
  obtain ⟨N,p,a,hp,hi,hx,hmass,he⟩ := h L (by linarith)
  obtain ⟨hlen,hexp⟩ := dyadic_short ht hd hL hc
  obtain ⟨hint,hmean⟩ := phase_square ht0 hp hi hx hlen hmass
  have hmem : ∀ᵐ t ∂heightMeasure T, t ∈ Ioo T (2 * T) := by
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  let f := fun t => (statisticAt profile L t - d/2)^2
  have hf : Measurable f := (hmeas.sub measurable_const).pow_const _
  have hh : ∀ᵐ t ∂heightMeasure T, f t ≤ 9*B^2 + ‖phaseSum p a t‖^2 := by
    filter_upwards [hmem] with t ht'
    exact bound_dyadic ht hd hLd hc hB ht' (he t (hexp.trans ht'.1.le))
  have hsint : Integrable (fun t => 9*B^2 + ‖phaseSum p a t‖^2) (heightMeasure T) :=
    (integrable_const _).add hint
  have hfi : Integrable f (heightMeasure T) := by
    apply hsint.mono' hf.aestronglyMeasurable
    filter_upwards [hh] with t ht'
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f t by unfold f; positivity)]
    exact ht'
  refine ⟨hfi,(integral_mono_ae hfi hsint hh).trans ?_⟩
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  exact add_le_add_right hmean _

theorem moment_of_trace (rh : RiemannHypothesis) (he : TraceEstimate profile) :
    CenteredMoment := by
  obtain ⟨g,hg,hs⟩ := signed_copies rh
  obtain ⟨V,hV⟩ := signed_variance rh he
  refine ⟨1/2,V,g,by norm_num,hg,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ)] with d hd
  have hd0 : 0 < d := by linarith
  have hlim : Tendsto (fun T : ℝ => Real.log T / d) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const hd0
  filter_upwards [eventually_gt_atTop (1:ℝ), hlim.eventually (eventually_ge_atTop 52),
    hlim.eventually (eventually_ge_atTop (d + 1))] with T ht hL hLd
  have heq := (hs T d ht hd0).1
  have hm : moment (unshifted T) (fun _ => 1) g (1/2) d =
      (fun t => (statisticAt profile (Real.log T / d) t - d/2)^2) := by
    funext t
    simp only [moment, heq, one_mul, show d * (1/2) = d/2 by ring]
  rw [hm]
  exact hV d hd T ht hL hLd

end RiemannResearch.Analysis.UnitProbe.MellinSampling
