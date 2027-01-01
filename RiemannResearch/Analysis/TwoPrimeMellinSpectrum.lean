import RiemannResearch.Analysis.GaussianLaplaceBridge
import RiemannResearch.Analysis.TwoPrimeTraceGram
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

import RiemannResearch.Analysis.TwoPrimeTrace
import RiemannResearch.RH.WeilExplicitFormula.Defs
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect

/-!
# Mellin rigidity for locally finite spectra in the open strip

This is the common analytic argument behind the zeta and Dirichlet tests.
The initial integral exchange follows GaussianLaplaceBridge. The meromorphic
identity argument comes from TwoPrimeZetaMellin and ChebyshevEnergyCriterion.
Only open-strip membership, the reflection and local finiteness data of
ZeroConfig and absolute summability of reciprocal pairs are used.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TwoPrimeTraceGram

structure MellinSpectrum extends ZeroConfig where
  interior : ∀ r : carrier, 0 < (r : ℂ).re ∧ (r : ℂ).re < 1
  summable : Summable (fun r : carrier => (mult r : ℂ) / ((r : ℂ) * (1 - (r : ℂ))))

namespace MellinSpectrum

variable (X : MellinSpectrum)

def observation : ℝ → ℂ := wave (fun r : X.carrier => (r : ℂ)) (fun r => X.mult r)

theorem continuous_observation : Continuous X.observation :=
  continuous_wave (z := fun r : X.carrier => (r : ℂ)) (m := fun r => X.mult r)
    X.summable X.interior

/-- The coefficient of one zero, counted with its analytic multiplicity. -/
def residueWeight (r : X.carrier) : ℂ :=
  (X.mult (r : ℂ) : ℂ) / ((r : ℂ) * (1 - (r : ℂ)))

/-- Meromorphic representative. Values at poles play no role in the germ statements. -/
def resolvent (s : ℂ) : ℂ :=
  ∑' r : X.carrier, X.residueWeight r / (s - (r : ℂ))

private theorem weight_summable : Summable X.residueWeight := X.summable

/-- Local finiteness holds even around 1 and points outside the open strip. -/
private theorem separation (p : ℂ) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : X.carrier, (r : ℂ) ≠ p → d ≤ dist (r : ℂ) p := by
  let S := X.carrier ∩ {w | p.im - 1 < w.im ∧ w.im ≤ p.im + 1}
  have hf : (S \ {p}).Finite :=
    (X.finite_window (p.im - 1) (p.im + 1)).subset sdiff_subset
  have h : ∀ᶠ w : ℂ in 𝓝 p, w ∈ X.carrier → w = p := by
    filter_upwards [hf.isClosed.isOpen_compl.mem_nhds (show p ∈ (S \ {p})ᶜ by simp),
      Complex.continuous_im.continuousAt.eventually
        (Ioo_mem_nhds (show p.im - 1 < p.im by linarith)
          (show p.im < p.im + 1 by linarith))] with w hw hi hz
    by_contra hn
    exact hw ⟨⟨hz, hi.1, hi.2.le⟩, hn⟩
  obtain ⟨d, hd, he⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨d, hd, fun r hr => le_of_not_gt (fun hlt => hr (he hlt r.property))⟩

open Classical in
private def restTerm (p : ℂ) (r : X.carrier) (w : ℂ) : ℂ :=
  if (r : ℂ) = p then 0 else X.residueWeight r / (w - (r : ℂ))

private def rest (p w : ℂ) := ∑' r, X.restTerm p r w

/-- After removing the possible central term the remaining series converges normally
on a disk. The same bound supplies summability for the exact splitting. -/
private theorem rest_regular (p : ℂ) :
    AnalyticAt ℂ (X.rest p) p ∧ ∀ᶠ w in 𝓝 p, Summable (fun r => X.restTerm p r w) := by
  obtain ⟨d, hd, hsep⟩ := X.separation p
  let U := Metric.ball p (d / 2)
  have hopen : IsOpen U := Metric.isOpen_ball
  have hp : p ∈ U := Metric.mem_ball_self (by linarith)
  have hden (r : X.carrier) (hr : (r : ℂ) ≠ p) (w : ℂ) (hw : w ∈ U) :
      d / 2 ≤ ‖w - (r : ℂ)‖ := by
    rw [← dist_eq_norm, dist_comm]
    have hw' : dist w p < d / 2 := hw
    linarith [hsep r hr, dist_triangle (r : ℂ) w p]
  have hdif (r : X.carrier) : DifferentiableOn ℂ (X.restTerm p r) U := by
    intro w hw
    unfold restTerm
    by_cases hr : (r : ℂ) = p
    · simp only [hr, if_true]
      exact differentiableWithinAt_const _
    · have hn : w - (r : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hden r hr w hw))
      simp only [hr, if_false]
      have hu : DifferentiableAt ℂ (fun x : ℂ => x - (r : ℂ)) w := by fun_prop
      exact ((differentiableAt_const (X.residueWeight r)).div hu hn).differentiableWithinAt
  have hsum := X.weight_summable.norm.div_const (d / 2)
  have hb (r : X.carrier) (w : ℂ) (hw : w ∈ U) :
      ‖X.restTerm p r w‖ ≤ ‖X.residueWeight r‖ / (d / 2) := by
    unfold restTerm
    split
    · rw [norm_zero]
      positivity
    next hr =>
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (hden r hr w hw)
  have hdisk : DifferentiableOn ℂ (X.rest p) U :=
    Complex.differentiableOn_tsum_of_summable_norm hsum hdif hopen hb
  refine ⟨hdisk.analyticOnNhd hopen p hp, ?_⟩
  filter_upwards [hopen.mem_nhds hp] with w hw
  exact hsum.of_norm_bounded (fun r => hb r w hw)

private theorem resolvent_split (r : X.carrier) :
    ∀ᶠ w in 𝓝 (r : ℂ), X.resolvent w =
      X.residueWeight r / (w - (r : ℂ)) + X.rest r w := by
  filter_upwards [(X.rest_regular r).2] with w hw
  classical
  have h := (hasSum_ite_eq r (X.residueWeight r / (w - (r : ℂ)))).add hw.hasSum
  unfold rest
  rw [← h.tsum_eq]
  unfold resolvent
  apply tsum_congr
  intro i
  split
  next hi =>
    subst i
    simp [restTerm]
  next hi =>
    have hne : (i : ℂ) ≠ (r : ℂ) := fun e => hi (Subtype.ext e)
    simp [restTerm, hne]

theorem resolvent_meromorphic (p : ℂ) : MeromorphicAt X.resolvent p := by
  by_cases hp : p ∈ X.carrier
  · let r : X.carrier := ⟨p, hp⟩
    have hm : MeromorphicAt (fun w => X.residueWeight r / (w - (r : ℂ)) + X.rest r w) p :=
      (analyticAt_const.meromorphicAt.div
        (analyticAt_id.sub analyticAt_const).meromorphicAt).add (X.rest_regular p).1.meromorphicAt
    exact hm.congr (EventuallyEq.symm ((X.resolvent_split r).filter_mono nhdsWithin_le_nhds))
  · have he : X.resolvent = X.rest p := by
      funext w
      unfold resolvent rest
      apply tsum_congr
      intro r
      have hn : (r : ℂ) ≠ p := fun e => hp (e ▸ r.property)
      simp [restTerm, hn]
    rw [he]
    exact (X.rest_regular p).1.meromorphicAt

/-- The punctured residue at every zero, with no location hypothesis. -/
theorem resolvent_residue (r : X.carrier) :
    Tendsto (fun w => (w - (r : ℂ)) * X.resolvent w) (𝓝[≠] (r : ℂ))
      (𝓝 (X.residueWeight r)) := by
  have hc : ContinuousAt (fun w => X.residueWeight r + (w - (r : ℂ)) * X.rest r w) (r : ℂ) :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (X.rest_regular r).1.continuousAt)
  have ht := hc.continuousWithinAt (s := ({(r : ℂ)} : Set ℂ)ᶜ) |>.tendsto
  simp only [sub_self, zero_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards [(X.resolvent_split r).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w he hn
  rw [he, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]

/-- One-sided Mellin integral in logarithmic coordinates. -/
def mellin (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, Complex.exp ((1 / 2 - s) * (t : ℂ)) * X.observation t

private def dampedTerm (s : ℂ) (r : X.carrier) (t : ℝ) : ℂ :=
  X.residueWeight r * Complex.exp (-(s - (r : ℂ)) * (t : ℂ))

private theorem damped_sum (s : ℂ) (t : ℝ) :
    Complex.exp ((1 / 2 - s) * (t : ℂ)) * X.observation t =
      ∑' r, X.dampedTerm s r t := by
  unfold observation wave
  rw [← tsum_mul_left]
  apply tsum_congr
  intro r
  unfold dampedTerm residueWeight coeff
  rw [mul_left_comm, ← Complex.exp_add]
  ring_nf

/-- Absolute integral of an individual term, with the actual horizontal displacement. -/
private theorem damped_integral_norm {s : ℂ} (hs : 1 < s.re) (r : X.carrier) :
    (∫ t : ℝ in Ioi 0, ‖X.dampedTerm s r t‖) = ‖X.residueWeight r‖ / (s - (r : ℂ)).re := by
  have h : 0 < (s - (r : ℂ)).re := by
    rw [Complex.sub_re]
    linarith [(X.interior r).2]
  simp only [dampedTerm, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [integral_const_mul, integral_exp_mul_Ioi (a := -(s - (r : ℂ)).re) (by linarith) 0]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, div_eq_mul_inv]

/-- In the initial half-plane Fubini identifies the integral with the very
same meromorphic function whose residues were computed above. -/
theorem mellin_initial {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp ((1 / 2 - s) * (t : ℂ)) * X.observation t) (Ioi 0) ∧
    X.mellin s = X.resolvent s := by
  have hfull : Function.support X.residueWeight = Set.univ := by
    apply Set.eq_univ_of_forall
    intro r
    change X.residueWeight r ≠ 0
    have h0 : (r : ℂ) ≠ 0 := by
      intro e
      simpa [e] using (X.interior r).1
    have h1 : 1 - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (by
      intro e
      simpa [← e] using (X.interior r).2)
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (X.one_le_mult _ r.property)))
      (mul_ne_zero h0 h1)
  let _ : Countable X.carrier :=
    Set.countable_univ_iff.mp (hfull ▸ X.weight_summable.countable_support)
  have hn (r : X.carrier) : (-(s - (r : ℂ))).re < 0 := by
    rw [Complex.neg_re, Complex.sub_re]
    linarith [(X.interior r).2]
  have hint (r : X.carrier) : IntegrableOn (X.dampedTerm s r) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (hn r) 0).const_mul _
  have habs : Summable (fun r : X.carrier => ∫ t : ℝ in Ioi 0, ‖X.dampedTerm s r t‖) := by
    apply Summable.of_nonneg_of_le
      (fun r => integral_nonneg (fun t => norm_nonneg _)) _
      (X.weight_summable.norm.div_const (s.re - 1))
    intro r
    rw [X.damped_integral_norm hs r, Complex.sub_re]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith [(X.interior r).2])
  unfold mellin
  simp only [X.damped_sum]
  refine ⟨GaussianLaplaceBridge.complex_tsum_integrable_of_summable_integral_norm
    (X.dampedTerm s) hint habs, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hint habs]
  unfold resolvent
  apply tsum_congr
  intro r
  unfold dampedTerm
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (hn r) 0]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div, div_eq_mul_inv]

/-- Exponential integrability at every small positive damping parameter suffices.
Reserve a second factor of the damping to absorb the time derivative. -/
theorem mellin_analytic_of_damping
    (hdamp : ∀ b : ℝ, 0 < b → b ≤ 1 →
      IntegrableOn (fun t : ℝ => Real.exp (-b * t) * ‖X.observation t‖) (Ioi 0)) :
    AnalyticOnNhd ℂ X.mellin {s : ℂ | 1 / 2 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  change 1 / 2 < s.re at hs
  let b := min ((s.re - 1 / 2) / 3) 1
  have hpos : 0 < b := lt_min (by linarith) zero_lt_one
  have hmax : b ≤ 1 := min_le_right _ _
  have hsm : b ≤ (s.re - 1 / 2) / 3 := min_le_left _ _
  let D := fun t : ℝ => Real.exp (-b * t) * ‖X.observation t‖
  have hD : IntegrableOn D (Ioi 0) := hdamp b hpos hmax
  let F := fun (w : ℂ) (t : ℝ) => Complex.exp ((1 / 2 - w) * (t : ℂ)) * X.observation t
  let F' := fun (w : ℂ) (t : ℝ) => -(t : ℂ) * F w t
  have hm (w : ℂ) : AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by
    have hc : Continuous (F w) :=
      (show Continuous (fun t : ℝ => Complex.exp ((1 / 2 - w) * (t : ℂ))) by fun_prop).mul
        X.continuous_observation
    exact hc.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) :=
    Complex.continuous_ofReal.neg.aestronglyMeasurable.mul (hm s)
  let U := {w : ℂ | 1 / 2 + 2 * b < w.re}
  have hsU : s ∈ U := by change 1 / 2 + 2 * b < s.re; linarith
  have hdom (w : ℂ) (hw : w ∈ U) (t : ℝ) (ht : 0 < t) :
      ‖F w t‖ ≤ Real.exp (-b * t) * D t := by
    change 1 / 2 + 2 * b < w.re at hw
    unfold F D
    rw [norm_mul, Complex.norm_exp, ← mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [← add_mul]
    simpa [Complex.mul_re] using
      (mul_le_mul_of_nonneg_right (show 1 / 2 - w.re ≤ -b + -b by linarith) ht.le)
  have hi : IntegrableOn (F s) (Ioi 0) := by
    refine hD.mono' (hm s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    exact (hdom s hsU t ht).trans (mul_le_of_le_one_left
      (show 0 ≤ D t by unfold D; positivity)
      (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := F) (F' := F') (s := U)
    (bound := fun t => b⁻¹ * D t)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsU)
    (Eventually.of_forall hm) hi hm' ?_ (hD.const_mul _) ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    change 0 < t at ht
    unfold F'
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (hdom w hw t ht) ht.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ D t by unfold D; positivity)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      le_inv_mul_iff₀ hpos]
    linarith [Real.add_one_le_exp (b * t)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    dsimp [F', F]
    simpa only [id_eq, one_mul, neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using
      ((((hasDerivAt_id w).const_sub (1 / 2 : ℂ)).mul_const (t : ℂ)).cexp.mul_const
        (X.observation t))

/-- A uniform bound on positive times gives each required integrable envelope. -/
theorem mellin_analytic {B : ℝ} (hb : ∀ t : ℝ, 0 < t → ‖X.observation t‖ ≤ B) :
    AnalyticOnNhd ℂ X.mellin {s : ℂ | 1 / 2 < s.re} := by
  apply X.mellin_analytic_of_damping
  intro b hbpos _
  have hm : Continuous (fun t : ℝ => Real.exp (-b * t) * ‖X.observation t‖) :=
    (show Continuous (fun t : ℝ => Real.exp (-b * t)) by fun_prop).mul X.continuous_observation.norm
  refine ((integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0).mul_const B).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le

/-- Continue equality of the Mellin transform and resolvent as punctured germs. -/
theorem resolvent_continuation_of_analytic (ha : AnalyticOnNhd ℂ X.mellin {s : ℂ | 1 / 2 < s.re})
    (p : ℂ) (hp : 1 / 2 < p.re) : X.mellin =ᶠ[𝓝[≠] p] X.resolvent := by
  let U := {w : ℂ | 1 / 2 < w.re}
  let D := fun w => X.mellin w - X.resolvent w
  have hm : MeromorphicOn D U := fun w hw =>
    (ha w hw).meromorphicAt.sub (X.resolvent_meromorphic w)
  have ht : meromorphicOrderAt D (2 : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hright : ∀ᶠ w : ℂ in 𝓝 (2 : ℂ), 1 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hright.filter_mono nhdsWithin_le_nhds] with w hw
    exact sub_eq_zero.mpr (X.mellin_initial hw).2
  have he : meromorphicOrderAt D p = ⊤ := by
    by_contra hn
    have hU : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    exact (hm.meromorphicOrderAt_ne_top_of_isPreconnected hU hp
      (show (2 : ℂ) ∈ U by norm_num [U]) hn) ht
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp he] with w hw
  exact sub_eq_zero.mp hw

/-- The uniform bound gives the same continuation. -/
theorem resolvent_continuation {B : ℝ} (hb : ∀ t : ℝ, 0 < t → ‖X.observation t‖ ≤ B)
    (p : ℂ) (hp : 1 / 2 < p.re) : X.mellin =ᶠ[𝓝[≠] p] X.resolvent :=
  X.resolvent_continuation_of_analytic (X.mellin_analytic hb) p hp

/-- The exact local extension hypothesis for the two-prime criterion. -/
theorem resolvent_extension {B : ℝ} (hb : ∀ t, ‖X.observation t‖ ≤ B)
    (p : ℂ) (hp : 1 / 2 < p.re) :
    ∃ F : ℂ → ℂ, ContinuousAt F p ∧ F =ᶠ[𝓝[≠] p] X.resolvent :=
  ⟨X.mellin, (X.mellin_analytic (fun t _ => hb t) p hp).continuousAt,
    X.resolvent_continuation (fun t _ => hb t) p hp⟩

/-- Any finite bound on the signed words forces the critical line.
There is no specified optimal constant in this direction. -/
theorem line_of_word_bound {B : ℝ} (h : ∀ w, ‖X.observation (word w)‖ ≤ B) :
    ∀ r : X.carrier, (r : ℂ).re = 1 / 2 :=
  line_of_mellin X.observation B X.continuous_observation
    (fun r : X.carrier => (r : ℂ)) (fun r => X.mult r) X.interior
    (fun r => X.one_le_mult _ r.property)
    (fun r => ⟨⟨Zeta23.reflect r, X.reflect_mem _ r.property⟩, Zeta23.reflect_re _⟩)
    X.resolvent (fun r _ => X.resolvent_residue r) X.resolvent_extension h

run_cmd do
  for decl in [``continuous_observation, ``resolvent_meromorphic, ``resolvent_residue,
      ``mellin_initial, ``mellin_analytic_of_damping, ``mellin_analytic,
      ``resolvent_continuation_of_analytic, ``resolvent_continuation, ``resolvent_extension,
      ``line_of_word_bound] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end MellinSpectrum
end RiemannResearch.Analysis.TwoPrimeTraceGram
