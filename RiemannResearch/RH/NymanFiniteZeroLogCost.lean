import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import RiemannResearch.Analysis.NymanEndpointGram
import RiemannResearch.RH.NymanLocalizedTrialTests
import RiemannResearch.RH.NymanProjectionTrialCost
import RiemannResearch.RH.NymanWindowGram

/-!
# The logarithmic coefficient budget above the optimal Nyman residual

The finite set of zeros and their multiplicities are fixed before the trial
sequence. The lower limit is expressed by eventual strict lower thresholds.
This includes sequences with infinite lower limit. The arithmetic identification
of the optimal residual with zero is a separate question.
-/
noncomputable section
open Filter Set MeasureTheory Polynomial
open scoped Topology ComplexConjugate
universe u
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman RiemannResearch.Analysis.EndpointGram

def finiteZeroCost (D : Finset ℂ) : ℝ :=
  product^2 / 2 * ∑ ρ ∈ D, (Zeta23.zeroMult ρ : ℝ)^2 / ‖ρ‖^2

private theorem cutoff_energy (χ : ContDiffBump (0 : ℝ)) (hχ : χ.rOut = 1)
    (p : ℝ[X]) (b : ℂ) :
    (∫ t, ‖conj b * ((χ t * p.eval t : ℝ) : ℂ)‖^2 ∂halfLineMeasure) ≤
      ‖b‖^2 * ∫ t in (0:ℝ)..1, (p.eval t)^2 := by
  have hpC := p.continuous
  have hχC := χ.continuous
  let f := fun t : ℝ => ‖conj b * ((χ t * p.eval t : ℝ) : ℂ)‖^2
  have ha : f =ᵐ[halfLineMeasure] (Ioc (0:ℝ) 1).indicator f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (0 : ℝ) < t at ht
    by_cases h : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,h⟩)]
    · have hz : χ t = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq, hχ, abs_of_pos ht] using (lt_of_not_ge h).le)
      simp [f, hz, not_le.mp h]
  change (∫ t, f t ∂halfLineMeasure) ≤ _
  rw [integral_congr_ae ha, integral_indicator measurableSet_Ioc, halfLineMeasure,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
    intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  apply setIntegral_mono_on
  · exact (show Continuous f by dsimp [f]; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (show Continuous (fun t : ℝ => ‖b‖^2 * (p.eval t)^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact measurableSet_Ioc
  · intro t _
    simp only [f, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow]
    have h := pow_le_pow_left₀ (χ.nonneg (x:=t)) (χ.le_one (x:=t)) 2
    simp only [one_pow] at h
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg (p.eval t)) h) (sq_nonneg ‖b‖)

private theorem analytic_multiplicity_le (ρ : ℂ) :
    (Zeta23.zeroMult ρ : ℕ∞) ≤ analyticOrderAt riemannZeta ρ := by
  change ((analyticOrderAt riemannZeta ρ).toNat : ℕ∞) ≤ _
  cases h : analyticOrderAt riemannZeta ρ using ENat.recTopCoe <;> simp

/-- For every fixed finite set of distinct line zeros of positive analytic order,
every strict lower threshold holds eventually as the coefficient mass grows. -/
theorem finite_zero_log_cost {ι : ℕ → Type*} (x : (n : ℕ) → CostTrial (ι n))
    (hM : Tendsto (fun n => (x n).mass) atTop atTop) (D : Finset ℂ)
    (hline : ∀ ρ ∈ D, ρ.re = 1/2) (hzero : ∀ ρ ∈ D, 0 < Zeta23.zeroMult ρ)
    {c : ℝ} (hc : c < finiteZeroCost D) :
    ∀ᶠ n in atTop, c < Real.log (x n).mass * (x n).excess := by
  classical
  by_cases hc0 : c < 0
  · exact .of_forall fun n => hc0.trans_le (mul_nonneg (Real.log_nonneg (x n).one_le_mass)
      (sq_nonneg _))
  have hc' : 0 ≤ c := le_of_not_gt hc0
  let m := fun r : D => Zeta23.zeroMult r.val
  let γ := fun r : D => r.val.im
  have hγ : Function.Injective γ := by
    intro i j hij
    exact Subtype.ext (Complex.ext ((hline _ i.property).trans (hline _ j.property).symm) hij)
  choose b hb hboundary using fun r : D => projected_boundary_tests r.val (hline _ r.property)
  let S : ℝ := ∑ r : D, ‖b r‖^2 * (m r : ℝ)^2
  have hS : S = 2 * finiteZeroCost D := by
    let f := fun ρ : ℂ => (Zeta23.zeroMult ρ : ℝ)^2 / ‖ρ‖^2
    calc
      S = ∑ r : D, product^2 * f r.val := by
        apply Finset.sum_congr rfl
        intro r _
        simp only [hb, m, f, div_pow]
        ring
      _ = product^2 * ∑ r ∈ D, f r := by rw [← Finset.mul_sum, Finset.sum_coe_sort D f]
      _ = 2 * finiteZeroCost D := by dsimp [f, finiteZeroCost]; ring
  have hSp : 0 < S := by linarith
  obtain ⟨a, ha, ha1⟩ := exists_between (show 2*c/S < 1 by
    rw [div_lt_one hSp]; linarith)
  have ha0 : 0 < a := (div_nonneg (by positivity) hSp.le).trans_lt ha
  let χ : ContDiffBump (0:ℝ) := ⟨a, 1, ha0, ha1⟩
  let W := fun n => logCutoff (x n).mass / a
  have hW : Tendsto W atTop atTop := (tendsto_logCutoff hM).atTop_div_const ha0
  let q := fun r : D => test (m r)
  let w := fun (r : D) (t : ℝ) => ((χ t * (q r).eval t : ℝ) : ℂ)
  let v := fun (r : D) (t : ℝ) => conj (b r) * w r t
  have hw r : ContDiff ℝ (↑(⊤ : ℕ∞)) (w r) := by
    have smooth (P : ℝ[X]) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => P.eval t) := by
      first
      | simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) (↑(⊤ : ℕ∞))
      | induction P using Polynomial.induction_on' with
        | add P Q hP hQ => simpa only [Polynomial.eval_add] using hP.add hQ
        | monomial k a => simp only [Polynomial.eval_monomial]; fun_prop
    exact Complex.ofRealCLM.contDiff.comp (χ.contDiff.mul (smooth (q r)))
  have hs r : HasCompactSupport (w r) := (χ.hasCompactSupport.mul_right).comp_left Complex.ofReal_zero
  have hv r : Continuous (v r) := continuous_const.mul (hw r).continuous
  have hvs r : HasCompactSupport (v r) := (hs r).mul_left
  let e := fun n => logIsometry (closedSpace.starProjection unitVector - (x n).vector)
  let score := fun n => ∑ r, windowPair (e n) (γ r) (W n) (v r)
  have ht r : Tendsto (fun n => windowPair (e n) (γ r) (W n) (v r))
      atTop (𝓝 ((‖b r‖^2 * (m r:ℝ)^2 : ℝ):ℂ)) := by
    have H := hboundary r (w r) (hw r) (hs r) W hW
    have T := localized_trial_tendsto x hM (hline _ r.property) (analytic_multiplicity_le r.val)
      (q r) (test_degree (hzero _ r.property)) χ rfl
    have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le])
    have htarget : conj (b r) * (w r 0 * b r - 0) = ((‖b r‖^2 * (m r:ℝ)^2 : ℝ) : ℂ) := by
      simp only [w, q, test_endpoint, hχ0, one_mul, sub_zero, Complex.ofReal_mul, Complex.ofReal_one]
      rw [mul_left_comm, mul_comm (conj (b r)) (b r), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      ring
    rw [← htarget]
    apply ((H.sub T).const_mul (conj (b r))).congr'
    filter_upwards [hW.eventually_gt_atTop 0] with n hn
    simp only [e, map_sub, logIsometry_apply, v, windowPair_const_mul,
      windowPair_sub _ _ _ hn.ne' (hw r).continuous (hs r)]
    rfl
  have hscore : Tendsto score atTop (𝓝 (S:ℂ)) := by
    simpa [score, S] using tendsto_finsetSum Finset.univ (fun r _ => ht r)
  let G := fun n => ∫ t, ‖windowSynthesis γ v (W n) t‖^2 ∂halfLineMeasure
  let G₀ := ∑ r, ∫ t, ‖v r t‖^2 ∂halfLineMeasure
  have hG : Tendsto G atTop (𝓝 G₀) := finite_window_gram γ hγ v hv hvs hW
  have hG₀ : G₀ ≤ S := by
    apply Finset.sum_le_sum
    intro r _
    simpa only [v,w,q,test_energy] using cutoff_energy χ rfl (q r) (b r)
  have hratio : Tendsto (fun n => W n / Real.log (x n).mass) atTop (𝓝 (2/a)) := by
    simpa only [W, Function.comp_apply, div_right_comm _ a] using (logCutoff_div_log.comp hM).div_const a
  have hsmall : (2/a) * G₀ * c < S^2 := by
    have hca : 2*c/a < S := by
      rw [div_lt_iff₀ ha0]
      simpa only [mul_comm S a] using (div_lt_iff₀ hSp).mp ha
    calc
      _ ≤ (2/a) * S * c := by gcongr
      _ = (2*c/a)*S := by ring
      _ < S^2 := by simpa [sq] using mul_lt_mul_of_pos_right hca hSp
  have hscore' : Tendsto (fun n => ‖score n‖^2) atTop (𝓝 (S^2)) := by
    simpa [abs_of_pos hSp] using hscore.norm.pow 2
  filter_upwards [(((hratio.mul hG).mul_const c).eventually_lt hscore' hsmall),
    hW.eventually_gt_atTop 0, hM.eventually_gt_atTop 1] with n hn hw' hm'
  have hbnd := window_analysis_bound γ v hv hvs (e n) hw'
  have he : ‖e n‖^2 = (x n).excess :=
    congrArg (fun t : ℝ => t^2) (logIsometry.norm_map _)
  change ‖score n‖^2 ≤ W n * G n * ‖e n‖^2 at hbnd
  rw [he] at hbnd
  have hg : 0 ≤ G n := integral_nonneg (fun _ => sq_nonneg _)
  have hl := Real.log_pos hm'
  by_contra! h
  apply (not_le_of_gt hn)
  calc
    ‖score n‖^2 ≤ W n * G n * (x n).excess := hbnd
    _ = W n / Real.log (x n).mass * G n * (Real.log (x n).mass * (x n).excess) := by
      field_simp [hl.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg (div_nonneg hw'.le hl.le) hg)

/-- The literal extended-real lower limit, including divergent sequences. -/
theorem finite_zero_liminf_cost {ι : ℕ → Type*} (x : (n : ℕ) → CostTrial (ι n))
    (hM : Tendsto (fun n => (x n).mass) atTop atTop) (D : Finset ℂ)
    (hline : ∀ ρ ∈ D, ρ.re = 1 / 2) (hzero : ∀ ρ ∈ D, 0 < Zeta23.zeroMult ρ) :
    (finiteZeroCost D : EReal) ≤
      liminf (fun n => ((Real.log (x n).mass * (x n).excess : ℝ) : EReal)) atTop := by
  by_contra! h
  obtain ⟨c, hl, hc⟩ := EReal.exists_between_coe_real h
  have he := finite_zero_log_cost x hM D hline hzero (EReal.coe_lt_coe_iff.mp hc)
  apply hl.not_ge
  rw [Filter.liminf_eq]
  exact le_sSup (he.mono fun n hn => EReal.coe_le_coe hn.le)

/-- Specialization to the certified first positive ordinate with its actual
order one, on the same trial sequence. -/
theorem first_simple_zero_log_cost :
    ∃ ρ : ℂ, RiemannResearch.Analysis.ActualZeroOrdinate.cutoff 15 = {ρ} ∧
      62/5 < ρ.im ∧ ρ.im ≤ 15 ∧ ρ.re = 1/2 ∧ Zeta23.zeroMult ρ = 1 ∧
      ∀ {ι : ℕ → Type u} (x : (n : ℕ) → CostTrial (ι n)),
      Tendsto (fun n => (x n).mass) atTop atTop →
      ∀ c < product^2/(2*‖ρ‖^2), ∀ᶠ n in atTop, c < Real.log (x n).mass * (x n).excess := by
  obtain ⟨ρ,hcut,hmin,hmax,hr,hm⟩ :=
    RiemannResearch.Analysis.XiFirstOrdinateCertificate.unique_first_ordinate
  refine ⟨ρ,hcut,hmin,hmax,hr,hm,?_⟩
  intro ι x hM c hc
  apply finite_zero_log_cost x hM {ρ} (by simpa using hr) (by simp [hm])
  simpa [finiteZeroCost, hm, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hc

/-- Exponential budgets for optimizing sequences, above the true optimum. -/
theorem optimizing_exponential_budget {ι : ℕ → Type*} (x : (n : ℕ) → CostTrial (ι n))
    (he : Tendsto (fun n => (x n).excess) atTop (𝓝 0)) (D : Finset ℂ)
    (hline : ∀ ρ ∈ D, ρ.re = 1/2) (hzero : ∀ ρ ∈ D, 0 < Zeta23.zeroMult ρ)
    {c : ℝ} (hc0 : 0 < c) (hc : c < finiteZeroCost D) :
    ∀ᶠ n in atTop, 0 < (x n).excess ∧ Real.exp (c / (x n).excess) ≤ (x n).mass := by
  have ht : Tendsto (fun n => ‖unitVector - (x n).vector‖^2) atTop (𝓝 (1-productSq)) := by
    have hi (n) : (x n).vector ∈ closedSpace := closedSpace.sum_mem (fun i hi =>
      closedSpace.smul_mem _ (generator_mem_closedSpace ((x n).legal i hi)))
    have h := (tendsto_const_nhds (x := 1-productSq)).add he
    simp only [add_zero] at h
    exact h.congr' (.of_forall fun n => (trial_excess_identity (hi n)).symm)
  have hA := coefficient_mass_tendsto_atTop (fun n => (x n).support) (fun n => (x n).coeff)
    (fun n => (x n).param) (fun n => (x n).legal) ht
  have hM : Tendsto (fun n => (x n).mass) atTop atTop := tendsto_atTop_add_const_left _ _ hA
  exact eventually_exp_budget hc0 (.of_forall fun n => zero_lt_one.trans_le (x n).one_le_mass)
    (.of_forall fun n => sq_nonneg _) (finite_zero_log_cost x hM D hline hzero hc)

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.finite_zero_log_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finite_zero_log_cost

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.finite_zero_liminf_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finite_zero_liminf_cost

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.first_simple_zero_log_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_simple_zero_log_cost

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.optimizing_exponential_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimizing_exponential_budget

end RiemannResearch.RH.Burnol.Volterra.NymanRange
