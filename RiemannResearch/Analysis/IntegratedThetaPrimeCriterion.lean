import RiemannResearch.Analysis.IntegratedThetaPrimePowerCorrection
import RiemannResearch.Analysis.IntegratedThetaShortIntervalCount
import RiemannResearch.Analysis.IntegratedThetaWindowModulus
import RiemannResearch.Analysis.IntegratedThetaCutoff

/-!
# Ordinary-prime passage from three classical arithmetic inputs

Johnston's RH-conditional sign implication, an integrated explicit formula for
psi, and a short-interval prime count are the only analytic hypotheses of
the cofinal sign criterion below. The conditional exponent statement uses the
last two alone. No RH axiom or assumed existence of favorable rows is used.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.IntegratedThetaPrimePassage
open IntegratedThetaHeatTrace PrimePhasePassage.SharedArray

/-- A weak, uniformly bounded normalized remainder in the integrated
explicit formula, with precisely the actual integrated zero coefficients. -/
def IntegratedPsiFormula : Prop :=
  ∃ E : ℝ, ∀ x : ℝ, 2 ≤ x → |psiReward x - trace 0 (Real.log x)| ≤ E

theorem arithmetic_upper_from_formula (hf : IntegratedPsiFormula) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → reward x ≤ C*x^maximalDisplacement := by
  obtain ⟨E, hE⟩ := exists_uniform_reward_trace_error (trace 0) hf
  let S := ∑' ρ : IntegratedThetaHeatTrace.ActualZero, coeffRe ρ
  have hS : 0 ≤ S := tsum_nonneg fun ρ => (coeffRe_pos ρ).le
  refine ⟨max 0 E + 2*S, by linarith [le_max_left 0 E], ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hz := trace_zero_abs_le_displacement (Real.log_nonneg (show 1 ≤ x by linarith))
  rw [mul_comm maximalDisplacement, ← Real.rpow_def_of_pos hx0] at hz
  change |trace 0 (Real.log x)| ≤ S * (2 * x ^ maximalDisplacement) at hz
  have h1 := (abs_le.mp (hE x hx)).2
  have h2 := (le_abs_self (trace 0 (Real.log x))).trans hz
  have h3 := Real.one_le_rpow (show 1 ≤ x by linarith) maximalDisplacement_nonneg
  have h4 := mul_le_mul_of_nonneg_left h3 (le_max_left 0 E)
  rw [mul_one] at h4
  rw [add_mul]
  linarith [le_max_right 0 E]

/-- Spectral amplification, the half-Hölder bound and the arithmetic explicit
formula produce a uniform interval of positive ordinary-prime slopes near
every sufficiently large cutoff. -/
theorem reward_windows_from_formula (hf : IntegratedPsiFormula)
    (q : ℝ) (hq : 0 < q) (hqd : q < maximalDisplacement) :
    ∀ᶠ n : ℕ in atTop, ∃ x : ℝ, cutoff n^(9/10:ℝ) ≤ x ∧ x ≤ cutoff n ∧
      ∀ y : ℝ, x-x^(9/10:ℝ) ≤ y → y ≤ x → cutoff n ^ q ≤ reward y := by
  obtain ⟨E, hE⟩ := exists_uniform_reward_trace_error (trace 0) hf
  let D := maximalDisplacement
  let ell := max q (D-1/25)
  have hell : ell < D := max_lt hqd (by linarith)
  have hellq : q ≤ ell := le_max_left _ _
  have hellloss : D-1/25 ≤ ell := le_max_right _ _
  have hell0 : 0 < ell := hq.trans_le hellq
  let p := (ell+D)/2
  have hp : ell < p := by dsimp [p]; linarith
  have hpD : p < D := by dsimp [p]; linarith
  have hp0 := hell0.trans hp
  obtain ⟨ρ, hρ⟩ := exists_right_displacement hp0.le hpD
  let δ := displacement ρ
  have hδ : 0 < δ := hp0.trans hρ
  let η := min (1/40 : ℝ) ((δ-p)/(2*δ))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hρ) (by linarith))
  have hη40 : η ≤ 1/40 := min_le_left _ _
  have hη' : η < 1 := by linarith
  have htime : p < (1-η)*δ := by
    have hc := mul_le_mul_of_nonneg_right (min_le_right (1/40:ℝ) ((δ-p)/(2*δ))) hδ.le
    change η*δ ≤ (δ-p)/(2*δ)*δ at hc
    have he : (δ-p)/(2*δ)*δ = (δ-p)/2 := by field_simp [hδ.ne'] <;> ring
    rw [he] at hc
    nlinarith
  obtain ⟨U₀, hU₀⟩ := positive_below_every_cutoff ρ η p hη hη' hp0.le htime
  let B := max 0 E + 2*holderConstant + 1
  have hdom : ∀ᶠ n : ℕ in atTop, B ≤ cutoff n ^ (p-ell) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp cutoff_tendsto).eventually_ge_atTop B
  have hU : ∀ᶠ n : ℕ in atTop, U₀ ≤ Real.log (cutoff n) :=
    (Real.tendsto_log_atTop.comp cutoff_tendsto).eventually_ge_atTop U₀
  have hsize : ∀ᶠ n : ℕ in atTop, 4 ≤ cutoff n^(9/10:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).comp cutoff_tendsto).eventually_ge_atTop 4
  have hscale : ∀ᶠ n : ℕ in atTop, 4 ≤ cutoff n^(9/100:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/100)).comp cutoff_tendsto).eventually_ge_atTop 4
  filter_upwards [hU, hdom, hsize, hscale] with n hU hdom hsize hscale
  let Q := cutoff n
  have hQ : 1 < Q := by linarith [cutoff_two_le n]
  have hQ0 := zero_lt_one.trans hQ
  obtain ⟨u, hu, huQ, hpeak⟩ := hU₀ (Real.log Q) hU
  let x := Real.exp u
  have hxlog : Real.log x = u := Real.log_exp u
  have hxlo : Q^(9/10:ℝ) ≤ x := by
    rw [Real.rpow_def_of_pos hQ0]
    apply Real.exp_le_exp.mpr
    have hratio : (9/10:ℝ) ≤ 1-2*η := by linarith
    have hz := mul_le_mul_of_nonneg_right hratio (Real.log_pos hQ).le
    linarith
  have hxQ : x ≤ Q := by simpa [x, Real.exp_log hQ0] using Real.exp_le_exp.mpr huQ
  have hx4 : 4 ≤ x := hsize.trans hxlo
  have hscale' : 4 ≤ x^(1/10:ℝ) := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hQ0.le (9/10:ℝ)) hxlo (by norm_num : (0:ℝ)≤1/10)
    rw [← Real.rpow_mul hQ0.le, show (9/10:ℝ)*(1/10) = 9/100 by norm_num] at hh
    exact hscale.trans hh
  have hQp : Q^p ≤ trace 0 (Real.log x) := by
    rw [hxlog, Real.rpow_def_of_pos hQ0, mul_comm]
    exact hpeak.le
  have he1 : 1 ≤ Q^ell := Real.one_le_rpow hQ.le hell0.le
  have cost : E + 2*holderConstant*Q^(D-1/25) + Q^q ≤ Q^p := by
    have h1 : E ≤ (max 0 E)*Q^ell := (le_max_right _ _).trans (by
      simpa using mul_le_mul_of_nonneg_left he1 (le_max_left 0 E))
    have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ.le hellloss)
      (show 0 ≤ 2*holderConstant by linarith [holderConstant_nonneg])
    have h3 := Real.rpow_le_rpow_of_exponent_le hQ.le hellq
    calc
      _ ≤ B*Q^ell := by dsimp [B]; nlinarith
      _ ≤ Q^(p-ell)*Q^ell := mul_le_mul_of_nonneg_right hdom (Real.rpow_nonneg hQ0.le _)
      _ = _ := by rw [← Real.rpow_add hQ0, sub_add_cancel]
  refine ⟨x, hxlo, hxQ, ?_⟩
  intro y hy hyx
  obtain ⟨hy2, hyerr⟩ := trace_loss_on_window hQ hx4 hscale' hxlo hxQ hy hyx
  have h1 := (abs_le.mp (hE y hy2)).1
  have h2 := (abs_le.mp hyerr).1
  change -(2 * holderConstant * Q ^ (D - 1 / 25)) ≤ trace 0 (Real.log y) - trace 0 (Real.log x) at h2
  linarith

theorem powerWindows_from_formula (hf : IntegratedPsiFormula) (hp : ShortIntervalCount) :
    PowerWindows maximalDisplacement :=
  powerWindows_of_reward_windows hp (reward_windows_from_formula hf)

theorem positiveRuns_from_formula (hf : IntegratedPsiFormula) (hp : ShortIntervalCount) :
    PositivePrimeRuns := by
  intro hRH
  have hd : 0 < maximalDisplacement := lt_of_le_of_ne maximalDisplacement_nonneg
    (fun h => hRH (maximalDisplacement_eq_zero_iff_RH.mp h.symm))
  have hq : 0 < maximalDisplacement/2 := by linarith
  have hqd : maximalDisplacement/2 < maximalDisplacement := by linarith
  have hw := powerWindows_from_formula hf hp (maximalDisplacement/2) hq hqd
  filter_upwards [hw, eventually_gt_atTop (0 : ℕ)] with n h hn
  obtain ⟨u,v,hv,hcap,hcount,hvalue⟩ := h
  have hD : 0 < n*(3*n^3) := by positivity
  obtain ⟨k,hk,hrun⟩ := run_from_prime_count hD hv hcap hcount
  have hQ0 : 0 < cutoff n := by linarith [cutoff_two_le n]
  refine ⟨k,cutoff n^(maximalDisplacement/2),Real.rpow_pos_of_pos hQ0 _,hk,?_⟩
  intro l ha hb
  exact hvalue _ (hrun l ha hb).1 (hrun l ha hb).2

/-- No prime-run hypothesis. Exactly the three documented arithmetic inputs
remain. -/
theorem integratedTheta_passage_criterion (hj : JohnstonSign) (hf : IntegratedPsiFormula)
    (hp : ShortIntervalCount) :
    (∃ᶠ n : ℕ in atTop, primePassage n ≤ 0) ↔ RiemannHypothesis :=
  frequently_primePassage_nonpos_iff hj (positiveRuns_from_formula hf hp)

/-- The exponent comparison needs the explicit formula and short-interval
count, with no use of Johnston's RH-conditional estimate. -/
theorem integratedTheta_passage_exponent (hf : IntegratedPsiFormula) (hp : ShortIntervalCount) :
    Tendsto exponent atTop (𝓝 maximalDisplacement) :=
  tendsto_exponent maximalDisplacement_nonneg (arithmetic_upper_from_formula hf)
    (powerWindows_from_formula hf hp)

theorem integratedTheta_bounded_criterion (hj : JohnstonSign) (hf : IntegratedPsiFormula)
    (hp : ShortIntervalCount) :
    (∃ C : ℝ, ∃ᶠ n : ℕ in atTop, max 0 (primePassage n) ≤ C) ↔ RiemannHypothesis :=
  bounded_subsequence_iff hj (powerWindows_from_formula hf hp)

theorem integratedTheta_subpower_criterion (hf : IntegratedPsiFormula) (hp : ShortIntervalCount) :
    (∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ Tendsto (exponent ∘ s) atTop (𝓝 0)) ↔
      RiemannHypothesis :=
  subpower_subsequence_iff (arithmetic_upper_from_formula hf) (powerWindows_from_formula hf hp)

end RiemannResearch.Analysis.IntegratedThetaPrimePassage
