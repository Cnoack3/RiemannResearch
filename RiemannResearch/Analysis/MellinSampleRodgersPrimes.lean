import RiemannResearch.Analysis.MellinSampleRodgers
import RiemannResearch.Analysis.PrimeDirichletHighMoment
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Sufficient short prime-polynomial estimate for the unshifted crowd tail

Here the remaining explicit-formula obligation is pointwise domination by
a prime polynomial with bounded squared coefficient mass at each fixed
order. The diagonal estimate, optimization of that order and passage to
the limiting tail all follow below.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PrimeMoment

def RodgersMajorant : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ᶠ T : ℝ in atTop,
    ∃ (N X : ℕ) (p : Fin N → ℕ) (a : Fin N → ℂ),
      (∀ j, Nat.Prime (p j)) ∧ Function.Injective p ∧ (∀ j, p j ≤ X) ∧
      52 * (X:ℝ)^n ≤ T ∧ (∑ j, ‖a j‖^2) ≤ C ∧
      ∀ᵐ t ∂heightMeasure T,
        rodgersLoad T t ≤ C*n + ‖∑ j, a j * dirichletPhase t (p j)‖

theorem prime_majorant_tail {C K T : ℝ} {n N X : ℕ} (ht : 0 < T)
    {p : Fin N → ℕ} {a : Fin N → ℂ}
    (hp : ∀ j, Nat.Prime (p j)) (hi : Function.Injective p) (hx : ∀ j, p j ≤ X)
    (hlen : 52 * (X:ℝ)^n ≤ T) (hmass : (∑ j, ‖a j‖^2) ≤ C)
    (hdom : ∀ᵐ t ∂heightMeasure T,
        rodgersLoad T t ≤ C*n + ‖∑ j, a j * dirichletPhase t (p j)‖)
    (hk : 0 < K) (hcn : C*n ≤ K/2) :
    (heightMeasure T).real {t | K < rodgersLoad T t} ≤ 2 * (2/K)^n := by
  have := heightMeasure_probability ht
  let μ := heightMeasure T
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun j _ => sq_nonneg ‖a j‖)).trans hmass
  let E := {t | K < rodgersLoad T t}
  let F := fun t => ‖∑ j, a j * dirichletPhase t (p j)‖
  have hm : MeasurableSet E := measurableSet_lt measurable_const (rodgersLoad_measurable T)
  have hc : Continuous F := by unfold F dirichletPhase; fun_prop
  have hiF : Integrable (fun t => F t ^ (2*n)) μ := by
    apply (integrable_const ((∑ j, ‖a j‖)^(2*n))).mono'
      (hc.pow _).aestronglyMeasurable
    filter_upwards with t
    have hF : F t ≤ ∑ j, ‖a j‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, dirichletPhase, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one, le_refl]
    have hf : 0 ≤ F t := norm_nonneg _
    change ‖F t ^ (2*n)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hf _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hF _
  have hle : μ.real E * (K/2)^(2*n) ≤ ∫ t, F t ^ (2*n) ∂μ := by
    have hh : Integrable (E.indicator (fun _ : ℝ => (K/2)^(2*n))) μ :=
      (integrable_const _).indicator hm
    rw [← smul_eq_mul, ← integral_indicator_const _ hm]
    apply integral_mono_ae hh hiF
    filter_upwards [hdom] with t h
    by_cases hE : t ∈ E
    · rw [indicator_of_mem hE]
      change K < rodgersLoad T t at hE
      change rodgersLoad T t ≤ C*n + F t at h
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [indicator_of_notMem hE]
    exact pow_nonneg (norm_nonneg _) _
  have hprime := integral_primeDirichlet_norm_pow_le_of_short_length p hp hi a n X hx
    T (2*T) (by linarith) (by linarith)
  rw [show 2*T-T = T by ring] at hprime
  unfold μ at hle
  rw [expected_eq_intervalMean ht, le_div_iff₀ ht] at hle
  have hfac : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hcoef := mul_le_mul hfac
    (pow_le_pow_left₀ (by positivity) hmass n) (by positivity) (by positivity)
  rw [← mul_pow] at hcoef
  have hpow := hcoef.trans (pow_le_pow_left₀ (by positivity)
    (show (n:ℝ) * C ≤ K/2 by linarith) _)
  have h : (heightMeasure T).real E * (K/2)^(2*n) * T ≤ 2*T*(K/2)^n :=
    (hle.trans hprime).trans (by
      rw [mul_assoc (2*T)]
      exact mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*T by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (K/2)^(2*n) * T by positivity)
  rw [← mul_assoc]
  apply h.trans_eq
  rw [pow_mul, ← mul_assoc (2*((2:ℝ)/K)^n), mul_assoc (2:ℝ) (((2:ℝ)/K)^n), ← mul_pow,
    show 2/K * (K/2)^2 = K/2 by field_simp]
  ring

theorem rodgersTail_of_majorant (h : RodgersMajorant) : RodgersTail := by
  obtain ⟨C,hC,h⟩ := h
  have hp : 0 < C := by linarith
  let b := 1/(8*C)
  have hb : 0 < b := by unfold b; positivity
  let B := 4*C
  refine ⟨2 + Real.exp (b*(B * Real.log B)), b, by positivity, hb, ?_⟩
  intro K hK
  have hk : 0 < K := by linarith
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun T => measureReal_nonneg))
  rcases le_total K B with hKB|hKB
  · have hu : K * Real.log K ≤ B * Real.log B :=
      mul_le_mul hKB (Real.log_le_log hk hKB) (Real.log_nonneg (by linarith)) (by linarith)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    have := heightMeasure_probability ht
    have he : (heightMeasure T).real {t | K < rodgersLoad T t} ≤ 1 := by
      simpa [measureReal_def] using (measureReal_mono (μ := heightMeasure T)
        (subset_univ {t | K < rodgersLoad T t}))
    refine he.trans ?_
    rw [add_mul]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left hu hb.le]
  · change 4*C ≤ K at hKB
    let n := ⌊K/(2*C)⌋₊
    have hn : 1 ≤ n := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by push_cast; linarith))
    have hhi : C * n ≤ K/2 := by
      have hh : (n:ℝ) ≤ K/(2*C) := Nat.floor_le (by positivity)
      linarith [(le_div_iff₀ (by positivity)).mp hh]
    have hlo : K/(4*C) ≤ n := by
      have hh : K/(2*C) < n + (1:ℝ) := Nat.lt_floor_add_one _
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (by positivity)).mp hh]
    have hl : Real.log (2/K) ≤ -(Real.log K/2) := by
      have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ K by linarith)
      rw [Real.log_pow, Nat.cast_ofNat] at hl
      rw [Real.log_div (by norm_num) hk.ne']
      linarith
    have he : (2/K)^n ≤ Real.exp (-b * (K * Real.log K)) := by
      rw [← Real.exp_log (show 0 < 2/K by positivity), ← Real.exp_nat_mul, Real.exp_le_exp]
      apply (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)).trans
      have hlog := Real.log_nonneg (show 1 ≤ K by linarith)
      apply (mul_le_mul_of_nonpos_right hlo (by linarith : -(Real.log K / 2) ≤ 0)).trans_eq
      unfold b
      field_simp
      ring
    filter_upwards [h n hn, eventually_gt_atTop (0:ℝ)] with T hT ht
    obtain ⟨N,X,p,a,hp,hi,hx,hlen,hm,hdom⟩ := hT
    exact (prime_majorant_tail ht hp hi hx hlen hm hdom hk hhi).trans (mul_le_mul
      (le_add_of_nonneg_right (Real.exp_pos _).le) he (by positivity) (by positivity))

end RiemannResearch.Analysis.UnitProbe.MellinSampling
