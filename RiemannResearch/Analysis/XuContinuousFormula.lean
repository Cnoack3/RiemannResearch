/-
SPDX-License-Identifier: Apache-2.0
Adapted on 2026-12-21 from the local formula development by Kristian Muri
Knausgård, preserved by Yi Liu and ajp88. See XuWindowSources.md for the
pinned source, its notices and the scope of the port. Extracted source,
relocated imports and namespaces, and adapted proofs to the local Lean version.
-/
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.Main
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.ZeroSummability
import RiemannResearch.RH.WeilExplicitFormula.Hypotheses
import RiemannResearch.RH.WeilExplicitFormula.Poisson.PaperFT
import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.Fourier
import RiemannResearch.RH.WeilExplicitFormula.Final
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The Weil explicit formula for continuous tests with quadratic decay -/

open MeasureTheory Filter Complex Topology
open scoped BigOperators Real
noncomputable section

namespace RiemannResearch.Analysis.Xu

theorem gammaOf_eq_im (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    Zeta23.gammaOf ρ = (ρ.im : ℂ) := by
  apply Complex.ext <;>
    simp [Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im, Zeta23.RH_implies_on_line hRH hρ]

namespace LocalFormula

theorem gammaBracket_eq (r : ℝ) : Zeta23.EF.gammaBracket r = 2 * π * Zeta23.mu r := by
  simp only [Zeta23.EF.gammaBracket, Zeta23.mu]
  field_simp

theorem mu_continuous : Continuous Zeta23.mu := Zeta23.gammaFacts.smooth.continuous
end LocalFormula

theorem abs_mu_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, |Zeta23.mu τ| ≤ C * (1 + Real.log (1 + |τ|)) := by
  obtain ⟨C₀, hC₀⟩ := Zeta23.gammaFacts.stirling
  set A := |Zeta23.mu 0| + |Zeta23.mu 1| + |C₀| + 1 / (2 * π) * (Real.log (2 * π) + 1)
  have hlog2π : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hA : 0 ≤ A := by positivity
  refine ⟨A, hA, fun τ => ?_⟩
  have hlog : 0 ≤ Real.log (1 + |τ|) := Real.log_nonneg (by linarith [abs_nonneg τ])
  have hA1 : A ≤ A * (1 + Real.log (1 + |τ|)) := le_mul_of_one_le_right hA (by linarith)
  rcases le_or_gt |τ| 1 with h | h
  ·
    have h0 := Zeta23.gammaFacts.mu_zero_le τ
    have h1 : Zeta23.mu τ ≤ Zeta23.mu 1 := by
      have he : Zeta23.mu τ = Zeta23.mu |τ| := by
        rcases le_total 0 τ with ht | ht
        · rw [abs_of_nonneg ht]
        · rw [abs_of_nonpos ht, Zeta23.gammaFacts.even]
      rw [he]
      exact Zeta23.gammaFacts.monotoneOn (Set.mem_Ici.mpr (abs_nonneg τ)) (Set.mem_Ici.mpr zero_le_one) h
    refine le_trans ?_ hA1
    rw [abs_le]
    constructor
    · have := neg_abs_le (Zeta23.mu 0)
      have : 0 ≤ |Zeta23.mu 1| + |C₀| + 1 / (2 * π) * (Real.log (2 * π) + 1) := by
        have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
        positivity
      linarith
    · have := le_abs_self (Zeta23.mu 1)
      have : 0 ≤ |Zeta23.mu 0| + |C₀| + 1 / (2 * π) * (Real.log (2 * π) + 1) := by
        have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
        positivity
      linarith
  · have hS := hC₀ τ h.le
    have hτ2 : 1 ≤ τ ^ 2 := by nlinarith [sq_abs τ]
    have hCτ : C₀ / τ ^ 2 ≤ |C₀| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self C₀, abs_nonneg C₀]
    have hl1 : Real.log (|τ| / (2 * π)) ≤ Real.log (1 + |τ|) := by
      apply Real.log_le_log (by positivity)
      have : |τ| / (2 * π) ≤ |τ| := div_le_self (abs_nonneg τ) (by linarith [Real.pi_gt_three])
      linarith
    have hl2 : -Real.log (|τ| / (2 * π)) ≤ Real.log (2 * π) := by
      rw [Real.log_div (by positivity) (by positivity)]
      have := Real.log_nonneg h.le
      linarith
    have hpi : 0 < 1 / (2 * π) := by positivity
    have hlog2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hb : |1 / (2 * π) * Real.log (|τ| / (2 * π))| ≤ 1 / (2 * π) * (Real.log (2 * π) + Real.log (1 + |τ|)) := by
      rw [abs_mul, abs_of_pos hpi]
      refine mul_le_mul_of_nonneg_left ?_ hpi.le
      rw [abs_le]; constructor <;> linarith
    have := abs_sub_abs_le_abs_sub (Zeta23.mu τ) (1 / (2 * π) * Real.log (|τ| / (2 * π)))
    have hfin : |Zeta23.mu τ| ≤ |C₀| + 1 / (2 * π) * (Real.log (2 * π) + Real.log (1 + |τ|)) := by
      linarith
    refine hfin.trans ?_
    have hpl : 1 / (2 * π) * Real.log (1 + |τ|) ≤ 1 / (2 * π) * (Real.log (2 * π) + 1) * Real.log (1 + |τ|) := by
      apply mul_le_mul_of_nonneg_right _ hlog
      have : 1 / (2 * π) ≤ 1 / (2 * π) * (Real.log (2 * π) + 1) := le_mul_of_one_le_right hpi.le (by linarith)
      exact this
    have hxx : |C₀| + 1 / (2 * π) * Real.log (2 * π) ≤ A := by
      simp only [A]; nlinarith [abs_nonneg (Zeta23.mu 0), abs_nonneg (Zeta23.mu 1), hpi]
    nlinarith [abs_nonneg (Zeta23.mu 0), abs_nonneg (Zeta23.mu 1), abs_nonneg C₀]

namespace LocalFormula

theorem continuous_paperFT {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (Zeta23.paperFT f) := by
  have h : Zeta23.paperFT f = fun z => ∫ u in tsupport f, f u * Complex.exp (I * z * u) := by
    funext z
    rw [Zeta23.paperFT, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
  rw [h]
  exact continuous_parametric_integral_of_continuous (by fun_prop) hfs.isCompact

def bump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 2))
  rOut := 1 / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < n + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]
    linarith

def eta (n : ℕ) : ℝ → ℝ := (bump n).normed volume

theorem eta_nonneg (n : ℕ) (t : ℝ) : 0 ≤ eta n t := (bump n).nonneg_normed t

theorem eta_integral (n : ℕ) : ∫ t, eta n t = 1 := (bump n).integral_normed

theorem eta_supp (n : ℕ) {t : ℝ} (ht : eta n t ≠ 0) : |t| ≤ 1 := by
  have h : t ∈ Function.support (eta n) := ht
  rw [eta, (bump n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
  have : (bump n).rOut ≤ 1 := by
    simp only [bump]
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  linarith

theorem rOut_tendsto : Tendsto (fun n : ℕ => (bump n).rOut) atTop (𝓝 0) := by
  simp only [bump]
  have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have h := this.inv_tendsto_atTop
  refine h.congr fun n => ?_
  simp

def kmol (k : ℝ → ℂ) (n : ℕ) : ℝ → ℂ := convolution (eta n) k (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem kmol_apply (k : ℝ → ℂ) (n : ℕ) (x : ℝ) : kmol k n x = ∫ t, (eta n t : ℂ) * k (x - t) := by
  rw [kmol, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [ContinuousLinearMap.lsmul_apply, Complex.real_smul]

theorem kmol_contDiff {k : ℝ → ℂ} (hk : Continuous k) (n : ℕ) : ContDiff ℝ 2 (kmol k n) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (bump n).contDiff_normed hk.locallyIntegrable

theorem kmol_hasCompactSupport {k : ℝ → ℂ} (hks : HasCompactSupport k) (n : ℕ) :
    HasCompactSupport (kmol k n) :=
  (bump n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hks

theorem kmol_tendsto {k : ℝ → ℂ} (hk : Continuous k) (x : ℝ) :
    Tendsto (fun n => kmol k n x) atTop (𝓝 (k x)) := by
  have := ContDiffBump.convolution_tendsto_right (μ := volume) (φ := bump) (g := fun _ => k)
    (k := fun _ => x) (x₀ := x) (z₀ := k x) rOut_tendsto
    (Eventually.of_forall fun _ => hk.aestronglyMeasurable)
    ((hk.tendsto x).comp tendsto_snd) tendsto_const_nhds
  exact this

def etaFT (n : ℕ) (z : ℂ) : ℂ := Zeta23.paperFT (fun t => (eta n t : ℂ)) z

theorem etaFT_tendsto (z : ℂ) : Tendsto (fun n => etaFT n z) atTop (𝓝 1) := by
  have := ContDiffBump.convolution_tendsto_right (μ := volume) (φ := bump)
    (g := fun _ (s : ℝ) => Complex.exp (-(I * z * s))) (k := fun _ => (0 : ℝ)) (x₀ := 0) (z₀ := 1)
    rOut_tendsto (Eventually.of_forall fun _ => (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (-(I * z * s))).aestronglyMeasurable)
    (by
      have hc : Continuous fun s : ℝ => Complex.exp (-(I * z * s)) := by fun_prop
      have := (hc.tendsto 0).comp (tendsto_snd (f := (atTop : Filter ℕ)))
      simp only [mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero] at this
      exact this) tendsto_const_nhds
  refine this.congr fun n => ?_
  rw [convolution_def, etaFT, Zeta23.paperFT]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, zero_sub, Complex.ofReal_neg]
  rw [show -(I * z * -(t : ℂ)) = I * z * t by ring]
  rfl

theorem norm_etaFT_le (n : ℕ) (z : ℂ) : ‖etaFT n z‖ ≤ Real.exp |z.im| := by
  unfold etaFT Zeta23.paperFT
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ t, ‖(eta n t : ℂ) * Complex.exp (I * z * t)‖ ≤ ∫ t, eta n t * Real.exp |z.im| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((bump n).integrable_normed.mul_const _) (ae_of_all _ fun t => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (eta_nonneg n t)]
        by_cases ht : eta n t = 0
        · simp [ht]
        refine mul_le_mul_of_nonneg_left ?_ (eta_nonneg n t)
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have h1 := eta_supp n ht
        have : (I * z * (t : ℂ)).re = -(z.im * t) := by simp [Complex.mul_re]
        rw [this]
        have := abs_mul z.im t
        have := neg_abs_le (z.im * t)
        have h2 : |z.im| * |t| ≤ |z.im| := mul_le_of_le_one_right (abs_nonneg _) h1
        linarith
    _ = Real.exp |z.im| := by rw [integral_mul_const, eta_integral, one_mul]

theorem norm_etaFT_real_le (n : ℕ) (r : ℝ) : ‖etaFT n r‖ ≤ 1 := by
  have := norm_etaFT_le n r
  simpa using this

theorem paperFT_kmol {k : ℝ → ℂ} (hk : Continuous k) (hks : HasCompactSupport k) (n : ℕ) (z : ℂ) :
    Zeta23.paperFT (kmol k n) z = etaFT n z * Zeta23.paperFT k z := by
  have hη : Continuous fun t => (eta n t : ℂ) := Complex.continuous_ofReal.comp (bump n).continuous_normed
  have hηs : HasCompactSupport fun t => (eta n t : ℂ) :=
    (bump n).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have e : kmol k n = Zeta23.EF.weilTest (fun t => (eta n t : ℂ)) (Zeta23.EF.tilde k) := by
    funext x
    rw [kmol_apply, Zeta23.EF.weilTest, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [Zeta23.EF.tilde]
  rw [e, Zeta23.EF.paperFT_weilTest hη (Zeta23.EF.continuous_tilde hk) hηs
    (Zeta23.EF.hasCompactSupport_tilde hks), Zeta23.EF.paperFT_tilde, Complex.conj_conj, Complex.conj_conj,
    etaFT]

theorem summable_mult_div_shift' (γ₀ : ℝ) :
    Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + ((z : ℂ).im - γ₀) ^ 2) := by
  have hs : Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (z : ℂ))) :=
    Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam
  refine (hs.mul_left ((5 / 2) * (1 + γ₀ ^ 2))).of_nonneg_of_le (fun z => by positivity) fun z => ?_
  have hz : Zeta23.IsNontrivialZero (z : ℂ) := z.2
  obtain ⟨-, hre0, hre1⟩ := hz
  set γ := (z : ℂ).im
  have hn : Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ γ ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]
    nlinarith
  have hpeetre : 1 + γ ^ 2 ≤ 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith [sq_nonneg (γ₀ * (γ - γ₀) - 1), sq_nonneg (γ - 2 * γ₀), sq_nonneg γ₀, sq_nonneg (γ - γ₀)]
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
  have h1 : 0 < 1 + (γ - γ₀) ^ 2 := by positivity
  have h2 : 0 < 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) := by
    have := Complex.normSq_nonneg (Zeta23.gammaOf (z : ℂ)); linarith
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  have : 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ 5 / 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith
  nlinarith

theorem integrable_decay_log {M c C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) :
    Integrable fun r : ℝ => M / (1 + (r - c) ^ 2) * (C * (1 + Real.log (1 + |r|))) := by
  refine ((integrable_one_add_norm (μ := volume) (E := ℝ) (r := 3 / 2) (by norm_num)).const_mul
    (12 * M * C * (1 + c ^ 2))).mono' (by fun_prop) (ae_of_all _ fun r => ?_)
  set s := 1 + |r| with hs
  have hs1 : 1 ≤ s := by linarith [abs_nonneg r]
  have hs0 : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hlog : 1 + Real.log s ≤ 3 * Real.sqrt s := by
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hs0.le] at h1
    have : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs1
    linarith
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hpe : s ^ 2 ≤ 4 * (1 + c ^ 2) * (1 + (r - c) ^ 2) := by
    have h1 : 1 + r ^ 2 ≤ 2 * (1 + c ^ 2) * (1 + (r - c) ^ 2) := by
      nlinarith [sq_nonneg (c * (r - c) - 1), sq_nonneg (r - 2 * c), sq_nonneg c, sq_nonneg (r - c)]
    have h2 : s ^ 2 ≤ 2 * (1 + r ^ 2) := by
      rw [hs]; nlinarith [sq_abs r, sq_nonneg (|r| - 1)]
    linarith
  have hpow : (1 + ‖r‖) ^ (-(3 / 2 : ℝ)) = 1 / (s * Real.sqrt s) := by
    rw [Real.norm_eq_abs, ← hs, Real.rpow_neg hs0.le, Real.sqrt_eq_rpow, one_div,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs0, Real.rpow_one]
  rw [hpow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hd : 0 < 1 + (r - c) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  have key : C * (1 + Real.log s) * (s * Real.sqrt s) ≤ 3 * C * s ^ 2 := by
    have hss2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    calc C * (1 + Real.log s) * (s * Real.sqrt s) = (C * (s * Real.sqrt s)) * (1 + Real.log s) := by ring
      _ ≤ (C * (s * Real.sqrt s)) * (3 * Real.sqrt s) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 3 * C * s * (Real.sqrt s * Real.sqrt s) := by ring
      _ = 3 * C * s ^ 2 := by rw [hss2]; ring
  have hss : 0 < s * Real.sqrt s := by positivity
  rw [show 12 * M * C * (1 + c ^ 2) * (1 / (s * Real.sqrt s)) * (1 + (r - c) ^ 2) =
      12 * M * C * (1 + c ^ 2) * (1 + (r - c) ^ 2) / (s * Real.sqrt s) by ring, le_div_iff₀ hss]
  have h3 : M * (C * (1 + Real.log s)) * (s * Real.sqrt s) ≤ M * (3 * C * s ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left key hM
  have h4 : M * (3 * C * s ^ 2) ≤ 12 * M * C * (1 + c ^ 2) * (1 + (r - c) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hpe (by positivity : 0 ≤ 3 * M * C)
    nlinarith
  linarith
end LocalFormula

theorem EF_cont (hRH : RiemannHypothesis) {k : ℝ → ℂ} (hk : Continuous k) (hks : HasCompactSupport k)
    {M c : ℝ} (hdec : ∀ r : ℝ, ‖Zeta23.paperFT k (r : ℂ)‖ ≤ M / (1 + (r - c) ^ 2)) :
    HasSum (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))
      (Zeta23.EF.literatureRHS k) := by
  classical
  have hmult : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zetaZeroConfig.mult (ρ : ℂ) : ℂ) = (Zeta23.zeroMult (ρ : ℂ) : ℂ) := fun ρ => by
    rw [Zeta23.zetaZeroConfig_mult]
  have hgam : ∀ ρ : Zeta23.zetaZeroConfig.carrier, Zeta23.gammaOf (ρ : ℂ) = (((ρ : ℂ).im : ℝ) : ℂ) :=
    fun ρ => gammaOf_eq_im hRH ρ.2
  have hcont : ∀ n, Continuous (LocalFormula.kmol k n) := fun n => (LocalFormula.kmol_contDiff hk n).continuous
  have hEF : ∀ n : ℕ, ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (LocalFormula.kmol k n) (((ρ : ℂ).im : ℝ) : ℂ) =
        Zeta23.EF.literatureRHS (LocalFormula.kmol k n) := fun n => by
    have h := (Zeta23.WeilEF.EF_lit_zetaZeroConfig (LocalFormula.kmol k n) (LocalFormula.kmol_contDiff hk n)
      (LocalFormula.kmol_hasCompactSupport hks n)).2
    rw [← h]
    exact tsum_congr fun ρ => by rw [hmult, hgam]
  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (hdec c)
    simpa using this
  set bound : Zeta23.zetaZeroConfig.carrier → ℝ :=
    fun ρ => M * ((Zeta23.zeroMult (ρ : ℂ) : ℝ) / (1 + ((ρ : ℂ).im - c) ^ 2)) with hbound
  have hbsum : Summable bound := (LocalFormula.summable_mult_div_shift' c).mul_left M
  have hnorm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ)‖ ≤ bound ρ := by
    intro ρ
    rw [norm_mul, Complex.norm_natCast, hbound]
    calc (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ‖Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ)‖
        ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (M / (1 + ((ρ : ℂ).im - c) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hdec _) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hzero : Tendsto (fun n : ℕ => ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (LocalFormula.kmol k n) (((ρ : ℂ).im : ℝ) : ℂ)) atTop
      (𝓝 (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hbsum (fun ρ => ?_) (Eventually.of_forall fun n ρ => ?_)
    · simp_rw [LocalFormula.paperFT_kmol hk hks]
      have := ((LocalFormula.etaFT_tendsto (((ρ : ℂ).im : ℝ) : ℂ)).mul_const
        (Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))).const_mul (Zeta23.zeroMult (ρ : ℂ) : ℂ)
      simpa using this
    · rw [LocalFormula.paperFT_kmol hk hks]
      refine le_trans ?_ (hnorm ρ)
      rw [norm_mul, norm_mul, norm_mul]
      have := LocalFormula.norm_etaFT_real_le n (ρ : ℂ).im
      have h0 := norm_nonneg (Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))
      have h1 := norm_nonneg ((Zeta23.zeroMult (ρ : ℂ) : ℂ))
      nlinarith [mul_nonneg h1 h0]
  have hpole : ∀ z : ℂ, Tendsto (fun n => Zeta23.paperFT (LocalFormula.kmol k n) z) atTop (𝓝 (Zeta23.paperFT k z)) := by
    intro z
    simp_rw [LocalFormula.paperFT_kmol hk hks]
    simpa using (LocalFormula.etaFT_tendsto z).mul_const (Zeta23.paperFT k z)
  obtain ⟨R, hR⟩ := hks.isCompact.isBounded.subset_closedBall 0
  have hR' : tsupport k ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    intro x hx
    have := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have := abs_le.mp (this.trans (le_abs_self R))
    exact ⟨by linarith, by linarith⟩
  have hRn : ∀ n, tsupport (LocalFormula.kmol k n) ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    intro n
    refine closure_minimal ?_ isClosed_Icc
    refine (support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
    rintro x ⟨a, ha, b, hb, rfl⟩
    have h1 := LocalFormula.eta_supp n ha
    have h2 := hR (subset_tsupport _ hb)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp (h2.trans (le_abs_self R))
    exact ⟨by linarith, by linarith⟩
  set S := Finset.Ioc 0 ⌊Real.exp (|R| + 1)⌋₊
  have hprime_eq : ∀ g : ℝ → ℂ, tsupport g ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) →
      ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n) + g (-Real.log n)) =
        ∑ n ∈ S, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n) + g (-Real.log n)) :=
    fun g hg => tsum_eq_sum fun n hn => Zeta23.EF.prime_summand_eq_zero hg hn
  have hprime : Tendsto (fun n => ∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
      (LocalFormula.kmol k n (Real.log m) + LocalFormula.kmol k n (-Real.log m))) atTop
      (𝓝 (∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
        (k (Real.log m) + k (-Real.log m)))) := by
    simp_rw [hprime_eq _ (hRn _), hprime_eq _ hR']
    exact tendsto_finsetSum S fun m _ =>
      ((LocalFormula.kmol_tendsto hk _).add (LocalFormula.kmol_tendsto hk _)).const_mul _
  obtain ⟨C, hC, hμ⟩ := abs_mu_le
  have hgB : ∀ r : ℝ, ‖(Zeta23.EF.gammaBracket r : ℂ)‖ ≤ 2 * π * C * (1 + Real.log (1 + |r|)) := by
    intro r
    rw [Complex.norm_real, Real.norm_eq_abs, LocalFormula.gammaBracket_eq, abs_mul, abs_of_pos (by positivity)]
    have := hμ r
    nlinarith [Real.pi_pos]
  have hgBc : Continuous fun r : ℝ => (Zeta23.EF.gammaBracket r : ℂ) := by
    have : (fun r : ℝ => (Zeta23.EF.gammaBracket r : ℂ)) = fun r => ((2 * π * Zeta23.mu r : ℝ) : ℂ) := by
      funext r; rw [LocalFormula.gammaBracket_eq]
    rw [this]
    exact Complex.continuous_ofReal.comp (continuous_const.mul LocalFormula.mu_continuous)
  have hgamma : Tendsto (fun n => ∫ r : ℝ, Zeta23.paperFT (LocalFormula.kmol k n) r * (Zeta23.EF.gammaBracket r : ℂ))
      atTop (𝓝 (∫ r : ℝ, Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun r : ℝ => M / (1 + (r - c) ^ 2) * (2 * π * C * (1 + Real.log (1 + |r|)))) (fun n => ?_)
      (by
        have := LocalFormula.integrable_decay_log (M := M) (c := c) (C := 2 * π * C) hM (by positivity)
        refine this.congr (ae_of_all _ fun r => ?_)
        ring)
      (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => ?_)
    · exact (((LocalFormula.continuous_paperFT (hcont n) (LocalFormula.kmol_hasCompactSupport hks n)).comp
        Complex.continuous_ofReal).mul hgBc).aestronglyMeasurable
    · rw [LocalFormula.paperFT_kmol hk hks, norm_mul, norm_mul]
      have h1 := LocalFormula.norm_etaFT_real_le n r
      have h2 := hdec r
      have h3 := hgB r
      have h0 := norm_nonneg (Zeta23.paperFT k (r : ℂ))
      have h4 := norm_nonneg ((Zeta23.EF.gammaBracket r : ℂ))
      have h5 := norm_nonneg (LocalFormula.etaFT n r)
      calc ‖LocalFormula.etaFT n r‖ * ‖Zeta23.paperFT k (r : ℂ)‖ * ‖(Zeta23.EF.gammaBracket r : ℂ)‖
          ≤ 1 * (M / (1 + (r - c) ^ 2)) * (2 * π * C * (1 + Real.log (1 + |r|))) := by gcongr
        _ = _ := by ring
    · simp_rw [LocalFormula.paperFT_kmol hk hks]
      simpa [mul_assoc] using ((LocalFormula.etaFT_tendsto r).mul_const
        (Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ)))
  have hRHS : Tendsto (fun n => Zeta23.EF.literatureRHS (LocalFormula.kmol k n)) atTop
      (𝓝 (Zeta23.EF.literatureRHS k)) := by
    unfold Zeta23.EF.literatureRHS
    exact (((hpole _).add (hpole _)).sub hprime).add (hgamma.const_mul _)
  have hlim := tendsto_nhds_unique (hzero.congr fun n => hEF n) hRHS
  rw [← hlim]
  exact (Summable.of_norm_bounded hbsum hnorm).hasSum
end RiemannResearch.Analysis.Xu
end
