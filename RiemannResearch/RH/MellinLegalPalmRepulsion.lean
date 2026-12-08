/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MellinPairRepulsion
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.RH.MellinLegalPalmRegularization
import RiemannResearch.RH.MobiusCoefficientBounds
import RiemannResearch.RH.ParetoInverseGramDual
import RiemannResearch.RH.ParetoPrimeFeatureFiniteOrderRate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Local repulsion for the regularized legal Mellin Palm kernel

The user's argument combines the exact Gram wedge with the Schur correction.
The analytic factor below uses the actual quotient of zeta by its argument.
The resulting bound is for the finite-rank legal Mellin kernel.
-/

noncomputable section
open Filter MeasureTheory Set
open RiemannResearch.Analysis.ComplexKernel
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.MellinFrequency
open CoefficientStabilization

/-- Envelope-free orthonormal mode symbols in the Euclidean feature norm. -/
def modeSymbolVector (n : ℕ) (t : ℝ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j => modeSymbol n j t)

theorem core_eq_inner_modeSymbolVector (n : ℕ) (t u : ℝ) :
    core n t u = inner ℂ (modeSymbolVector n u) (modeSymbolVector n t) := by
  rw [core_eq_modeSymbol_sum, modeSymbolVector, modeSymbolVector,
    EuclideanSpace.inner_toLp_toLp]
  rfl

private theorem core_diagonal_eq_norm (n : ℕ) (t : ℝ) :
    core n t t = ((‖modeSymbolVector n t‖ ^ 2 : ℝ) : ℂ) := by
  rw [core_eq_inner_modeSymbolVector]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm

private theorem modeSymbolVector_norm_sq_pos {n : ℕ} (hn : 0 < n) (c : ℝ) :
    0 < ‖modeSymbolVector n c‖ ^ 2 := by
  simpa only [core_diagonal_eq_norm, Complex.ofReal_re] using core_diagonal_pos hn c

/-- The exact diagonal before subtracting the anchor feature row. -/
theorem regularizedPalmKernel_diagonal_eq (n : ℕ) (c t : ℝ) :
    (regularizedPalmKernel n c t t).re =
      ‖zetaEnvelope t‖ ^ 2 * (‖modeSymbolVector n t‖ ^ 2 -
        ‖inner ℂ (modeSymbolVector n c) (modeSymbolVector n t)‖ ^ 2 /
          ‖modeSymbolVector n c‖ ^ 2) := by
  rw [regularizedPalmKernel, kernel_factorization, envelopeKernel]
  have he (z a b : ℂ) : z * star z * a - z * b * star z =
      (z * star z) * (a - b) := by ring
  rw [he, ← core_hermitian n c t, core_diagonal_eq_norm n t, core_diagonal_eq_norm n c]
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.ofReal_re, core_eq_inner_modeSymbolVector]

/-- The exact Gram remainder after subtracting the anchor row. -/
theorem regularizedPalmKernel_diagonal_sub_feature {n : ℕ} (hn : 0 < n) (c t : ℝ) :
    (regularizedPalmKernel n c t t).re =
      ‖zetaEnvelope t‖ ^ 2 * (‖modeSymbolVector n t - modeSymbolVector n c‖ ^ 2 -
        ‖inner ℂ (modeSymbolVector n c) (modeSymbolVector n t - modeSymbolVector n c)‖ ^ 2 /
          ‖modeSymbolVector n c‖ ^ 2) := by
  rw [regularizedPalmKernel_diagonal_eq]
  congr 1
  have hd (a : ℝ) :
      (‖modeSymbolVector n c‖ ^ 2 * a) / ‖modeSymbolVector n c‖ ^ 2 = a := by
    rw [mul_comm, mul_div_cancel_right₀ _ (modeSymbolVector_norm_sq_pos hn c).ne']
  have h := congrArg (fun a : ℝ => a / ‖modeSymbolVector n c‖ ^ 2)
    (gramPair_sub_feature (modeSymbolVector n c) (modeSymbolVector n t))
  change _ / ‖modeSymbolVector n c‖ ^ 2 = _ / ‖modeSymbolVector n c‖ ^ 2 at h
  simp only [sub_div, hd] at h
  exact h

theorem regularizedPalmKernel_diagonal_nonneg {n : ℕ} (hn : 0 < n) (c t : ℝ) :
    0 ≤ (regularizedPalmKernel n c t t).re := by
  rw [regularizedPalmKernel_diagonal_eq]
  refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
  apply (div_le_iff₀ (modeSymbolVector_norm_sq_pos hn c)).mpr
  rw [mul_comm]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (modeSymbolVector n c) (modeSymbolVector n t)) 2

theorem regularizedPalmKernel_diagonal_le_kernel (n : ℕ) (c t : ℝ) :
    (regularizedPalmKernel n c t t).re ≤ (kernel n t t).re := by
  rw [regularizedPalmKernel_diagonal_eq, kernel_factorization, envelope_diagonal_re,
    core_diagonal_eq_norm, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)

theorem regularizedPalmKernel_diagonal_le_of_feature {n : ℕ} (hn : 0 < n)
    {c t L : ℝ}
    (h : ‖modeSymbolVector n t - modeSymbolVector n c‖ ≤ L * |t - c|) :
    (regularizedPalmKernel n c t t).re ≤ ‖zetaEnvelope t‖ ^ 2 * L ^ 2 * |t - c| ^ 2 := by
  rw [regularizedPalmKernel_diagonal_sub_feature hn]
  calc
    _ ≤ ‖zetaEnvelope t‖ ^ 2 * ‖modeSymbolVector n t - modeSymbolVector n c‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)
    _ ≤ ‖zetaEnvelope t‖ ^ 2 * (L * |t - c|) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem criticalPoint_sub (t c : ℝ) :
    criticalPoint t - criticalPoint c = ((t - c : ℝ) : ℂ) * Complex.I := by
  simp only [criticalPoint, Complex.ofReal_sub]
  ring

/-- Conductor \(i+2\) contributes a phase slope of \(\log(i+2)/\sqrt{i+2}\). -/
private def residueSymbolSlope (i : ℕ) : ℝ :=
  let k := ((i + 2 : ℕ) : ℝ)
  Real.log k * k ^ (-(1 / 2) : ℝ)

private theorem residueSymbolSlope_sq_le (i : ℕ) : residueSymbolSlope i ^ 2 ≤ 4 := by
  let k := ((i + 2 : ℕ) : ℝ)
  have hk : 0 < k := by dsimp only [k]; positivity
  have hk₁ : 1 ≤ k := by
    change (1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ i + 2 by omega)
  have hroot := Real.sqrt_pos_of_pos hk
  have hlog : Real.log k = 2 * Real.log (Real.sqrt k) := by
    have h := Real.log_pow (Real.sqrt k) 2
    simpa only [Real.sq_sqrt hk.le, Nat.cast_ofNat] using h
  have hdiv : residueSymbolSlope i = Real.log k / Real.sqrt k := by
    change Real.log k * k ^ (-(1 / 2) : ℝ) = _
    rw [Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hle : Real.log k / Real.sqrt k ≤ 2 := by
    apply (div_le_iff₀ hroot).mpr
    linarith only [hlog, Real.log_le_sub_one_of_pos hroot]
  rw [hdiv]
  exact (pow_le_pow_left₀ (div_nonneg (Real.log_nonneg hk₁) hroot.le) hle 2).trans_eq
    (by norm_num)

private theorem residueSymbol_sub_norm_le (i : ℕ) (t c : ℝ) :
    ‖residueSymbol i t - residueSymbol i c‖ ≤ residueSymbolSlope i * |t - c| := by
  let k := ((i + 2 : ℕ) : ℝ)
  let x := -(t - c) * Real.log k
  have hk : 0 < k := by dsimp only [k]; positivity
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hpow : (k : ℂ) ^ (-criticalPoint t) =
      (k : ℂ) ^ (-criticalPoint c) * Complex.exp (Complex.I * (x : ℂ)) := by
    conv_lhs =>
      rw [show -criticalPoint t = -criticalPoint c + -(criticalPoint t - criticalPoint c) by ring,
        Complex.cpow_add _ _ hkc]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hkc, ← Complex.ofReal_log hk.le, criticalPoint_sub]
    dsimp only [x]
    push_cast
    ring
  change ‖(1 / (k : ℂ) - (k : ℂ) ^ (-criticalPoint t)) -
    (1 / (k : ℂ) - (k : ℂ) ^ (-criticalPoint c))‖ ≤ _
  rw [hpow, show ∀ a b e : ℂ, (a - b * e) - (a - b) = -(b * (e - 1)) by intros; ring,
    norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hk,
    Complex.neg_re, criticalPoint_re]
  have hkn : 1 ≤ k := by
    change (1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ i + 2 by omega)
  have hx : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |t - c| * Real.log k := by
    simpa only [x, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.log_nonneg hkn)] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x))
  exact (mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hk.le _)).trans_eq
    (by unfold residueSymbolSlope; change _ = Real.log k * _ * _; ring)

private def modeSymbolSlope (n : ℕ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, |modeMatrix n j i| * residueSymbolSlope i.val

/-- An explicit global squared slope using the actual orthonormal coefficient matrix. -/
def modeSymbolSlopeSq (n : ℕ) : ℝ :=
  ∑ j : Fin n, modeSymbolSlope n j ^ 2

theorem modeSymbolSlopeSq_nonneg (n : ℕ) : 0 ≤ modeSymbolSlopeSq n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A polynomial majorant for the squared slope from Bessel's inequality
and the full physical Möbius dual norms. -/
theorem modeSymbolSlopeSq_le_polynomial (n : ℕ) :
    modeSymbolSlopeSq n ≤ 16 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 := by
  let D := ((n : ℝ) + 2) ^ 2
  let B := ∑ i : Fin n, residueSymbolSlope i.val ^ 2
  let E := ∑ j : Fin n, ∑ i : Fin n, (modeMatrix n j i) ^ 2
  have hB : B ≤ (n : ℝ) * 4 := by
    calc
      B ≤ ∑ _i : Fin n, (4 : ℝ) :=
        Finset.sum_le_sum fun i _ => residueSymbolSlope_sq_le i.val
      _ = _ := by simp
  have hcol (i : Fin n) : (∑ j : Fin n, (modeMatrix n j i) ^ 2) ≤
      4 * ((n : ℝ) + 1) * D := by
    have horth : Orthonormal ℝ (fun j : Fin n => residueMode j.val) :=
      residueMode_orthonormal.comp (fun j : Fin n => j.val) Fin.val_injective
    have he (j : Fin n) : inner ℝ (residueMode j.val) (coefficientDual i.val) =
        modeMatrix n j i := by
      rw [real_inner_comm]
      simp only [coefficientDual, inner_neg_left, mobiusRieszHilbert_inner,
        modeMatrix, modeCoefficient, coefficientCLM, _root_.neg_apply]
    have hb : (∑ j : Fin n, (modeMatrix n j i) ^ 2) ≤ ‖coefficientDual i.val‖ ^ 2 := by
      simpa only [he, Real.norm_eq_abs, sq_abs] using
        (horth.sum_inner_products_le (s := Finset.univ) (coefficientDual i.val))
    refine hb.trans ?_
    rw [coefficientDual_norm_sq]
    have hi : ((i.val + 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (show i.val + 2 ≤ n + 1 by omega)
    calc
      _ ≤ ∑ _k ∈ Finset.Icc 1 (i.val + 2), 4 * D := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : (k : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hkD : (k : ℝ) * ((k : ℝ) + 1) ≤ D := by
          dsimp only [D]
          rw [sq]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have hs := pow_le_pow_left₀ (abs_nonneg _) (dualCoeff_abs_le_two (i.val + 2) k) 2
        rw [sq_abs] at hs
        exact (mul_le_mul hkD hs (sq_nonneg _) (by dsimp only [D]; positivity)).trans_eq
          (by ring)
      _ = ((i.val + 2 : ℕ) : ℝ) * (4 * D) := by simp [Nat.card_Icc]
      _ ≤ ((n : ℝ) + 1) * (4 * D) :=
        mul_le_mul_of_nonneg_right hi (by dsimp only [D]; positivity)
      _ = _ := by ring
  have hE : E ≤ (n : ℝ) * (4 * ((n : ℝ) + 1) * D) := by
    dsimp only [E]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ => hcol i).trans_eq (by simp)
  calc
    _ ≤ ∑ j : Fin n, (∑ i : Fin n, (modeMatrix n j i) ^ 2) * B := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [B, modeSymbolSlope, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i => |modeMatrix n j i|) (fun i => residueSymbolSlope i.val)
    _ = E * B := by rw [← Finset.sum_mul]
    _ ≤ ((n : ℝ) * (4 * ((n : ℝ) + 1) * D)) * ((n : ℝ) * 4) :=
      mul_le_mul hE hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by dsimp only [D]; positivity)
    _ = _ := by dsimp only [D]; ring

theorem modeSymbolVector_sub_norm_sq_le (n : ℕ) (t c : ℝ) :
    ‖modeSymbolVector n t - modeSymbolVector n c‖ ^ 2 ≤ modeSymbolSlopeSq n * |t - c| ^ 2 := by
  have hmode (j : Fin n) :
      ‖modeSymbol n j t - modeSymbol n j c‖ ≤ modeSymbolSlope n j * |t - c| := by
    simp only [modeSymbol, ← Finset.sum_sub_distrib, ← mul_sub, modeSymbolSlope, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (residueSymbol_sub_norm_le i.val t c) (abs_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, modeSymbolSlopeSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hmode j) 2

theorem modeSymbolVector_sub_norm_le (n : ℕ) (t c : ℝ) :
    ‖modeSymbolVector n t - modeSymbolVector n c‖ ≤ Real.sqrt (modeSymbolSlopeSq n) * |t - c| := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (modeSymbolSlopeSq_nonneg n)]
  exact modeSymbolVector_sub_norm_sq_le n t c

/-- The exact finite order of the quotient gives a local factor along the critical line. -/
theorem zetaEnvelope_local_factor (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt riemannZeta (criticalPoint c) = m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (criticalPoint c) ∧ g (criticalPoint c) ≠ 0 ∧
      zetaEnvelope =ᶠ[𝓝 c]
        (fun t => (((t - c : ℝ) : ℂ) * Complex.I) ^ m * g (criticalPoint t)) := by
  obtain ⟨g, hg, hgnz, _, hfactor⟩ := actualMellinZetaQuotient_factor c m
    ((actualMellinZetaQuotient_analyticOrderAt c).trans hm)
  have hc : Continuous criticalPoint := by unfold criticalPoint; fun_prop
  refine ⟨g, hg, hgnz, ?_⟩
  filter_upwards [(hc.tendsto c).eventually hfactor] with t ht
  simpa only [criticalPoint_sub, zetaEnvelope, actualMellinZetaQuotient] using ht

theorem zetaEnvelope_local_norm_le (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt riemannZeta (criticalPoint c) = m) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ t : ℝ, |t - c| < δ →
      ‖zetaEnvelope t‖ ≤ A * |t - c| ^ m := by
  obtain ⟨g, hg, _, hfactor⟩ := zetaEnvelope_local_factor c m hm
  let A := ‖g (criticalPoint c)‖ + 1
  have hc : Continuous criticalPoint := by unfold criticalPoint; fun_prop
  have hgb : ∀ᶠ t in 𝓝 c, ‖g (criticalPoint t)‖ < A :=
    (hg.continuousAt.norm.tendsto.comp (hc.tendsto c)).eventually
      (Iio_mem_nhds (by dsimp only [A]; linarith))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hfactor.and hgb)
  refine ⟨A, δ, by dsimp only [A]; positivity, hδ, fun t ht => ?_⟩
  have hmem : t ∈ Metric.ball c δ := by rwa [Metric.mem_ball, Real.dist_eq]
  obtain ⟨he, hB⟩ := hb hmem
  rw [he, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, mul_comm A]
  exact mul_le_mul_of_nonneg_left hB.le (pow_nonneg (abs_nonneg _) _)

/-- The local pointwise bound, with envelope and rank constants separated. -/
theorem regularizedPalmKernel_diagonal_order_le {n m : ℕ} (hn : 0 < n)
    {A c t : ℝ} (h : ‖zetaEnvelope t‖ ≤ A * |t - c| ^ m) :
    (regularizedPalmKernel n c t t).re ≤ A ^ 2 * modeSymbolSlopeSq n * |t - c| ^ (2 * m + 2) := by
  have hS := modeSymbolSlopeSq_nonneg n
  have hP := regularizedPalmKernel_diagonal_le_of_feature hn (modeSymbolVector_sub_norm_le n t c)
  rw [Real.sq_sqrt hS] at hP
  have hz := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine hP.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz hS) (sq_nonneg _)).trans_eq ?_)
  rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_add]
  ring

theorem continuous_regularizedPalmKernel_diagonal (n : ℕ) (c : ℝ) :
    Continuous (fun t : ℝ => (regularizedPalmKernel n c t t).re) := by
  have hl : LipschitzWith ⟨Real.sqrt (modeSymbolSlopeSq n), Real.sqrt_nonneg _⟩
      (modeSymbolVector n) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [dist_eq_norm, Real.dist_eq]
    exact modeSymbolVector_sub_norm_le n t u
  have hF := hl.continuous
  have hZ : Continuous zetaEnvelope := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : Continuous criticalPoint := by unfold criticalPoint; fun_prop
    change ContinuousAt (actualMellinZetaQuotient ∘ criticalPoint) t
    exact (actualMellinZetaQuotient_analyticAt t).continuousAt.comp hc.continuousAt
  have hi : Continuous (fun t => inner ℂ (modeSymbolVector n c) (modeSymbolVector n t)) :=
    continuous_const.inner hF
  simp_rw [regularizedPalmKernel_diagonal_eq]
  exact (hZ.norm.pow 2).mul ((hF.norm.pow 2).sub ((hi.norm.pow 2).div_const _))

/-- Integrated regularized Palm intensity on the closed window of radius `r`. -/
def regularizedPalmWindowMass (n : ℕ) (c r : ℝ) : ℝ :=
  ∫ t in Icc (c - r) (c + r), (regularizedPalmKernel n c t t).re ∂frequencyMeasure

private theorem setIntegral_frequencyMeasure (f : ℝ → ℝ) (s : Set ℝ) :
    (∫ t in s, f t ∂frequencyMeasure) = (1 / (2 * Real.pi)) * ∫ t in s, f t := by
  rw [frequencyMeasure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi)), smul_eq_mul]

private theorem frequencyMeasure_centered_even_power (q : ℕ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Icc (c - r) (c + r), |t - c| ^ (2 * q) ∂frequencyMeasure) =
      r ^ (2 * q + 1) / (Real.pi * ((2 * q + 1 : ℕ) : ℝ)) := by
  have hpow (t : ℝ) : |t - c| ^ (2 * q) = (t - c) ^ (2 * q) := by
    rw [pow_mul, pow_mul, sq_abs]
  simp_rw [hpow]
  have hneg : (-r) ^ (2 * q + 1) = -(r ^ (2 * q + 1)) := by
    rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq, mul_neg]
  have horder : c - r ≤ c + r := by linarith
  rw [setIntegral_frequencyMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le horder,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ (2 * q)),
    show c - r - c = -r by ring, show c + r - c = r by ring,
    integral_pow, hneg]
  push_cast
  have hd : (2 * (q : ℝ) + 1) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hd]
  ring

/-- The integrated estimate with its exact monomial integration constant. -/
theorem regularizedPalmWindowMass_order_le {n m : ℕ} (hn : 0 < n) {A c r : ℝ}
    (hr : 0 ≤ r)
    (hZ : ∀ t : ℝ, |t - c| ≤ r → ‖zetaEnvelope t‖ ≤ A * |t - c| ^ m) :
    0 ≤ regularizedPalmWindowMass n c r ∧
      regularizedPalmWindowMass n c r ≤
        A ^ 2 * modeSymbolSlopeSq n * r ^ (2 * m + 3) /
          (Real.pi * ((2 * m + 3 : ℕ) : ℝ)) := by
  unfold regularizedPalmWindowMass
  refine ⟨integral_nonneg (fun t => regularizedPalmKernel_diagonal_nonneg hn c t), ?_⟩
  let W := Icc (c - r) (c + r)
  let f := fun t : ℝ => (regularizedPalmKernel n c t t).re
  let g := fun t : ℝ => A ^ 2 * modeSymbolSlopeSq n * |t - c| ^ (2 * m + 2)
  have hf : IntegrableOn f W :=
    (continuous_regularizedPalmKernel_diagonal n c).continuousOn.integrableOn_Icc
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hfg : (∫ t in W, f t) ≤ ∫ t in W, g t := by
    refine setIntegral_mono_on hf hg.continuousOn.integrableOn_Icc measurableSet_Icc
      (fun t ht => ?_)
    have ht' : |t - c| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact regularizedPalmKernel_diagonal_order_le hn (hZ t ht')
  calc
    _ ≤ ∫ t in W, g t ∂frequencyMeasure := by
      rw [setIntegral_frequencyMeasure, setIntegral_frequencyMeasure]
      exact mul_le_mul_of_nonneg_left hfg (by positivity)
    _ = _ := by
      change (∫ t in W, A ^ 2 * modeSymbolSlopeSq n * |t - c| ^ (2 * m + 2) ∂frequencyMeasure) = _
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, integral_const_mul,
        frequencyMeasure_centered_even_power (m + 1) c hr,
        show 2 * (m + 1) + 1 = 2 * m + 3 by omega, mul_div_assoc]

/-- The envelope constant and radius are independent of the legal prefix rank. -/
theorem regularizedPalmWindowMass_local_order (c : ℝ) (m : ℕ)
    (hm : analyticOrderAt riemannZeta (criticalPoint c) = m) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ r ∈ Ico (0 : ℝ) δ,
      0 ≤ regularizedPalmWindowMass n c r ∧
        regularizedPalmWindowMass n c r ≤
          A ^ 2 * modeSymbolSlopeSq n * r ^ (2 * m + 3) /
            (Real.pi * ((2 * m + 3 : ℕ) : ℝ)) := by
  obtain ⟨A, δ, hA, hδ, hZ⟩ := zetaEnvelope_local_norm_le c m hm
  exact ⟨A, δ, hA, hδ, fun n hn r hr =>
    regularizedPalmWindowMass_order_le hn hr.1 (fun t ht => hZ t (ht.trans_lt hr.2))⟩

/-- Quintic integrated repulsion at the certified first simple critical zero. -/
theorem firstCriticalZero_regularizedPalmWindowMass_quintic :
    ∃ c : ℝ, RiemannResearch.Analysis.ActualZeroOrdinate.cutoff 15 = {criticalPoint c} ∧
      62 / 5 < c ∧ c ≤ 15 ∧
      analyticOrderAt riemannZeta (criticalPoint c) = 1 ∧
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ r ∈ Ico (0 : ℝ) δ,
        0 ≤ regularizedPalmWindowMass n c r ∧
          regularizedPalmWindowMass n c r ≤
            A ^ 2 * modeSymbolSlopeSq n * r ^ 5 / (5 * Real.pi) := by
  obtain ⟨ρ, hcut, hlo, hhi, hline, hm⟩ :=
    RiemannResearch.Analysis.XiFirstOrdinateCertificate.unique_first_ordinate
  have hρ : criticalPoint ρ.im = ρ := by
    apply Complex.ext <;> simp [criticalPoint, hline, Complex.mul_im]
  change (analyticOrderAt riemannZeta ρ).toNat = 1 at hm
  have ht : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro ht
    rw [ht] at hm
    simp at hm
  have ho : analyticOrderAt riemannZeta (criticalPoint ρ.im) = 1 := by
    rw [hρ]
    exact (ENat.natCast_toNat ht).symm.trans (by simp only [hm, Nat.cast_one])
  refine ⟨ρ.im, by rwa [hρ], hlo, hhi, ho, ?_⟩
  simpa [mul_comm Real.pi] using regularizedPalmWindowMass_local_order ρ.im 1 ho

end RiemannResearch.RH.Pareto.MellinFrequency
