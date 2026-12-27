/-
Adapted for RiemannResearch and Lean 4.33.0-rc2 from the Open Conjecture Platform.
Original proof by dingpengcheng323-droid, goldbach-proofs PR #43 (Apache-2.0).
Source of the statements and proofs, with namespace and module changes:
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7a1ec2d5122a113a8764e1e0af304ed66fea6649/lean/Conjectures/Goldbach/GrhProgressionError.lean
-/
import RiemannResearch.NumberTheory.GRHProgressions.Smoothing
import RiemannResearch.NumberTheory.GRHProgressions.Growth
import RiemannResearch.NumberTheory.GRHProgressions.LogDerivative
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the residues at Dirichlet zeros -/

namespace RiemannResearch.NumberTheory.GRHProgressions
open scoped BigOperators Topology
open ArithmeticFunction Asymptotics Complex Filter Finset MeasureTheory Set Metric
noncomputable section

namespace Goldbach

open Complex Set

noncomputable section

def logHeight (q : ℕ) (t : ℝ) : ℝ := Real.log (2 * (q : ℝ) * (2 + |t|))

def contourLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  -logDeriv (regularizedL χ) z + principalFlag χ / (z - 1)

def UniformDirichletLogDerivative (C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t d : ℝ),
    σ ∈ Icc (9 / 20 : ℝ) 2 → 0 < d →
    (∀ ρ : ℂ, 0 < ρ.re → regularizedL χ ρ = 0 → d ≤ ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖) →
    ‖logDeriv (regularizedL χ) ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * logHeight q t * (1 + d⁻¹)

theorem logHeight_ge_one (q : ℕ) [NeZero q] (t : ℝ) : 1 ≤ logHeight q t := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have harg : (4 : ℝ) ≤ 2 * (q : ℝ) * (2 + |t|) := calc
    _ ≤ 2 * (1 : ℝ) * (2 + |t|) := by linarith [abs_nonneg t]
    _ ≤ _ := by gcongr
  exact hlog4.trans (Real.log_le_log (by norm_num) harg)

private theorem logHeight_compare {q : ℕ} [NeZero q] {t u : ℝ} (ht : |t| ≤ |u| + 1) :
    logHeight q t ≤ 2 * logHeight q u := by
  let v : ℝ := 2 * (q : ℝ) * (2 + |u|)
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hv : 2 ≤ v := by
    calc
      _ ≤ 2 * (1 : ℝ) * (2 + |u|) := by linarith [abs_nonneg u]
      _ ≤ _ := by dsimp [v]; gcongr
  have hx : 2 * (q : ℝ) * (2 + |t|) ≤ v ^ 2 := by
    have ht' : 2 + |t| ≤ 2 * (2 + |u|) := by linarith [abs_nonneg u]
    calc
      _ ≤ 2 * (q : ℝ) * (2 * (2 + |u|)) := by gcongr
      _ = 2 * v := by dsimp [v]; ring
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ v by linarith) (show 0 ≤ v - 2 by linarith)]
  have hh := Real.log_le_log (show 0 < 2 * (q : ℝ) * (2 + |t|) by positivity) hx
  rw [Real.log_pow] at hh
  simpa only [logHeight, v, Nat.cast_ofNat] using hh

private theorem norm_flag_pole_le {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℂ} {d : ℝ}
    (hd : 0 < d) (hz : d ≤ ‖z - 1‖) : ‖principalFlag χ / (z - 1)‖ ≤ 1 / d := by
  have hFlag : ‖principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [principalFlag, hχ]
  rw [norm_div]
  exact (div_le_div_of_nonneg_right hFlag (norm_nonneg _)).trans (one_div_le_one_div_of_le hd hz)

set_option maxHeartbeats 6000000 in
theorem contourLog_continuous_left {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hGRH : GRH) : Continuous (fun t : ℝ => contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) := by
  let z (t : ℝ) : ℂ := ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I
  have hcz : Continuous z := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hzr (t : ℝ) : (z t).re = 9 / 20 := by
    simp only [z, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  have hnz (t : ℝ) : regularizedL χ (z t) ≠ 0 := by
    intro hz
    have h := regularizedL_zero_line χ hGRH (by rw [hzr]; norm_num) hz
    rw [hzr] at h
    norm_num at h
  have ho (t : ℝ) : z t - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hh := congrArg Complex.re h
    rw [hzr, one_re] at hh
    norm_num at hh
  apply continuous_iff_continuousAt.mpr
  intro t
  have hF : AnalyticAt ℂ (regularizedL χ) (z t) :=
    analytic_regularizedL χ (z t) (Set.mem_univ _)
  have hLog : AnalyticAt ℂ (logDeriv (regularizedL χ)) (z t) := by
    simpa only [logDeriv, Pi.div_apply] using hF.deriv.div hF (hnz t)
  have hDen : AnalyticAt ℂ (fun w : ℂ => w - 1) (z t) := analyticAt_id.sub analyticAt_const
  have hFlag : AnalyticAt ℂ (fun _ : ℂ => principalFlag χ) (z t) := analyticAt_const
  have hPole : AnalyticAt ℂ (fun w : ℂ => principalFlag χ / (w - 1)) (z t) :=
    hFlag.div hDen (ho t)
  have hContour : AnalyticAt ℂ (contourLog χ) (z t) := hLog.neg.add hPole
  exact hContour.continuousAt.comp (hcz.continuousAt : ContinuousAt z t)

set_option maxHeartbeats 2000000 in
theorem dirichlet_contour_bounds (hGRH : GRH)
    (hLocal : ∃ C : ℝ, 0 < C ∧ UniformDirichletLogDerivative C) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (∀ t : ℝ, ‖contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ A * logHeight q t) ∧
      ∀ T : ℝ, (1 ≤ T ∨ T + 1 ≤ -1) → ∃ u ∈ Icc T (T + 1),
        (∀ ρ : ℂ, 0 < ρ.re → regularizedL χ ρ = 0 → ρ.im ≠ u) ∧
        (∀ σ ∈ Icc (9 / 20 : ℝ) 2,
          ‖contourLog χ ((σ : ℂ) + (u : ℂ) * I)‖ ≤ B * logHeight q u ^ 2) := by
  obtain ⟨C, hC, hLog⟩ := hLocal
  obtain ⟨K, hK, hCount⟩ := uniform_dirichlet_zero_slice hGRH
  refine ⟨21 * C + 2, C * (3 + 4 * K) + 1, by positivity, by positivity, ?_⟩
  intro q _ χ
  constructor
  · intro t
    let z : ℂ := ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I
    have hzr : z.re = 9 / 20 := by simp [z]
    have hDist (ρ : ℂ) (hρ : 0 < ρ.re) (hz : regularizedL χ ρ = 0) :
        (1 / 20 : ℝ) ≤ ‖z - ρ‖ := by
      have h := Complex.re_le_norm (ρ - z)
      rw [sub_re, regularizedL_zero_line χ hGRH hρ hz, hzr, norm_sub_rev] at h
      norm_num at h ⊢
      exact h
    have hPole : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have h := Complex.re_le_norm (1 - z)
      rw [sub_re, one_re, hzr, norm_sub_rev] at h
      linarith
    have hld := hLog q χ (9 / 20) t (1 / 20) (by norm_num) (by norm_num) hDist
    have hpd := norm_flag_pole_le χ (by norm_num) hPole
    have hl := logHeight_ge_one q t
    calc
      _ ≤ ‖logDeriv (regularizedL χ) z‖ + ‖principalFlag χ / (z - 1)‖ := by
        simpa only [contourLog, norm_neg, z] using
          norm_add_le (-logDeriv (regularizedL χ) z) (principalFlag χ / (z - 1))
      _ ≤ C * logHeight q t * (1 + (1 / 20 : ℝ)⁻¹) + 1 / (1 / 2 : ℝ) := add_le_add hld hpd
      _ ≤ _ := by norm_num; nlinarith
  · intro T hT
    let middle := T + 1 / 2
    let Cnt := K * logHeight q middle
    have hCnt : 0 ≤ Cnt := mul_nonneg hK.le (zero_le_one.trans (logHeight_ge_one q middle))
    obtain ⟨hFinit, hN⟩ := hCount q χ middle
    have hF := (analytic_regularizedL χ).mono (subset_univ {z : ℂ | 0 < z.re})
    have hAn := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
      (norm_regularizedL_anchor χ middle))
    obtain ⟨u, hu, hGap⟩ := exists_goodHeight_of_stripCount T Cnt hF hAn hFinit hN
    let d := 1 / (2 * (1 + Cnt))
    have hd : 0 < d := by dsimp [d]; positivity
    have sep (ρ : ℂ) (hρ : 0 < ρ.re) (hZ : regularizedL χ ρ = 0) : d ≤ |u - ρ.im| :=
      hGap ρ hρ (by rw [regularizedL_zero_line χ hGRH hρ hZ]; norm_num) hZ
    refine ⟨u, hu, ?_, ?_⟩
    · intro ρ hρ hZ hEq
      have e := sep ρ hρ hZ
      rw [hEq, sub_self, abs_zero] at e
      exact (not_le_of_gt hd) e
    · intro σ hσ
      let z : ℂ := (σ : ℂ) + (u : ℂ) * I
      have huAbs : 1 ≤ |u| := by
        rcases hT with ht | ht
        · have hu1 := ht.trans hu.1
          rwa [abs_of_nonneg (by linarith)]
        · have hu1 := hu.2.trans ht
          rw [abs_of_nonpos (by linarith)]
          linarith
      have hdist (ρ : ℂ) (hρ : 0 < ρ.re) (hZ : regularizedL χ ρ = 0) : d ≤ ‖z - ρ‖ :=
        (sep ρ hρ hZ).trans (by simpa [z] using Complex.abs_im_le_norm (z - ρ))
      have hPole : 1 ≤ ‖z - 1‖ := huAbs.trans
        (by simpa [z] using Complex.abs_im_le_norm (z - 1))
      have hdiff : |middle - u| ≤ 1 / 2 :=
        abs_le.mpr ⟨by dsimp [middle]; linarith [hu.2], by dsimp [middle]; linarith [hu.1]⟩
      have hmabs : |middle| ≤ |u| + 1 := calc
        _ = |(middle - u) + u| := by rw [sub_add_cancel]
        _ ≤ |middle - u| + |u| := abs_add_le _ _
        _ ≤ _ := by linarith
      have hB : Cnt ≤ 2 * K * logHeight q u := calc
        _ ≤ K * (2 * logHeight q u) := mul_le_mul_of_nonneg_left (logHeight_compare hmabs) hK.le
        _ = _ := by ring
      have hInv : 1 + d⁻¹ = 3 + 2 * Cnt := by dsimp [d]; rw [one_div, inv_inv]; ring
      have hl := logHeight_ge_one q u
      have hFactor : 1 + d⁻¹ ≤ (3 + 4 * K) * logHeight q u := by
        rw [hInv]
        nlinarith only [hB, hl]
      have hSq : 1 ≤ logHeight q u ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ logHeight q u - 1 by linarith)
          (show 0 ≤ logHeight q u by linarith)]
      have hld := hLog q χ σ u d hσ hd hdist
      have hpd := norm_flag_pole_le χ (by norm_num) hPole
      calc
        _ ≤ ‖logDeriv (regularizedL χ) z‖ + ‖principalFlag χ / (z - 1)‖ := by
          simpa only [contourLog, norm_neg, z] using
            norm_add_le (-logDeriv (regularizedL χ) z) (principalFlag χ / (z - 1))
        _ ≤ C * logHeight q u * (1 + d⁻¹) + 1 / 1 := add_le_add hld hpd
        _ ≤ C * logHeight q u * ((3 + 4 * K) * logHeight q u) + 1 / 1 :=
          (add_le_add (mul_le_mul_of_nonneg_left hFactor
            (mul_nonneg hC.le (zero_le_one.trans hl))) le_rfl)
        _ ≤ _ := by nlinarith only [hSq]

end

end Goldbach

namespace Goldbach

open Complex DirichletCharacter MeromorphicOn Set

/-- The regularized Dirichlet L-function is nonzero at one. -/
theorem regularizedL_ne_zero_at_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    regularizedL χ 1 ≠ 0 := by
  by_cases hχ : χ = 1
  · simpa only [regularizedL, hχ, ite_true] using LFunctionTrivChar₁_apply_one_ne_zero q
  · simpa only [regularizedL, hχ, ite_false] using LFunction_apply_one_ne_zero hχ

/-- The anchor gives finite order of the regularized L-function at every complex point. -/
theorem regularizedL_analyticOrder_ne_top {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) : analyticOrderAt (regularizedL χ) z ≠ ⊤ := by
  let c : ℂ := ⟨2, 0⟩
  have hC : regularizedL χ c ≠ 0 := norm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (norm_regularizedL_anchor χ 0))
  have hOrderC : analyticOrderAt (regularizedL χ) c ≠ ⊤ := by
    rw [((analytic_regularizedL χ) c (mem_univ c)).analyticOrderAt_eq_zero.mpr hC]
    exact ENat.zero_ne_top
  exact (analytic_regularizedL χ).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ c) (mem_univ z) hOrderC

theorem regularizedL_analyticOrderNatAt_pos_iff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) :
    0 < analyticOrderNatAt (regularizedL χ) z ↔ regularizedL χ z = 0 := by
  constructor
  · intro h
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  · intro h
    apply Nat.pos_of_ne_zero
    intro hzero
    apply ((analytic_regularizedL χ) z (mem_univ z)).analyticOrderAt_ne_zero.mpr h
    rw [← Nat.cast_analyticOrderNatAt (regularizedL_analyticOrder_ne_top χ z), hzero, Nat.cast_zero]

theorem regularizedL_divisor_apply {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    divisor (regularizedL χ) U z = (analyticOrderNatAt (regularizedL χ) z : ℤ) := by
  rw [((analytic_regularizedL χ).mono (subset_univ U)).divisor_apply hz,
    ← Nat.cast_analyticOrderNatAt (regularizedL_analyticOrder_ne_top χ z),
    ENat.map_natCast, WithTop.untop₀_coe]

/-- The zeros of the regularized L-function on the closed contour rectangle form a finite
family. GRH and the choice of horizontal heights place every such zero strictly inside. -/
theorem exists_regularizedL_contourZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hGRH : GRH) (lower upper : ℝ)
    (hLower : ∀ z : ℂ, 0 < z.re → regularizedL χ z = 0 → z.im ≠ lower)
    (hUpper : ∀ z : ℂ, 0 < z.re → regularizedL χ z = 0 → z.im ≠ upper) :
    ∃ S : Finset ℂ,
      (∀ z : ℂ, z ∈ S ↔ z ∈ (Icc (9 / 20 : ℝ) 2 ×ℂ Icc lower upper) ∧ regularizedL χ z = 0) ∧
      (∀ z ∈ S, z ∈ (Ioo (9 / 20 : ℝ) 2 ×ℂ Ioo lower upper)) ∧
      (∀ z ∈ S, 0 < z.re ∧ regularizedL χ z = 0) := by
  classical
  let rectangle : Set ℂ := Icc (9 / 20 : ℝ) 2 ×ℂ Icc lower upper
  let zeros : Set ℂ := {z | z ∈ rectangle ∧ regularizedL χ z = 0}
  have hCompact : IsCompact rectangle := isCompact_Icc.reProdIm isCompact_Icc
  have hSupportFinite := (divisor (regularizedL χ) rectangle).finiteSupport hCompact
  have hFinite : zeros.Finite := by
    apply hSupportFinite.subset
    intro z hz
    change divisor (regularizedL χ) rectangle z ≠ 0
    rw [regularizedL_divisor_apply χ hz.1]
    exact_mod_cast ((regularizedL_analyticOrderNatAt_pos_iff χ z).mpr hz.2).ne'
  let S := hFinite.toFinset
  have hPos (z : ℂ) (hz : z ∈ S) : 0 < z.re ∧ regularizedL χ z = 0 := by
    have hmem := hFinite.mem_toFinset.mp hz
    exact ⟨(by norm_num : (0 : ℝ) < 9 / 20).trans_le (mem_reProdIm.mp hmem.1).1.1, hmem.2⟩
  refine ⟨S, fun z ↦ hFinite.mem_toFinset, ?_, hPos⟩
  intro z hz
  have hmem := hFinite.mem_toFinset.mp hz
  have him := (mem_reProdIm.mp hmem.1).2
  have hzPos := hPos z hz
  have hre := regularizedL_zero_line χ hGRH hzPos.1 hzPos.2
  apply mem_reProdIm.mpr
  refine ⟨?_, ?_⟩
  · change (9 / 20 : ℝ) < z.re ∧ z.re < 2
    rw [hre]
    norm_num
  · exact ⟨lt_of_le_of_ne him.1 (hLower z hzPos.1 hzPos.2).symm,
      lt_of_le_of_ne him.2 (hUpper z hzPos.1 hzPos.2)⟩

end Goldbach

namespace Goldbach

private theorem one_le_log_four_for_tail : (1 : ℝ) ≤ Real.log 4 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := calc
    _ = 1 - (2 : ℝ)⁻¹ := by norm_num
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    convert Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) using 1
    norm_num
  linarith only [hlog2, hlog4]

/-- The summand is dominated by twice the drop of the discrete antiderivative. -/
private theorem log_tail_step {q j : ℝ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    Real.log (2 * q * (j + 1)) / j ^ 2 ≤
      2 * ((Real.log (2 * q * j) + 2) / j - (Real.log (2 * q * (j + 1)) + 2) / (j + 1)) := by
  have hq₀ : 0 < q := by linarith only [hq]
  have hj₀ : 0 < j := by linarith only [hj]
  have hNext₀ : 0 < j + 1 := by linarith only [hj]
  let L := Real.log (2 * q * j)
  let Lnext := Real.log (2 * q * (j + 1))
  have hJump : Lnext - L ≤ 1 / j := by
    have hRatio : (2 * q * (j + 1)) / (2 * q * j) = (j + 1) / j := by
      field_simp [hq₀.ne', hj₀.ne']
    dsimp [L, Lnext]
    rw [← Real.log_div (by positivity) (by positivity), hRatio]
    calc
      _ ≤ (j + 1) / j - 1 := Real.log_le_sub_one_of_pos (div_pos hNext₀ hj₀)
      _ = _ := by field_simp [hj₀.ne']; ring
  have hJumpOne : Lnext - L ≤ 1 := hJump.trans ((div_le_one hj₀).mpr hj)
  have hScaledJump : (Lnext - L) * j ≤ 1 := (le_div_iff₀ hj₀).mp hJump
  have hNumerator : Lnext ≤ (L + 2) * (j + 1) - j * (Lnext + 2) := by
    nlinarith only [hJumpOne, hScaledJump]
  have hDrop : Lnext / (j * (j + 1)) ≤ (L + 2) / j - (Lnext + 2) / (j + 1) := calc
    _ ≤ ((L + 2) * (j + 1) - j * (Lnext + 2)) / (j * (j + 1)) :=
      div_le_div_of_nonneg_right hNumerator (mul_pos hj₀ hNext₀).le
    _ = _ := (div_sub_div (L + 2) (Lnext + 2) hj₀.ne' hNext₀.ne').symm
  have hNextLog : 0 ≤ Lnext := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith only [hq]) (by linarith only [hj]))
  have hDen : j * (j + 1) ≤ 2 * j ^ 2 := calc
    _ ≤ j * (2 * j) := mul_le_mul_of_nonneg_left (by linarith only [hj]) hj₀.le
    _ = _ := by ring
  change Lnext / j ^ 2 ≤ 2 * ((L + 2) / j - (Lnext + 2) / (j + 1))
  calc
    _ = (2 * Lnext) / (2 * j ^ 2) := by field_simp [hj₀.ne']
    _ ≤ (2 * Lnext) / (j * (j + 1)) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hNextLog) (mul_pos hj₀ hNext₀) hDen
    _ = 2 * (Lnext / (j * (j + 1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDrop (by norm_num)

/-- The finite tail of `log(2q(k+2))/(k+1)^2` is bounded uniformly in its upper endpoint. -/
theorem log_tail_Icc_le {q : ℝ} (hq : 1 ≤ q) (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ k ∈ Finset.Icc N M, Real.log (2 * q * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ≤
      6 * Real.log (2 * q * ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
  let F (k : ℕ) := (Real.log (2 * q * ((k : ℝ) + 1)) + 2) / ((k : ℝ) + 1)
  have hstep (k : ℕ) : Real.log (2 * q * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2 ≤
      2 * (F k - F (k + 1)) := by
    have hj : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      linarith only [(by positivity : (0 : ℝ) ≤ (k : ℝ))]
    simpa only [F, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      log_tail_step hq hj
  have hTel : (∑ k ∈ Finset.Icc N M, (F k - F (k + 1))) = F N - F (M + 1) := by
    simpa only [neg_sub_neg] using Finset.sum_Icc_sub hNM (fun k ↦ -F k)
  have hFend : 0 ≤ F (M + 1) := by
    have hDen : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) + 1 := by
      linarith only [(by positivity : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ))]
    have hLog : 0 ≤ Real.log (2 * q * (((M + 1 : ℕ) : ℝ) + 1)) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (by linarith only [hq]) hDen)
    dsimp [F]
    exact div_nonneg (add_nonneg hLog (by norm_num)) (by positivity)
  have hDenN : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hNR]
  have hArgN : (4 : ℝ) ≤ 2 * q * ((N : ℝ) + 1) := calc
    _ = 2 * 2 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith only [hq]) hDenN (by norm_num) (by linarith only [hq])
  have hLogN : 1 ≤ Real.log (2 * q * ((N : ℝ) + 1)) :=
    one_le_log_four_for_tail.trans (Real.log_le_log (by norm_num) hArgN)
  calc
    _ ≤ ∑ k ∈ Finset.Icc N M, 2 * (F k - F (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = 2 * (F N - F (M + 1)) := by rw [← Finset.mul_sum, hTel]
    _ ≤ 2 * F N := mul_le_mul_of_nonneg_left (sub_le_self _ hFend) (by norm_num)
    _ = (2 * (Real.log (2 * q * ((N : ℝ) + 1)) + 2)) / ((N : ℝ) + 1) := by
      dsimp [F]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hLogN]) (by positivity)

/-- A logarithmic upper bound on each weight gives the same uniform finite tail estimate. -/
theorem weighted_log_tail_Icc_le {q K : ℝ} (hq : 1 ≤ q) (hK : 0 ≤ K)
    (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (w : ℕ → ℝ)
    (hw : ∀ k ∈ Finset.Icc N M, w k ≤ K * Real.log (2 * q * ((k : ℝ) + 2))) :
    (∑ k ∈ Finset.Icc N M, w k / ((k : ℝ) + 1) ^ 2) ≤
      6 * K * Real.log (2 * q * ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
  calc
    _ ≤ ∑ k ∈ Finset.Icc N M, (K * Real.log (2 * q * ((k : ℝ) + 2))) / ((k : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right (hw k hk) (sq_nonneg _)
    _ = K * (∑ k ∈ Finset.Icc N M, Real.log (2 * q * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) := by
      rw [Finset.mul_sum]
      simp only [mul_div_assoc]
    _ ≤ K * (6 * Real.log (2 * q * ((N : ℝ) + 1)) / ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (log_tail_Icc_le hq N M hN hNM) hK
    _ = _ := by ring

end Goldbach

namespace Goldbach

private theorem half_bucket_le_norm {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re) :
    ((Nat.floor |s.im| : ℝ) + 1) / 2 ≤ ‖s‖ := by
  let k := Nat.floor |s.im|
  change ((k : ℝ) + 1) / 2 ≤ ‖s‖
  have hhalf := hre.trans (Complex.re_le_norm s)
  have hfloor : (k : ℝ) ≤ ‖s‖ :=
    (Nat.floor_le (abs_nonneg _)).trans (Complex.abs_im_le_norm s)
  by_cases hk : k = 0
  · simpa only [hk, Nat.cast_zero, zero_add] using hhalf
  · have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    linarith only [hk₁, hfloor]

private theorem sqrt_le_self_for_smoothing {x : ℝ} (hx : 2 ≤ x) : Real.sqrt x ≤ x := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith only [hx], ?_⟩
  nlinarith only [hx, sq_nonneg (x - 1)]

/-- Pointwise linear and quadratic decay in the absolute-height bucket of a critical-line zero. -/
theorem norm_smoothed_kernel_le_bucket {x : ℝ} (hx : 2 ≤ x) {s : ℂ}
    (hre : s.re = 1 / 2) :
    let k := Nat.floor |s.im|
    ‖GoldbachSmoothing.kernel x (Real.sqrt x) s‖ ≤ 4 * Real.sqrt x / ((k : ℝ) + 1) ∧
    ‖GoldbachSmoothing.kernel x (Real.sqrt x) s‖ ≤ 20 * x / ((k : ℝ) + 1) ^ 2 := by
  intro k
  let h := Real.sqrt x
  let d := ((k : ℝ) + 1) / 2
  have hx₀ : 0 < x := by linarith only [hx]
  have hh : 0 < h := Real.sqrt_pos.mpr hx₀
  have hhSq : h ^ 2 = x := Real.sq_sqrt hx₀.le
  have hSelf : h ≤ x := sqrt_le_self_for_smoothing hx
  have hd : 0 < d := by dsimp [d]; positivity
  have hSqrtSum : Real.sqrt (x + h) ≤ 2 * h := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [hx, hSelf, hhSq]
  have hsDen : d ≤ ‖s‖ := half_bucket_le_norm (le_of_eq hre.symm)
  have hsNextDen : d ≤ ‖s + 1‖ := by
    have hreNext : (1 / 2 : ℝ) ≤ (s + 1).re := by
      rw [Complex.add_re, Complex.one_re, hre]
      norm_num
    simpa only [d, k, Complex.add_im, Complex.one_im, add_zero] using
      half_bucket_le_norm hreNext
  have hks : ‖GoldbachSmoothing.kernel x h s‖ ≤ Real.sqrt (x + h) / ‖s‖ := by
    have hs : 0 < s.re := by rw [hre]; norm_num
    simpa only [hre, ← Real.sqrt_eq_rpow] using GoldbachSmoothing.norm_kernel_le hx₀ hh hs
  constructor
  · calc
      _ ≤ Real.sqrt (x + h) / ‖s‖ := hks
      _ ≤ 2 * h / ‖s‖ := div_le_div_of_nonneg_right hSqrtSum (norm_nonneg _)
      _ ≤ 2 * h / d := div_le_div_of_nonneg_left (by positivity) hd hsDen
      _ = _ := by dsimp [d]; rw [div_div_eq_mul_div]; ring
  · have hPowSum : (x + h) ^ ((1 / 2 : ℝ) + 1) + x ^ ((1 / 2 : ℝ) + 1) ≤ 5 * x * h := calc
      _ = Real.sqrt (x + h) * (x + h) + h * x := by
        rw [Real.rpow_add_one (add_pos hx₀ hh).ne', Real.rpow_add_one hx₀.ne', ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow]
      _ ≤ (2 * h) * (2 * x) + h * x :=
        (add_le_add (mul_le_mul hSqrtSum (by linarith only [hSelf])
          (by positivity) (by positivity)) le_rfl)
      _ = _ := by ring
    have hDen : h * d ^ 2 ≤ h * ‖s‖ * ‖s + 1‖ := calc
      h * d ^ 2 = h * (d * d) := by rw [pow_two]
      _ ≤ h * (‖s‖ * ‖s + 1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsDen hsNextDen hd.le (norm_nonneg _)) hh.le
      _ = _ := by ring
    calc
      _ ≤ ((x + h) ^ ((1 / 2 : ℝ) + 1) + x ^ ((1 / 2 : ℝ) + 1)) /
          (h * ‖s‖ * ‖s + 1‖) := by
        simpa only [hre] using GoldbachSmoothing.norm_kernel_le_tail hx₀ hh (s := s)
      _ ≤ (5 * x * h) / (h * ‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right hPowSum (by positivity)
      _ ≤ (5 * x * h) / (h * d ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
      _ = _ := by
        have hk₀ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        dsimp [d]
        field_simp [hh.ne', hk₀.ne']
        ring

/-- A finite smoothed zero contribution is uniformly bounded given logarithmic mass in each
absolute-height bucket. The weights can be the orders of vanishing of the zeros. -/
theorem smoothed_zero_sum_le {q x K : ℝ} (hq : 1 ≤ q) (hx : 2 ≤ x) (hK : 0 ≤ K)
    (S : Finset ℂ) (m : ℂ → ℝ) (hm : ∀ s ∈ S, 0 ≤ m s)
    (hre : ∀ s ∈ S, s.re = 1 / 2)
    (hbuckets : ∀ k : ℕ,
      (∑ s ∈ S.filter (fun s ↦ Nat.floor |s.im| = k), m s) ≤
        K * Real.log (2 * q * ((k : ℝ) + 2))) :
    (∑ s ∈ S, m s * ‖GoldbachSmoothing.kernel x (Real.sqrt x) s‖) ≤
      256 * K * Real.sqrt x * Real.log (2 * q * x) ^ 2 := by
  classical
  let h := Real.sqrt x
  let N := Nat.floor h
  let height (s : ℂ) := Nat.floor |s.im|
  let M := max N (S.sup height)
  let mass (k : ℕ) := ∑ s ∈ S.filter (fun s ↦ height s = k), m s
  let weight (k : ℕ) : ℝ :=
    if k < N then 4 * h / ((k : ℝ) + 1) else 20 * x / ((k : ℝ) + 1) ^ 2
  let L := Real.log (2 * q * x)
  have hx₀ : 0 < x := by linarith only [hx]
  have hq₀ : 0 < q := by linarith only [hq]
  have hh : 0 < h := Real.sqrt_pos.mpr hx₀
  have hh₁ : 1 ≤ h := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hx₀.le).mpr
    norm_num
    linarith only [hx]
  have hhLe : h ≤ x := sqrt_le_self_for_smoothing hx
  have hN : 1 ≤ N := (Nat.one_le_floor_iff h).mpr hh₁
  have hNLe : (N : ℝ) ≤ x := (Nat.floor_le hh.le).trans hhLe
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hN)
  have hNM : N ≤ M := le_max_left _ _
  have hBUpper : ∀ k : ℕ, mass k ≤ K * Real.log (2 * q * ((k : ℝ) + 2)) := hbuckets
  have hFourW : (4 : ℝ) ≤ 2 * q * x := calc
    _ = 2 * 2 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith only [hq]) hx (by norm_num) (by positivity)
  have hOneL : 1 ≤ L := by
    have hTwo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hTwo
    have hFour : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [hTwo]
    exact hFour.trans (Real.log_le_log (by norm_num) hFourW)
  have hL₀ : 0 ≤ L := zero_le_one.trans hOneL
  have hLsq : L ≤ L ^ 2 := by
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOneL hL₀
  have hLog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith only [hFourW])
  have hLogScaled {y : ℝ} (hy₀ : 0 < y) (hy : y ≤ 2 * x) : Real.log (2 * q * y) ≤ 2 * L := calc
    _ ≤ Real.log (2 * q * (2 * x)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = Real.log 2 + L := by
      rw [show 2 * q * (2 * x) = 2 * (2 * q * x) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    _ ≤ _ := by linarith only [hLog2]
  have hLowLog (k : ℕ) (hk : k < N) : Real.log (2 * q * ((k : ℝ) + 2)) ≤ 2 * L := by
    have hkR : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    exact hLogScaled (by positivity) (by linarith only [hNLe, hkR, hx])
  have hLogN : Real.log (N : ℝ) ≤ L :=
    Real.log_le_log hNpos (hNLe.trans (le_mul_of_one_le_left hx₀.le (by linarith only [hq])))
  have hHarmonic : (harmonic N : ℝ) ≤ 2 * L :=
    (harmonic_le_one_add_log N).trans (by linarith only [hLogN, hOneL])
  have hHarmonicEq : (harmonic N : ℝ) = ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    simp only [Nat.cast_add, Nat.cast_one, one_div]
  have hLow : (∑ k ∈ Finset.range N, mass k * (4 * h / ((k : ℝ) + 1))) ≤ 16 * K * h * L ^ 2 := calc
    _ ≤ ∑ k ∈ Finset.range N, (K * (2 * L)) * (4 * h / ((k : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (hBUpper k).trans (mul_le_mul_of_nonneg_left (hLowLog k (Finset.mem_range.mp hk)) hK)
    _ = (8 * K * h * L) * (harmonic N : ℝ) := by
      rw [hHarmonicEq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (8 * K * h * L) * (2 * L) := mul_le_mul_of_nonneg_left hHarmonic (by positivity)
    _ = _ := by ring
  let LN := Real.log (2 * q * ((N : ℝ) + 1))
  have hLN₀ : 0 ≤ LN := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [hq])
    (by linarith only [(by positivity : (0 : ℝ) ≤ (N : ℝ))]))
  have hLN : LN ≤ 2 * L := hLogScaled (by positivity) (by linarith only [hNLe, hx])
  have hXdiv : x / ((N : ℝ) + 1) ≤ h := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr
    calc
      x = h * h := (Real.mul_self_sqrt hx₀.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one h).le hh.le
  have hHigh : (∑ k ∈ Finset.Icc N M, mass k * (20 * x / ((k : ℝ) + 1) ^ 2)) ≤
      240 * K * h * L ^ 2 := calc
    _ = (20 * x) * (∑ k ∈ Finset.Icc N M, mass k / ((k : ℝ) + 1) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (20 * x) * (6 * K * LN / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left
      (weighted_log_tail_Icc_le hq hK N M hN hNM mass fun k _ ↦ hBUpper k) (by positivity)
    _ = 120 * K * (x / ((N : ℝ) + 1)) * LN := by ring
    _ ≤ 120 * K * h * LN :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXdiv (by positivity)) hLN₀
    _ ≤ (120 * K * h) * (2 * L) := mul_le_mul_of_nonneg_left hLN (by positivity)
    _ = (240 * K * h) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLsq (by positivity)
  have hMaps : ∀ s ∈ S, height s ∈ Finset.range (M + 1) := by
    intro s hs
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := height) hs).trans (le_max_right _ _))
  have hSplit : (∑ k ∈ Finset.range (M + 1), mass k * weight k) =
      (∑ k ∈ Finset.range N, mass k * (4 * h / ((k : ℝ) + 1))) +
        (∑ k ∈ Finset.Icc N M, mass k * (20 * x / ((k : ℝ) + 1) ^ 2)) := by
    have hIco : Finset.Ico N M.succ = Finset.Icc N M := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ mass k * weight k) (Nat.le_succ_of_le hNM),
      hIco]
    congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ by simp only [weight, if_pos (Finset.mem_range.mp hk)]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [weight, if_neg (not_lt_of_ge (Finset.mem_Icc.mp hk).1)]
  change (∑ s ∈ S, m s * ‖GoldbachSmoothing.kernel x h s‖) ≤ 256 * K * h * L ^ 2
  calc
    _ ≤ ∑ s ∈ S, m s * weight (height s) := by
      refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (hm s hs)
      have hTerm := norm_smoothed_kernel_le_bucket hx (hre s hs)
      by_cases hk : height s < N
      · simpa only [weight, if_pos hk] using hTerm.1
      · simpa only [weight, if_neg hk] using hTerm.2
    _ = ∑ k ∈ Finset.range (M + 1),
        ∑ s ∈ S.filter (fun s ↦ height s = k), m s * weight (height s) :=
      (Finset.sum_fiberwise_of_maps_to hMaps (fun s ↦ m s * weight (height s))).symm
    _ = ∑ k ∈ Finset.range (M + 1), mass k * weight k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold mass
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    _ = _ := hSplit
    _ ≤ 16 * K * h * L ^ 2 + 240 * K * h * L ^ 2 := add_le_add hLow hHigh
    _ = _ := by ring

end Goldbach

namespace Goldbach

open Complex Set
open scoped BigOperators

theorem uniform_smoothed_dirichlet_residues (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (x : ℝ) (S : Finset ℂ), 2 ≤ x →
      (∀ ρ ∈ S, 0 < ρ.re ∧ regularizedL χ ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt (regularizedL χ) ρ : ℂ) *
          GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ ≤
        D * Real.sqrt x * Real.log (2 * (q : ℝ) * x) ^ 2 := by
  classical
  obtain ⟨K, hK, hCount⟩ := uniform_dirichlet_zero_slice hGRH
  refine ⟨1024 * K, by positivity, ?_⟩
  intro q _ χ x S hx hS
  let F := regularizedL χ
  let m (z : ℂ) : ℝ := analyticOrderNatAt F z
  have hm (z : ℂ) : 0 ≤ m z := by dsimp [m]; positivity
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLine : ∀ ρ ∈ S, ρ.re = 1 / 2 := fun ρ hρ =>
    regularizedL_zero_line χ hGRH (hS ρ hρ).1 (hS ρ hρ).2
  have hCount' (t : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F t), m ρ) ≤
        K * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
    obtain ⟨hfin, hbound⟩ := hCount q χ t
    let zeros := hfin.toFinset
    have hSub : S.filter (fun ρ => ρ ∈ criticalZeroSlice F t) ⊆ zeros := by
      intro ρ hρ
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hρ).2
    have hSupp : Function.support ((criticalZeroSlice F t).indicator m) ⊆ (zeros : Set ℂ) := by
      intro ρ hρ
      apply hfin.mem_toFinset.mpr
      by_contra hn
      exact hρ (indicator_of_notMem hn _)
    have hEq : (∑ᶠ ρ : ℂ, (criticalZeroSlice F t).indicator m ρ) = ∑ ρ ∈ zeros, m ρ := by
      rw [finsum_eq_sum_of_support_subset _ hSupp]
      exact Finset.sum_congr rfl fun ρ hρ => indicator_of_mem (hfin.mem_toFinset.mp hρ) _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun ρ _ _ => hm ρ)).trans
      (hEq.symm.le.trans hbound)
  have hBucket (k : ℕ) : (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im| = k), m ρ) ≤
      (4 * K) * Real.log (2 * (q : ℝ) * ((k : ℝ) + 2)) := by
    let t : ℝ := (k : ℝ) + 1 / 2
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hincl (ρ : ℂ) (hρ : ρ ∈ S) (hk : Nat.floor |ρ.im| = k) :
        ρ ∈ criticalZeroSlice F t ∨ ρ ∈ criticalZeroSlice F (-t) := by
      have hlo := Nat.floor_le (abs_nonneg ρ.im)
      have hhi := Nat.lt_floor_add_one |ρ.im|
      rw [hk] at hlo hhi
      have hre := hLine ρ hρ
      have hpos := (hS ρ hρ).1
      have hlt : ρ.re < 1 := by linarith
      have hz := (hS ρ hρ).2
      by_cases hsign : 0 ≤ ρ.im
      · left
        rw [abs_of_nonneg hsign] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
      · right
        rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
    have hsplit : (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im| = k), m ρ) ≤
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F t), m ρ) +
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F (-t)), m ρ) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hnneg (p : Prop) [Decidable p] : 0 ≤ (if p then m ρ else 0) := by
        split
        · exact hm ρ
        · exact le_rfl
      by_cases hk : Nat.floor |ρ.im| = k
      · rcases hincl ρ hρ hk with hp | hn
        · simp only [hk, ite_true, hp]
          exact le_add_of_nonneg_right (hnneg _)
        · simp only [hk, ite_true, hn]
          exact le_add_of_nonneg_left (hnneg _)
      · simp only [hk, ite_false]
        exact add_nonneg (hnneg _) (hnneg _)
    let U : ℝ := 2 * (q : ℝ) * ((k : ℝ) + 2)
    have hU : 2 ≤ U := by
      have k0 : (0 : ℝ) ≤ k := by positivity
      calc
        _ ≤ 2 * (1 : ℝ) * ((k : ℝ) + 2) := by linarith
        _ ≤ _ := by dsimp [U]; gcongr
    have hArg : 2 * (q : ℝ) * (2 + |t|) ≤ U ^ 2 := by
      rw [abs_of_nonneg ht]
      have h0 : 2 + t ≤ 2 * ((k : ℝ) + 2) := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        _ ≤ 2 * (q : ℝ) * (2 * ((k : ℝ) + 2)) := by gcongr
        _ = 2 * U := by dsimp [U]; ring
        _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ U by linarith) (show 0 ≤ U - 2 by linarith)]
    have hlog := Real.log_le_log (show 0 < 2 * (q : ℝ) * (2 + |t|) by positivity) hArg
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hs := hsplit.trans (add_le_add (hCount' t) (hCount' (-t)))
    rw [abs_neg] at hs
    change _ ≤ (4 * K) * Real.log U
    have htBound := mul_le_mul_of_nonneg_left hlog hK.le
    exact hs.trans ((add_le_add htBound htBound).trans_eq (by ring))
  calc
    _ ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt F ρ : ℂ) * GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ :=
      norm_sum_le _ _
    _ = ∑ ρ ∈ S, m ρ * ‖GoldbachSmoothing.kernel x (Real.sqrt x) ρ‖ := by
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp [m]
    _ ≤ 256 * (4 * K) * Real.sqrt x * Real.log (2 * (q : ℝ) * x) ^ 2 :=
      smoothed_zero_sum_le hq hx (by positivity) S m (fun ρ _ => hm ρ) hLine hBucket
    _ = _ := by ring

end Goldbach

end
end RiemannResearch.NumberTheory.GRHProgressions
