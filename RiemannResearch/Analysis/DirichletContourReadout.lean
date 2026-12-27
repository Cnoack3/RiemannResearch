import RiemannResearch.NumberTheory.GRHProgressions.Progression
import RiemannResearch.NumberTheory.GRHProgressions.Residues
import RiemannResearch.NumberTheory.GRHProgressions.Smoothing
import RiemannResearch.NumberTheory.GRHProgressions.ZeroSum
import RiemannResearch.NumberTheory.GRHProgressions.ContourBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact unit-width Dirichlet contour readings

Adapted from GRHProgressions/Progression.lean (the contour proof by
dingpengcheng323-droid, Apache-2.0, goldbach-proofs PR 43,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/7a1ec2d5122a113a8764e1e0af304ed66fea6649).
We keep all residues with their analytic multiplicity and the signed
left vertical integral. No norm upper bound replaces this integral.
-/
noncomputable section
open scoped Topology Interval
open ArithmeticFunction Complex Filter MeasureTheory Set
namespace RiemannResearch.Analysis.DirichletContourReadout
open RiemannResearch.NumberTheory.GRHProgressions
open Goldbach GoldbachSmoothing

variable {q : ℕ} [NeZero q]

structure Exhaustion (χ : DirichletCharacter ℂ q) where
  lo : ℕ → ℝ
  up : ℕ → ℝ
  S : ℕ → Finset ℂ
  lower : Tendsto lo atTop atBot
  upper : Tendsto up atTop atTop
  exact_mem : ∀ j z, z ∈ S j ↔
    z ∈ (Icc (9/20 : ℝ) 2 ×ℂ Icc (lo j) (up j)) ∧ regularizedL χ z = 0

def read (χ : DirichletCharacter ℂ q) (D : Exhaustion χ) (X j : ℕ) : ℂ :=
  let K := kernel (X : ℝ) 1
  let G (z : ℂ) := contourLog χ z * K z
  let vertical := ∫ t : ℝ in D.lo j..D.up j, G (((9/20 : ℝ) : ℂ) + (t : ℂ)*I)
  let residues := ∑ z ∈ D.S j, (analyticOrderNatAt (regularizedL χ) z : ℂ) * K z
  (1 / (2 * Real.pi)) • (vertical + (2 * Real.pi) • (principalFlag χ * K 1 - residues))

def sharp (χ : DirichletCharacter ℂ q) (X : ℕ) :=
  ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) 1 n

set_option maxHeartbeats 3000000 in
-- The rectangle identity expands the analytic remainder and four integrals.
theorem exact_contour (hGRH : GRH) (χ : DirichletCharacter ℂ q) :
    ∃ D : Exhaustion χ, ∀ X : ℕ, 2 ≤ X →
      Tendsto (read χ D X) atTop (𝓝 (sharp χ X)) := by
  classical
  obtain ⟨_A, B, _hA, hB, hBounds⟩ := dirichlet_contour_bounds hGRH uniform_dirichlet_log_control
  obtain ⟨_, hbGood⟩ := hBounds q χ
  let good (u : ℝ) : Prop :=
    (∀ ρ : ℂ, 0 < ρ.re → regularizedL χ ρ = 0 → ρ.im ≠ u) ∧
      ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
        ‖contourLog χ ((σ : ℂ) + (u : ℂ) * I)‖ ≤ B * logHeight q u ^ 2
  obtain ⟨lo, up, _, hSign, hGood, hLoLimit, hUpLimit, hLoAbs, hUpAbs⟩ :=
    exists_height_sequences good hbGood
  choose S hZeros hInside _hReal using
    fun n : ℕ => exists_regularizedL_contourZeros χ hGRH (lo n) (up n)
      (hGood n).1.1 (hGood n).2.1
  let D : Exhaustion χ := ⟨lo, up, S, hLoLimit, hUpLimit, hZeros⟩
  refine ⟨D, ?_⟩
  intro X hX
  let x : ℝ := X
  let h : ℝ := 1
  let K := GoldbachSmoothing.kernel x h
  let F := regularizedL χ
  let δ := principalFlag χ
  let G (z : ℂ) : ℂ := contourLog χ z * K z
  let right (t : ℝ) : ℂ :=
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I)) * K (2 + (t : ℂ) * I)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := by norm_num [h]
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  let zeros (n : ℕ) : ℂ := ∑ ρ ∈ S n, (analyticOrderNatAt F ρ : ℂ) * K ρ
  let leftInt (n : ℕ) :=
    ∫ t : ℝ in lo n..up n, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  let horizontal (u : ℝ) := ∫ σ : ℝ in (9 / 20 : ℝ)..2, G ((σ : ℂ) + (u : ℂ) * I)
  let err (n : ℕ) := I * (horizontal (lo n) - horizontal (up n))
  have hRight (t : ℝ) : G (2 + (t : ℂ) * I) = right t := by
    let s : ℂ := 2 + (t : ℂ) * I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := by
      intro hs
      have e := congrArg Complex.re hs
      rw [hsr, one_re] at e
      norm_num at e
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
      (by rw [hsr]; norm_num)
    change (-logDeriv F s + δ / (s - 1)) * K s =
      (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [logDeriv_regularizedL_eq χ hne hLne]
    ring
  have hRint : Integrable right := GoldbachSmoothing.integrable_twist_vertical χ hx0 hh
  have hHorizLo : Tendsto (fun n => horizontal (lo n)) atTop (𝓝 0) :=
    tendsto_horizontal_kernel_integral_zero hx hh (by norm_num) hq hB.le (contourLog χ) lo
      hLoAbs (Eventually.of_forall fun n => (hGood n).1.2)
  have hHorizUp : Tendsto (fun n => horizontal (up n)) atTop (𝓝 0) :=
    tendsto_horizontal_kernel_integral_zero hx hh (by norm_num) hq hB.le (contourLog χ) up
      hUpAbs (Eventually.of_forall fun n => (hGood n).2.2)
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => I) atTop (𝓝 I)).mul (hHorizLo.sub hHorizUp)
  have hRect (n : ℕ) : (∫ t : ℝ in lo n..up n, right t) =
      leftInt n + (2 * Real.pi) • (δ * K 1 - zeros n) + err n := by
    have hFanalytic : AnalyticOnNhd ℂ F (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) :=
      (analytic_regularizedL χ).mono (subset_univ _)
    have hKanalytic : AnalyticOnNhd ℂ K (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) := by
      refine (GoldbachSmoothing.kernel_analytic hx0 hh).mono ?_
      intro z hz
      exact (by norm_num : (0 : ℝ) < 9 / 20).trans_le hz.1.1
    have hr := rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K (S n) δ
      (by norm_num) (by norm_num) (hSign n).1 (hSign n).2 hFanalytic hKanalytic
      (fun z hz => ⟨fun h => (hZeros n z).2 ⟨hz, h⟩, fun h => ((hZeros n z).1 h).2⟩)
      (fun z hz => ⟨(hInside n z hz).1.1, (hInside n z hz).1.2,
        (hInside n z hz).2.1, (hInside n z hz).2.2⟩)
      (fun z _ => regularizedL_analyticOrder_ne_top χ z) (regularizedL_ne_zero_at_one χ)
    have hr' := right_vertical_integral_of_rect hr
    change (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * I)) = _ at hr'
    have hIntegral : (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        ∫ t : ℝ in lo n..up n, right t := by
      simp only [ofReal_ofNat, hRight]
    rw [hIntegral] at hr'
    simpa only [Complex.real_smul, ofReal_mul, ofReal_ofNat, leftInt, horizontal, err, zeros,
      G, contourLog] using hr'
  have hv := intervalIntegral_tendsto_integral hRint hLoLimit hUpLimit
  have hb := (hv.sub hErr).const_smul (1 / (2 * Real.pi) : ℝ)
  rw [sub_zero] at hb
  rw [sharp, smoothed_twist_eq_vertical χ hx0 (by norm_num : (0:ℝ) < 1)]
  apply hb.congr'
  filter_upwards with j
  change (1 / (2 * Real.pi)) • ((∫ t : ℝ in lo j..up j, right t) - err j) = _
  rw [hRect, add_sub_cancel_right]
  rfl

omit [NeZero q] in
theorem sharp_succ (χ : DirichletCharacter ℂ q) (X : ℕ) :
    sharp χ (X+1) - sharp χ X = twistedCoefficient χ (X+1) := by
  have eq (N : ℕ) : sharp χ N = ∑ n ∈ Finset.range (N+1), twistedCoefficient χ n := by
    unfold sharp
    rw [tsum_eq_sum (s := Finset.range (N+1))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have he := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [cutoff_eq_one (by norm_num) (by exact_mod_cast he), mul_one]
    · intro n hn
      have he : N + 1 ≤ n := le_of_not_gt (mt Finset.mem_range.mpr hn)
      rw [cutoff_eq_zero (by norm_num) (by exact_mod_cast he), mul_zero]
  rw [eq, eq, Finset.sum_range_succ, add_sub_cancel_left]

def site (χ : DirichletCharacter ℂ q) (D : Exhaustion χ) (n j : ℕ) :=
  read χ D n j - read χ D (n-1) j

theorem all_sites (hGRH : GRH) (χ : DirichletCharacter ℂ q) :
    ∃ D : Exhaustion χ, ∀ n : ℕ, 3 ≤ n →
      Tendsto (site χ D n) atTop (𝓝 (χ n * (vonMangoldt n : ℂ))) := by
  obtain ⟨D, hD⟩ := exact_contour hGRH χ
  refine ⟨D, ?_⟩
  rintro (_|n) hn
  · omega
  have hv := (hD (n+1) (by omega)).sub (hD n (by omega))
  rw [sharp_succ] at hv
  exact hv

end RiemannResearch.Analysis.DirichletContourReadout
