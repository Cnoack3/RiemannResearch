import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolving individual multiplicities by prime sums in the half-plane of absolute convergence

The explicit formula is the project's Zeta23.XiPrime.ZeroFree real logarithmic
derivative formula. Mathlib supplies the von Mangoldt Dirichlet series.
The divided differences below use distinct widths in [1,2]. Each finite row
has a positive spectral kernel under RH. The upper bound below two at
every center is a separate open arithmetic assertion.
-/

noncomputable section
open Filter Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LiCriterion (NontrivialZero)
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeMultiplicity

def point (a y : ℝ) : ℂ := ⟨1 / 2 + a, y⟩

/-- Only the gamma and rational terms and an absolutely convergent
von Mangoldt series are used when a > 1/2. -/
def prime (a y : ℝ) : ℝ :=
  a * (Lfn (point a y) - LSeries (fun n => (Λ n : ℂ)) (point a y)).re

theorem prime_summable {a : ℝ} (ha : 1 / 2 < a) (y : ℝ) :
    LSeriesSummable (fun n => (Λ n : ℂ)) (point a y) :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt (by change 1 < 1 / 2 + a; linarith)

def kernel (a d : ℝ) := a ^ 2 / (a ^ 2 + d ^ 2)

theorem prime_sum (rh : RiemannHypothesis) {a : ℝ} (ha : 1 / 2 < a) (y : ℝ) :
    HasSum (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) * kernel a (y - ρ.val.im)) (prime a y) := by
  have hs : 1 < (point a y).re := by change 1 < 1 / 2 + a; linarith
  have h1 : point a y ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    exact lt_irrefl _ hs
  have hz : riemannZeta (point a y) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hx : xi (point a y) ≠ 0 := fun e => hz ((xi_eq_zero_iff _).mp e).1
  have he : Lfn (point a y) - LSeries (fun n => (Λ n : ℂ)) (point a y) =
      logDeriv xi (point a y) := by
    rw [logDeriv_xi_eq (by linarith) h1 hz,
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      logDeriv_apply]
    ring
  rw [prime, he, re_logDeriv_xi_eq_tsum hx]
  refine ((summable_re_one_div hx).hasSum.mul_left a).congr_fun ?_
  intro ρ
  simp [point, Complex.normSq_apply, RH_implies_on_line rh ρ.property, kernel, pow_two]
  ring

def width (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

theorem width_bounds (n : ℕ) : 1 < width n ∧ width n ≤ 2 := by
  have h : 0 < (n : ℝ) + 1 := by positivity
  have hb : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  unfold width
  constructor <;> linarith [one_div_pos.mpr h]

private theorem width_step (n : ℕ) : width (n + 1) < width n := by
  unfold width
  push_cast
  have ht : 1 / ((n : ℝ) + 1 + 1) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- A divided difference of prime-side quantities. Only a < width n is needed. -/
def row : ℕ → ℝ → ℝ → ℝ
  | 0, a, y => prime a y
  | n + 1, a, y =>
    ((width (n + 1)) ^ 2 * row n a y - a ^ 2 * row n (width (n + 1)) y) /
      ((width (n + 1)) ^ 2 - a ^ 2)

def window : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, d => window n d * kernel (width (n + 1)) d

private theorem divided {a b : ℝ} (ha : 0 < a) (hab : a < b) (d c : ℝ) :
    (b ^ 2 * (c * kernel a d) - a ^ 2 * (c * kernel b d)) / (b ^ 2 - a ^ 2) =
      c * kernel b d * kernel a d := by
  have hb : 0 < b := ha.trans hab
  have h : 0 < b ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hab)
  unfold kernel
  field_simp
  ring

def term (n : ℕ) (a y : ℝ) (ρ : NontrivialZero) : ℝ :=
  (zeroMult ρ.val : ℝ) * window n (y - ρ.val.im) * kernel a (y - ρ.val.im)

theorem row_sum (rh : RiemannHypothesis) (n : ℕ) {a : ℝ}
    (ha : 1 / 2 < a) (hb : a < width n) (y : ℝ) :
    HasSum (term n a y) (row n a y) := by
  induction n generalizing a with
  | zero =>
    rw [row]
    refine (prime_sum rh ha y).congr_fun ?_
    intro ρ
    simp only [term, window, mul_one]
  | succ n ih =>
    have hw := (width_bounds (n + 1)).1
    have ht := width_step n
    have h₁ := (ih ha (hb.trans ht)).mul_left (width (n + 1) ^ 2)
    have h₂ := (ih (a := width (n + 1)) (by linarith) ht).mul_left (a ^ 2)
    rw [row]
    refine (((h₁.sub h₂).div_const _)).congr_fun ?_
    intro ρ
    symm
    simpa only [term, window, mul_assoc] using
      divided (by linarith : 0 < a) hb (y - ρ.val.im)
        ((zeroMult ρ.val : ℝ) * window n (y - ρ.val.im))

theorem kernel_nonneg (a d : ℝ) : 0 ≤ kernel a d := by
  unfold kernel
  positivity

private theorem window_bounds (n : ℕ) (d : ℝ) :
    0 ≤ window n d ∧ window n d ≤ (4 / (4 + d ^ 2)) ^ n := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    have hw := width_bounds (n + 1)
    have hp : 0 < width (n + 1) := by linarith
    have hk : kernel (width (n + 1)) d ≤ 4 / (4 + d ^ 2) := by
      rw [kernel, div_le_div_iff₀ (by positivity) (by positivity)]
      have hl : width (n + 1) ^ 2 ≤ 4 := by nlinarith [hw.2]
      linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg d)]
    rw [window, pow_succ]
    exact ⟨mul_nonneg ih.1 (kernel_nonneg _ _),
      mul_le_mul ih.2 hk (kernel_nonneg _ _) (by positivity)⟩

theorem term_nonneg (n : ℕ) (a y : ℝ) (ρ : NontrivialZero) : 0 ≤ term n a y ρ :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (window_bounds _ _).1) (kernel_nonneg _ _)

private theorem center (n : ℕ) : window n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 0 < width (n + 1) := by linarith [(width_bounds (n + 1)).1]
    rw [window, ih, kernel, zero_pow (by decide : 2 ≠ 0), add_zero, div_self (by positivity),
      one_mul]

private theorem kernel_floor {a : ℝ} (ha : 1 ≤ a) (d : ℝ) :
    1 - d ^ 2 ≤ kernel a d := by
  have hp : 0 < a := by linarith
  rw [kernel, le_div_iff₀ (by positivity)]
  have hl : 1 ≤ a ^ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg d), sq_nonneg (d ^ 2)]

private theorem window_floor (n : ℕ) (d : ℝ) (h : d ^ 2 ≤ 1) :
    1 - (n : ℝ) * d ^ 2 ≤ window n d := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [window]
    push_cast
    have hm := mul_le_mul ih (kernel_floor (width_bounds (n + 1)).1.le d)
      (sub_nonneg.mpr h) (window_bounds n d).1
    linarith only [hm, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg (d ^ 2))]

/-- A double zero forces a large value at a nearby center, even off the zero set. -/
theorem nearby_floor (rh : RiemannHypothesis) (n : ℕ) (y : ℝ) (ρ : NontrivialZero)
    (hd : ((n : ℝ) + 1) * (y - ρ.val.im) ^ 2 ≤ 1 / 4)
    (hm : 2 ≤ zeroMult ρ.val) : 3 / 2 ≤ row n 1 y := by
  have ha : (y - ρ.val.im) ^ 2 ≤ 1 := by
    linarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg (y - ρ.val.im))]
  have hw := mul_le_mul (window_floor n _ ha) (kernel_floor le_rfl (y - ρ.val.im))
    (sub_nonneg.mpr ha) (window_bounds n _).1
  have hk : 3 / 4 ≤ window n (y - ρ.val.im) * kernel 1 (y - ρ.val.im) := by
    linarith only [hw, hd, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (sq_nonneg ((y - ρ.val.im) ^ 2))]
  have hs := row_sum rh n (by norm_num : (1 : ℝ)/2 < 1) (width_bounds n).1 y
  rw [← hs.tsum_eq]
  refine le_trans ?_ (hs.summable.le_tsum ρ (fun σ _ => term_nonneg _ _ _ _))
  rw [term, mul_assoc]
  have hm' : (2 : ℝ) ≤ zeroMult ρ.val := by exact_mod_cast hm
  exact le_trans (by norm_num : (3 : ℝ)/2 ≤ 2 * (3 / 4))
    (mul_le_mul hm' hk (by norm_num) (Nat.cast_nonneg _))

theorem mult_le_row (rh : RiemannHypothesis) (n : ℕ) (ρ : NontrivialZero) :
    (zeroMult ρ.val : ℝ) ≤ row n 1 ρ.val.im := by
  have hs := row_sum rh n (by norm_num : (1 : ℝ)/2 < 1) (width_bounds n).1 ρ.val.im
  rw [← hs.tsum_eq]
  have h := hs.summable.le_tsum ρ (fun σ _ => term_nonneg n 1 ρ.val.im σ)
  simpa [term, center, kernel] using h

private theorem term_limit (y : ℝ) (ρ : NontrivialZero) :
    Tendsto (fun n => term n 1 y ρ) atTop
      (𝓝 (if y = ρ.val.im then (zeroMult ρ.val : ℝ) else 0)) := by
  by_cases h : y = ρ.val.im
  · simp [h, term, center, kernel]
  rw [if_neg h]
  have hd : 0 < (y - ρ.val.im) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hq : 4 / (4 + (y - ρ.val.im) ^ 2) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hw : Tendsto (fun n => window n (y - ρ.val.im)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (window_bounds n _).1) (fun n => (window_bounds n _).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq)
  simpa [term] using (hw.const_mul (zeroMult ρ.val : ℝ)).mul_const (kernel 1 (y - ρ.val.im))

def atom (y : ℝ) : ℝ :=
  ∑' ρ : NontrivialZero, if y = ρ.val.im then (zeroMult ρ.val : ℝ) else 0

theorem row_limit (rh : RiemannHypothesis) (y : ℝ) :
    Tendsto (fun n => row n 1 y) atTop (𝓝 (atom y)) := by
  have hs := prime_sum rh (by norm_num : (1 : ℝ)/2 < 1) y
  have he (n : ℕ) : row n 1 y = ∑' ρ, term n 1 y ρ :=
    (row_sum rh n (by norm_num) (width_bounds n).1 y).tsum_eq.symm
  simp_rw [he]
  unfold atom
  refine tendsto_tsum_of_dominated_convergence hs.summable (term_limit y) ?_
  refine Eventually.of_forall fun n ρ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg _ _ _ _)]
  have hq : 4 / (4 + (y - ρ.val.im) ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [sq_nonneg (y - ρ.val.im)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _)
    ((window_bounds n _).2.trans (pow_le_one₀ (by positivity) hq))) (kernel_nonneg _ _)

theorem below_two_iff (rh : RiemannHypothesis) :
    (∀ y : ℝ, ∃ n : ℕ, row n 1 y < 2) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro h z hz
    obtain ⟨n, hn⟩ := h z.im
    have hm : (zeroMult z : ℝ) < 2 := (mult_le_row rh n ⟨z,hz⟩).trans_lt hn
    have hm' : zeroMult z < 2 := by exact_mod_cast hm
    have hpos := zetaSeam.one_le_mult z hz
    omega
  intro h y
  have ha : atom y < 2 := by
    by_cases e : ∃ ρ : NontrivialZero, y = ρ.val.im
    · obtain ⟨ρ,rfl⟩ := e
      unfold atom
      rw [tsum_eq_single ρ, if_pos rfl, h ρ.val ρ.property]
      · norm_num
      · intro σ hne
        apply if_neg
        intro heq
        apply hne
        exact Subtype.ext (Complex.ext ((RH_implies_on_line rh σ.property).trans
          (RH_implies_on_line rh ρ.property).symm) heq.symm)
    push Not at e
    simp [atom, e]
  exact ((row_limit rh y).eventually (gt_mem_nhds ha)).exists

end RiemannResearch.Analysis.PrimeMultiplicity
