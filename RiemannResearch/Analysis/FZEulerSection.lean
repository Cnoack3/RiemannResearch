import RiemannResearch.Analysis.EulerShiftBlock
import RiemannResearch.Analysis.FZFlatMollifier
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.Tactic

/-!
# An explicit pole-free polynomial on the entire symmetric interval

Subtracting two Euler approximations at cutoffs N and 4N cancels the
polar term exactly. The multiplier has norm between one and three
on the critical line, also at the origin.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open scoped ComplexConjugate
open EulerCorrectedZeta

theorem critical_point_ne (t : ℝ) : linePoint t ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num [linePoint] at this

theorem conjugate_nat_power (n : ℕ) (s : ℂ) : (n:ℂ)^conj s = conj ((n:ℂ)^s) := by
  have hh : (n:ℂ).arg ≠ π := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact ne_of_lt Real.pi_pos
  rw [Complex.cpow_conj _ _ hh, map_natCast]

theorem conjugate_approx (N : ℕ) (s : ℂ) : zetaApprox N (conj s) = conj (zetaApprox N s) := by
  have he : (N:ℂ)^(1 - conj s) = conj ((N:ℂ)^(1 - s)) := by
    rw [← conjugate_nat_power]; simp
  simp only [zetaApprox, he, conjugate_nat_power, map_one, map_add, map_sum, map_div₀, map_neg,
    map_sub]

theorem uniform_euler_error {T : ℝ} (ht : 2 ≤ T) {N : ℕ} (hn : 8 * T ≤ (N : ℝ))
    {t : ℝ} (h : |t| ≤ T) :
    ‖riemannZeta (linePoint t) - zetaApprox N (linePoint t)‖ ≤ 16 / Real.sqrt N := by
  have hn' : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by linarith)
  have hp (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ T) :
      ‖riemannZeta (linePoint y) - zetaApprox N (linePoint y)‖ ≤ 16 / Real.sqrt N := by
    have hre : (linePoint y).re = 1 / 2 := by simp [linePoint]
    have him : (linePoint y).im = y := by simp [linePoint]
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _), ← hre]
    by_cases h2 : 2 ≤ y
    · exact value_error_above_height h2 (by linarith) hre.ge (by linarith)
        (by linarith) him.le
    · refine (value_error hn' hre.ge (critical_point_ne _)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh := Complex.norm_le_abs_re_add_abs_im (linePoint y)
      rw [him, hre, abs_of_nonneg hy, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hh
      linarith
  rcases le_total 0 t with ht'|ht'
  · exact hp t ht' (le_trans (le_abs_self _) h)
  · have h' := hp (-t) (neg_nonneg.mpr ht') (by rwa [abs_of_nonpos ht'] at h)
    rw [show linePoint (-t) = conj (linePoint t) by simp [linePoint,map_ofNat],
      riemannZeta_conj (critical_point_ne _), conjugate_approx, ← map_sub, Complex.norm_conj] at h'
    exact h'

def quadruplePhase (t : ℝ) := (4:ℂ)^(1-linePoint t)

theorem quadruplePhase_norm (t : ℝ) : ‖quadruplePhase t‖ = 2 := by
  have hh := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 4) (1-linePoint t)
  norm_num [linePoint, ← Real.sqrt_eq_rpow] at hh
  exact hh

def eulerSection (N : ℕ) (t : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 (4*N), (n:ℂ)^(-linePoint t)) -
    quadruplePhase t * ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-linePoint t)

theorem eulerSection_eq (N : ℕ) (t : ℝ) :
    eulerSection N t =
      zetaApprox (4*N) (linePoint t) - quadruplePhase t * zetaApprox N (linePoint t) := by
  have hp : 0 < (linePoint t).re := by norm_num [linePoint]
  have hh := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (Nat.cast_nonneg N) (1-linePoint t)
  push_cast at hh
  rw [eulerSection, zetaApprox_eq _ hp, zetaApprox_eq _ hp, quadruplePhase]
  push_cast
  rw [hh]
  ring


theorem eulerSection_error {T : ℝ} (ht : 2 ≤ T) {N : ℕ} (hn : 8 * T ≤ (N : ℝ))
    {t : ℝ} (h : |t| ≤ T) :
    ‖(1 - quadruplePhase t) * riemannZeta (linePoint t) - eulerSection N t‖ ≤
      48 / Real.sqrt N := by
  have hh := uniform_euler_error ht hn h
  have hh' := uniform_euler_error ht (N := 4*N) (by push_cast; linarith) h
  rw [eulerSection_eq, show ∀ a b c d : ℂ, (1-a)*b-(c-a*d) = (b-c)-a*(b-d)
    from fun _ _ _ _ => by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, quadruplePhase_norm]
  have hm : (N : ℝ) ≤ ((4*N:ℕ):ℝ) := by push_cast; linarith
  have hp : 0 < (N : ℝ) := by linarith
  have hh'' := hh'.trans (div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hm))
  simp only [div_eq_mul_inv] at hh hh'' ⊢
  linarith

#print axioms eulerSection_error


end RiemannResearch.Analysis.FZInterval
