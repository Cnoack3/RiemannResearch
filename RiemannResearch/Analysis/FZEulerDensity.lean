import RiemannResearch.Analysis.FZEulerSection
import RiemannResearch.Analysis.FZGaussianMean
import Mathlib.Tactic

/-!
# Uniform comparison with the finite Euler polynomial under a Gaussian

At length N ≥ 8 S log S the integrated comparison error is O(S/log S).
It pays for every retained frequency. No height cutoff or polar remainder
is left in the polynomial moment.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open EulerCorrectedZeta

def sectionDefect (N : ℕ) (t : ℝ) :=
  (1 - quadruplePhase t) * riemannZeta (linePoint t) - eulerSection N t

theorem sectionDefect_global {N : ℕ} (hn : 1 ≤ N) (t : ℝ) :
    ‖sectionDefect N t‖ ≤ 48 * (1 + |t|) / Real.sqrt N := by
  have he (M : ℕ) (hm : N ≤ M) :
      ‖riemannZeta (linePoint t) - zetaApprox M (linePoint t)‖ ≤
        16 * (1 + |t|) / Real.sqrt N := by
    have hre : (linePoint t).re = 1 / 2 := by simp [linePoint]
    have h := value_error (hn.trans hm) hre.ge (critical_point_ne _)
    have hz := Complex.norm_le_abs_re_add_abs_im (linePoint t)
    rw [hre, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2),
      show (linePoint t).im = t by simp [linePoint]] at hz
    rw [hre, Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
    refine h.trans ?_
    gcongr
    linarith [abs_nonneg t]
  rw [sectionDefect, eulerSection_eq,
    show ∀ a b c d : ℂ, (1-a)*b-(c-a*d) = (b-c)-a*(b-d) from fun _ _ _ _ => by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, quadruplePhase_norm]
  have h1 := he N le_rfl
  have h2 := he (4*N) (by omega)
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith

theorem sectionDefect_gaussian {S : ℝ} (hs : 2 ≤ S) (hl : 8 ≤ Real.log S)
    {N : ℕ} (hn : 8 * (S * Real.log S) ≤ (N : ℝ)) (t : ℝ) :
    Real.exp (-(t/S)^2) * ‖sectionDefect N t‖^2 ≤
      (9216 / (N : ℝ)) * Real.exp (-((t/S)^2 / 4)) := by
  have hh : 2 ≤ S * Real.log S := by nlinarith
  have hn' : 0 < (N : ℝ) := by linarith
  by_cases ht : |t| ≤ S * Real.log S
  · have hb : ‖sectionDefect N t‖ ≤ 48 / Real.sqrt N := eulerSection_error hh hn ht
    rw [mul_comm]
    apply mul_le_mul _ _ (Real.exp_nonneg _) (by positivity)
    · refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
      rw [div_pow, Real.sq_sqrt hn'.le]
      gcongr
      norm_num
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (t/S)]
  have hv : Real.log S ≤ |t/S| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < S), le_div_iff₀ (by linarith : 0 < S)]
    linarith
  have hs2 : S^2 ≤ Real.exp ((t/S)^2/4) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp, Real.log_pow,
      Nat.cast_ofNat]
    nlinarith [sq_abs (t/S)]
  have h0 : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by linarith)
  have hd := pow_le_pow_left₀ (norm_nonneg _) (sectionDefect_global h0 t) 2
  rw [div_pow, mul_pow, Real.sq_sqrt hn'.le] at hd
  have hg := pay_growth (t := t) (show 1 ≤ S by linarith)
  calc
    _ ≤ Real.exp (-(t/S)^2) * (48^2 * (4 * Real.exp ((t/S)^2/4) *
        Real.exp ((t/S)^2/2)) / (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact hd.trans (by gcongr; exact hg.trans (by gcongr))
    _ = _ := by
      have hprod : Real.exp (-(t/S)^2) * Real.exp ((t/S)^2/4) * Real.exp ((t/S)^2/2) =
          Real.exp (-((t/S)^2/4)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [← hprod]
      ring

def sectionProduct (X N : ℕ) (t : ℝ) :=
  eulerSection N t * flatMollifier 1 X (linePoint t)

theorem sectionProduct_bounds (X N : ℕ) (t : ℝ) :
    ‖taperProduct X t‖^2 ≤ 18 * ‖sectionProduct X N t‖^2 +
      2 * (‖sectionDefect N t‖^2 * ‖flatMollifier 1 X (linePoint t)‖^2) ∧
    ‖sectionProduct X N t‖^2 ≤ 18 * ‖taperProduct X t‖^2 +
      2 * (‖sectionDefect N t‖^2 * ‖flatMollifier 1 X (linePoint t)‖^2) := by
  let p := taperProduct X t
  let q := sectionProduct X N t
  let z := 1 - quadruplePhase t
  have h1 : 1 ≤ ‖z‖ := by
    have h := norm_sub_norm_le (quadruplePhase t) 1
    rw [norm_sub_rev, quadruplePhase_norm, norm_one] at h
    exact (by norm_num : (1:ℝ) ≤ 2-1).trans h
  have h3 : ‖z‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one, quadruplePhase_norm]; norm_num)
  have he : z*p-q = sectionDefect N t * flatMollifier 1 X (linePoint t) := by
    unfold z p q taperProduct sectionProduct sectionDefect
    ring
  have hc : ‖sectionDefect N t‖^2 * ‖flatMollifier 1 X (linePoint t)‖^2 = ‖z*p-q‖^2 := by
    rw [he, norm_mul, mul_pow]
  rw [hc]
  have hl := mul_le_mul_of_nonneg_right h1 (norm_nonneg p)
  have hu := mul_le_mul_of_nonneg_right h3 (norm_nonneg p)
  rw [← norm_mul] at hl hu
  have ha := norm_sub_norm_le (z*p) q
  have hb := norm_sub_norm_le q (z*p)
  rw [norm_sub_rev] at hb
  constructor
  · change ‖p‖^2 ≤ 18 * ‖q‖^2 + _
    have hh := pow_le_pow_left₀ (norm_nonneg p) (show ‖p‖ ≤ ‖q‖ + ‖z*p-q‖ by linarith) 2
    nlinarith [sq_nonneg (‖q‖-‖z*p-q‖)]
  · change ‖q‖^2 ≤ 18 * ‖p‖^2 + _
    have hh := pow_le_pow_left₀ (norm_nonneg q) (show ‖q‖ ≤ 3*‖p‖ + ‖z*p-q‖ by linarith) 2
    nlinarith [sq_nonneg (3*‖p‖-‖z*p-q‖)]


def sectionDensity (α S : ℝ) (X N : ℕ) (x : ℝ) :=
  Real.exp (-(x/(α*S))^2) * ‖sectionProduct X N (x/α)‖^2

def densityAllowance (α S : ℝ) (x : ℝ) :=
  (2304 / Real.log S) * Real.exp (-(1 / (4*(α*S)^2)) * x^2)

theorem densityAllowance_integral {α S : ℝ} (ha : 0 < α) (hs : 0 < S) :
    Integrable (densityAllowance α S) ∧
      (∫ x, densityAllowance α S x) = 2304 / Real.log S * (Real.sqrt (4 * π) * (α*S)) := by
  refine ⟨(integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4*(α*S)^2))).const_mul _, ?_⟩
  unfold densityAllowance
  rw [integral_const_mul, integral_gaussian,
    show π / (1 / (4*(α*S)^2)) = (4*π)*(α*S)^2 by rw [one_div, div_inv_eq_mul]; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem density_comparison {α S : ℝ} (hs : 2 ≤ S) (hl : 8 ≤ Real.log S)
    {N X : ℕ} (hn : 8 * (S * Real.log S) ≤ (N : ℝ)) (hx : 1 < X) (hX : (X : ℝ) ^ 2 ≤ S)
    (x : ℝ) :
    criticalDensity α S X x ≤ 18 * sectionDensity α S X N x + densityAllowance α S x ∧
    sectionDensity α S X N x ≤ 18 * criticalDensity α S X x + densityAllowance α S x := by
  let t := x/α
  let F := Real.exp (-(x/(α*S))^2)
  have hh := sectionDefect_gaussian hs hl hn t
  rw [show t/S = x/(α*S) by unfold t; ring] at hh
  have h1 : 0 < Real.log S := by linarith
  have h2 : 0 < (N : ℝ) := by nlinarith
  have hm := flatMollifier_le le_rfl hx (s := linePoint t) (by norm_num [linePoint])
  have hm' := (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans hX
  have herr : 2 * (F * ‖sectionDefect N t‖^2) * ‖flatMollifier 1 X (linePoint t)‖^2 ≤
      densityAllowance α S x := by
    have he : 2 * (9216 / (N : ℝ)) * S ≤ 2304 / Real.log S := by
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ h2 h1]
      linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
      hm' (sq_nonneg _) (by positivity)).trans ?_
    unfold densityAllowance
    rw [show -(1 / (4*(α*S)^2)) * x^2 = -((x/(α*S))^2/4) by ring, ← mul_assoc,
      mul_right_comm _ (Real.exp _)]
    exact mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
  obtain ⟨hu,hv⟩ := sectionProduct_bounds X N t
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ F from Real.exp_nonneg _)
  have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ F from Real.exp_nonneg _)
  change F * ‖taperProduct X t‖^2 ≤ 18 * (F * ‖sectionProduct X N t‖^2) + _ ∧
    F * ‖sectionProduct X N t‖^2 ≤ 18 * (F * ‖taperProduct X t‖^2) + _
  constructor <;> linarith only [hu',hv',herr]

#print axioms density_comparison


end RiemannResearch.Analysis.FZInterval
