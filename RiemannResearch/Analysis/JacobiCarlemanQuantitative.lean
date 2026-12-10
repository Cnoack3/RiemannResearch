import RiemannResearch.Analysis.JacobiCarleman
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Quantitative Carleman estimates for the Pareto Jacobi recurrence

The finite Wronskian identity yields an explicit two-step lower growth estimate
for prefix squared mass. For imaginary part of absolute value at least one,
including the deficiency parameters `z = ±i`, this becomes a quadratic lower
bound. No square-summability assumption is used in these finite estimates.

Classical input: the Jacobi Green/Wronskian argument and Carleman criterion in
G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*,
§2.6, especially (2.163)--(2.165),
https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf ;
B. Simon, *The Classical Moment Problem as a Self-Adjoint Finite Difference
Operator*, Corollary 4.5, https://arxiv.org/abs/math-ph/9906008 .

This is a quantitative refinement of the scalar recurrence exclusion used by
the project's Hilbert--Pólya obstruction paper. The concrete adjoint-domain
identification and essential self-adjointness are separate obligations.
The coefficient index is zero-based: `a n = sqrt ((n+1)(n+3))/2`.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.JacobiCarleman

/-- Squared norm in the first `N` coordinates, with the right endpoint excluded. -/
def prefixMass (x : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, Complex.normSq (x k)

/-- Prefix squared mass is nonnegative. -/
theorem prefixMass_nonneg (x : ℕ → ℂ) (N : ℕ) : 0 ≤ prefixMass x N :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

/-- Exact one-site mass increment. -/
theorem prefixMass_succ (x : ℕ → ℂ) (N : ℕ) :
    prefixMass x (N + 1) = prefixMass x N + Complex.normSq (x N) :=
  Finset.sum_range_succ _ _

/-- Prefix mass increases when a coordinate is added. -/
theorem prefixMass_le_succ (x : ℕ → ℂ) (N : ℕ) :
    prefixMass x N ≤ prefixMass x (N + 1) := by
  rw [prefixMass_succ]
  exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

private theorem twice_abs_im_cross_le (u v : ℂ) :
    2 * |((starRingEnd ℂ) u * v).im| ≤
      Complex.normSq u + Complex.normSq v := by
  have h : |((starRingEnd ℂ) u * v).im| ≤ ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖(starRingEnd ℂ) u * v‖ := Complex.abs_im_le_norm _
      _ = _ := by rw [Complex.norm_mul, Complex.norm_conj]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith only [h, sq_nonneg (‖u‖ - ‖v‖)]

/-- The exact finite Wronskian, followed by the sharp two-coordinate bound. -/
theorem finite_flux_mass_bound (a : ℕ → ℝ) (x : ℕ → ℂ) (z : ℂ)
    (hzero : (a 0 : ℂ) * x 1 = z * x 0)
    (hrec : ∀ n, (a n : ℂ) * x n + (a (n + 1) : ℂ) * x (n + 2) =
      z * x (n + 1)) (N : ℕ) (ha : 0 ≤ a N) :
    2 * |z.im| * prefixMass x (N + 1) ≤
      a N * (Complex.normSq (x N) + Complex.normSq (x (N + 1))) := by
  have hflux : a N * ((starRingEnd ℂ) (x N) * x (N + 1)).im =
      z.im * prefixMass x (N + 1) := finite_wronskian a x z hzero hrec N
  have h := congrArg abs hflux
  rw [abs_mul, abs_of_nonneg ha, abs_mul,
    abs_of_nonneg (prefixMass_nonneg x (N + 1))] at h
  have hb := mul_le_mul_of_nonneg_left
    (twice_abs_im_cross_le (x N) (x (N + 1))) ha
  nlinarith only [h, hb]

/-- Elementary affine upper bound for the Pareto off-diagonal coefficient. -/
theorem paretoOffDiagonal_upper (n : ℕ) :
    paretoOffDiagonal n ≤ ((n : ℝ) + 2) / 2 := by
  have hs : Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤ (n : ℝ) + 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [Nat.cast_nonneg (α := ℝ) n]⟩
  unfold paretoOffDiagonal
  linarith only [hs]

/-- Quantitative two-step growth for every complex spectral parameter. -/
theorem pareto_two_step_mass_growth
    (x : ℕ → ℂ) (z : ℂ)
    (hzero : (paretoOffDiagonal 0 : ℂ) * x 1 = z * x 0)
    (hrec : ∀ n, (paretoOffDiagonal n : ℂ) * x n +
      (paretoOffDiagonal (n + 1) : ℂ) * x (n + 2) = z * x (n + 1))
    (N : ℕ) :
    ((N : ℝ) + 2 + 4 * |z.im|) * prefixMass x N ≤
      ((N : ℝ) + 2) * prefixMass x (N + 2) := by
  have hf := finite_flux_mass_bound paretoOffDiagonal x z hzero hrec N
    (paretoOffDiagonal_pos N).le
  have hu := mul_le_mul_of_nonneg_right (paretoOffDiagonal_upper N)
    (add_nonneg (Complex.normSq_nonneg (x N)) (Complex.normSq_nonneg (x (N + 1))))
  have hm := mul_le_mul_of_nonneg_left (prefixMass_le_succ x N)
    (show 0 ≤ 4 * |z.im| by positivity)
  have hs : prefixMass x (N + 2) =
      prefixMass x N + Complex.normSq (x N) + Complex.normSq (x (N + 1)) := by
    rw [show N + 2 = (N + 1) + 1 by omega, prefixMass_succ, prefixMass_succ]
  nlinarith only [hf, hu, hm, hs]

/-- At and beyond the deficiency lines, every two-step update has fixed growth. -/
theorem pareto_two_step_mass_growth_of_one_le_im
    (x : ℕ → ℂ) (z : ℂ) (hz : 1 ≤ |z.im|)
    (hzero : (paretoOffDiagonal 0 : ℂ) * x 1 = z * x 0)
    (hrec : ∀ n, (paretoOffDiagonal n : ℂ) * x n +
      (paretoOffDiagonal (n + 1) : ℂ) * x (n + 2) = z * x (n + 1))
    (N : ℕ) :
    ((N : ℝ) + 6) * prefixMass x N ≤
      ((N : ℝ) + 2) * prefixMass x (N + 2) := by
  have h := pareto_two_step_mass_growth x z hzero hrec N
  have hi := mul_le_mul_of_nonneg_right hz (prefixMass_nonneg x N)
  nlinarith only [h, hi]

/-- Explicit quadratic prefix-mass lower bound in terms of the first two sites. -/
theorem pareto_even_mass_quadratic_lower
    (x : ℕ → ℂ) (z : ℂ) (hz : 1 ≤ |z.im|)
    (hzero : (paretoOffDiagonal 0 : ℂ) * x 1 = z * x 0)
    (hrec : ∀ n, (paretoOffDiagonal n : ℂ) * x n +
      (paretoOffDiagonal (n + 1) : ℂ) * x (n + 2) = z * x (n + 1))
    (m : ℕ) :
    (((m : ℝ) + 2) * ((m : ℝ) + 3) / 6) * prefixMass x 2 ≤
      prefixMass x (2 * m + 2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hs := pareto_two_step_mass_growth_of_one_le_im x z hz hzero hrec (2 * m + 2)
    have he : 2 * m + 2 + 2 = 2 * (m + 1) + 2 := by omega
    rw [he] at hs
    push_cast at hs ⊢
    apply le_of_mul_le_mul_left ?_ (show 0 < (m : ℝ) + 2 by positivity)
    have hi := mul_le_mul_of_nonneg_left ih (show 0 ≤ (m : ℝ) + 4 by positivity)
    nlinarith only [hs, hi]

/-- Exact initial mass supplied by the left boundary equation. -/
theorem pareto_first_two_mass (x : ℕ → ℂ) (z : ℂ)
    (hzero : (paretoOffDiagonal 0 : ℂ) * x 1 = z * x 0) :
    prefixMass x 2 = (1 + (4 / 3 : ℝ) * Complex.normSq z) * Complex.normSq (x 0) := by
  have h := congrArg Complex.normSq hzero
  simp only [Complex.normSq_mul, Complex.normSq_ofReal] at h
  have ha : paretoOffDiagonal 0 ^ 2 = (3 / 4 : ℝ) := by
    norm_num [paretoOffDiagonal, mul_pow, Real.sq_sqrt]
  rw [← pow_two (paretoOffDiagonal 0), ha] at h
  simp only [prefixMass, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  nlinarith only [h]

/-- A concrete finite-cutoff obstruction at `z = ±i`, and whenever `1 ≤ |z.im|`. -/
theorem pareto_deficiency_mass_lower
    (x : ℕ → ℂ) (z : ℂ) (hz : 1 ≤ |z.im|)
    (hzero : (paretoOffDiagonal 0 : ℂ) * x 1 = z * x 0)
    (hrec : ∀ n, (paretoOffDiagonal n : ℂ) * x n +
      (paretoOffDiagonal (n + 1) : ℂ) * x (n + 2) = z * x (n + 1))
    (m : ℕ) :
    (7 / 18 : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * Complex.normSq (x 0) ≤
      prefixMass x (2 * m + 2) := by
  have hn : 1 ≤ ‖z‖ := hz.trans (Complex.abs_im_le_norm z)
  have hns : 1 ≤ Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [hn, sq_nonneg (‖z‖ - 1)]
  have hbase : (7 / 3 : ℝ) * Complex.normSq (x 0) ≤ prefixMass x 2 := by
    rw [pareto_first_two_mass x z hzero]
    have hh := mul_le_mul_of_nonneg_right hns (Complex.normSq_nonneg (x 0))
    nlinarith only [hh]
  have hg := pareto_even_mass_quadratic_lower x z hz hzero hrec m
  have hb := mul_le_mul_of_nonneg_left hbase
    (show 0 ≤ ((m : ℝ) + 2) * ((m : ℝ) + 3) / 6 by positivity)
  nlinarith only [hg, hb]

end RiemannResearch.Analysis.JacobiCarleman
