import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.GaussianVerticalLaplace
import RiemannResearch.Analysis.VonMangoldtVerticalIntegral
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact right-edge inversion for the Gaussian prime test

The heat kernel has squared bandwidth a. Its bilateral transform is
exp(n s + a s²/4). The two elementary inputs here are the vertical
Gaussian Laplace formula and absolute von Mangoldt interchange from
`GaussianVerticalLaplace` and `VonMangoldtVerticalIntegral`.
This proves the initial contour identity in section 3 of HeatPrimeTest.md
and the square rescaling. Moving the contour and controlling the omitted
terms in `UniformComparison` require further estimates.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open VonMangoldtVerticalIntegral

def heatWeight (n a v : ℝ) : ℝ :=
  Real.exp (-((v - n)^2) / a) / Real.sqrt (Real.pi * a)

def heatTransform (n a : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((n : ℂ) * s + (a : ℂ) * s^2 / 4)

def heatMangoldt (n a : ℝ) : ℝ :=
  ∑' r : ℕ, (Λ r : ℝ) * heatWeight n a (Real.log r)

def heatPrimes (n : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊Real.exp (2 * n)⌋₊).filter Nat.Prime

theorem heatWeight_nonneg (n a v : ℝ) : 0 ≤ heatWeight n a v :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

/-- Changing log p to log(p²) halves the center and quarters the squared
bandwidth, with a factor two from the normalizing constant. -/
theorem heatWeight_square (n : ℝ) {a : ℝ} (ha : 0 < a) (v : ℝ) :
    heatWeight (n / 2) (a / 4) v = 2 * heatWeight n a (2 * v) := by
  have he : -((v - n / 2)^2) / (a / 4) = -((2 * v - n)^2) / a := by
    rw [div_div_eq_mul_div]
    ring
  have hr : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heatWeight, heatWeight, he, show Real.pi * (a / 4) = Real.pi * a / 4 by ring,
    Real.sqrt_div (by positivity : 0 ≤ Real.pi * a), hr, div_div_eq_mul_div]
  ring

theorem heatMangoldt_square (n : ℝ) {a : ℝ} (ha : 0 < a) :
    heatMangoldt (n / 2) (a / 4) =
      2 * ∑' r : ℕ, (Λ r : ℝ) * heatWeight n a (2 * Real.log r) := by
  rw [heatMangoldt, ← tsum_mul_left]
  apply tsum_congr
  intro r
  rw [heatWeight_square n ha]
  ring

theorem heatTransform_one (n a : ℝ) :
    heatTransform n a 1 = (Real.exp (n + a / 4) : ℂ) := by
  rw [heatTransform, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The exact factor of each nontrivial residue in the block (k,m). -/
theorem heatTransform_at_atom (k m : ℕ) (ρ : ℂ) :
    heatTransform ((m : ℝ) * (k : ℝ)^4) ((m : ℝ) * (k : ℝ)^2) ρ =
      (Real.exp ((m : ℝ) * (k : ℝ)^4 / 2 + (m : ℝ) * (k : ℝ)^2 / 16) : ℂ) *
        heatAtom k ρ ^ m := by
  rw [heatTransform, heatAtom, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem heat_delta_sq {a : ℝ} (ha : 0 < a) :
    ((2 / Real.sqrt a : ℝ) : ℂ)^2 = 4 / (a : ℂ) := by
  rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt ha.le]
  norm_num

private theorem heat_vertical_eq (n σ : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ => heatTransform n a ((σ : ℂ) + (t : ℂ) * Complex.I)) =
    (fun t : ℝ =>
      Complex.exp ((((σ : ℂ) + Complex.I * t) - ((0 : ℝ) : ℂ) -
        Complex.I * ((0 : ℝ) : ℂ))^2 / ((2 / Real.sqrt a : ℝ) : ℂ)^2) *
      Complex.exp (((σ : ℂ) + Complex.I * t) * (n : ℂ))) := by
  funext t
  rw [heatTransform, ← Complex.exp_add, heat_delta_sq ha, div_div_eq_mul_div]
  congr 1
  push_cast
  ring

theorem heat_vertical_integrable (n σ : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => heatTransform n a ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [heat_vertical_eq n σ ha]
  exact Complex.gaussian_vertical_laplace_integrable σ 0 0
    (by positivity : 0 < 2 / Real.sqrt a) (n : ℂ)

/-- Mellin inversion at an arbitrary log coordinate v and real abscissa σ.
The factor 2π is retained because the integral uses ordinary real dt. -/
theorem heat_vertical_integral (n σ : ℝ) {a : ℝ} (ha : 0 < a) (v : ℝ) :
    (∫ t : ℝ, heatTransform (n - v) a ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * (heatWeight n a v : ℂ) := by
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have hs := Real.sqrt_pos.mpr ha
  have hc : (2 / Real.sqrt a) * Real.sqrt Real.pi =
      2 * Real.pi / Real.sqrt (Real.pi * a) := by
    rw [Real.sqrt_mul Real.pi_pos.le]
    calc
      _ = 2 * Real.sqrt Real.pi / Real.sqrt a := by ring
      _ = _ := by
        apply (div_eq_div_iff hs.ne' (mul_pos hp hs).ne').mpr
        calc
          _ = 2 * (Real.sqrt Real.pi)^2 * Real.sqrt a := by ring
          _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le]
  have he : (((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * ((n - v : ℝ) : ℂ) -
      4 / (a : ℂ) * ((n - v : ℝ) : ℂ)^2 / 4 = ((-((v - n)^2) / a : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heat_vertical_eq (n - v) σ ha, Complex.gaussian_vertical_laplace_integral σ 0 0
    (by positivity : 0 < 2 / Real.sqrt a), heat_delta_sq ha, he, hc, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  unfold heatWeight
  ring

private theorem heat_mul_term (n a : ℝ) (s : ℂ) (r : ℕ) :
    heatTransform n a s * LSeries.term (fun j => (Λ j : ℂ)) s r =
      (Λ r : ℂ) * heatTransform (n - Real.log r) a s := by
  by_cases hr : r = 0
  · subst r
    simp
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hl : Complex.log (r : ℂ) = ((Real.log r : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg r)).symm
  rw [LSeries.term_of_ne_zero hr, Complex.cpow_def_of_ne_zero hrc, hl,
    div_eq_mul_inv, ← Complex.exp_neg, mul_left_comm, heatTransform, heatTransform,
    ← Complex.exp_add, Complex.ofReal_sub]
  congr 2
  ring

theorem integral_heat_mul_term (n σ : ℝ) {a : ℝ} (ha : 0 < a) (r : ℕ) :
    (∫ t : ℝ, heatTransform n a ((σ : ℂ) + (t : ℂ) * Complex.I) *
      LSeries.term (fun j => (Λ j : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) r) =
      ((2 * Real.pi : ℝ) : ℂ) * (((Λ r : ℝ) * heatWeight n a (Real.log r) : ℝ) : ℂ) := by
  simp_rw [heat_mul_term]
  rw [integral_const_mul, heat_vertical_integral n σ ha, Complex.ofReal_mul (Λ r)]
  ring

/-- Finite prime or prime-power selections require no abscissa restriction. -/
theorem heat_finite_inversion (n σ : ℝ) {a : ℝ} (ha : 0 < a) (S : Finset ℕ) :
    (∫ t : ℝ, heatTransform n a ((σ : ℂ) + (t : ℂ) * Complex.I) *
      ∑ r ∈ S, LSeries.term (fun j => (Λ j : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) r) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ((∑ r ∈ S, (Λ r : ℝ) * heatWeight n a (Real.log r) : ℝ) : ℂ) := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum S (fun r _ =>
    integrable_mul_term_vertical (heat_vertical_integrable n σ ha) σ r),
    Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => integral_heat_mul_term n σ ha r

/-- Actual initial vertical integral of the logarithmic derivative.
This applies in particular at σ = 2. -/
theorem heat_logDeriv_inversion (n : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    (∫ t : ℝ, heatTransform n a ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))) =
      ((2 * Real.pi : ℝ) : ℂ) * (heatMangoldt n a : ℂ) := by
  rw [integral_mul_neg_logDeriv_eq_tsum (heat_vertical_integrable n σ ha) hσ,
    heatMangoldt, Complex.ofReal_tsum, ← tsum_mul_left]
  exact tsum_congr fun r => integral_heat_mul_term n σ ha r

theorem summable_heatMangoldt (n : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable (fun r : ℕ => (Λ r : ℝ) * heatWeight n a (Real.log r)) := by
  have hs := summable_integral_norm_mul_term (heat_vertical_integrable n 2 ha)
    (by norm_num : (1 : ℝ) < 2)
  have hp : 0 < 2 * Real.pi := by positivity
  have hnn (r : ℕ) : 0 ≤ (Λ r : ℝ) * heatWeight n a (Real.log r) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (heatWeight_nonneg _ _ _)
  refine (hs.mul_left ((2 * Real.pi)⁻¹)).of_nonneg_of_le hnn ?_
  intro r
  rw [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
  have hi := norm_integral_le_integral_norm (μ := (volume : Measure ℝ)) (fun t : ℝ =>
    heatTransform n a (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
    LSeries.term (fun j => (Λ j : ℂ)) (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) r)
  rw [integral_heat_mul_term n 2 ha r, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (hnn r))] at hi
  exact hi

/-- This complement includes the untruncated powers of every prime, and
also the primes strictly beyond the cut in the actual reading. -/
def heatOmitted (n a : ℝ) : ℝ :=
  ∑' r : {r : ℕ // r ∉ heatPrimes n}, (Λ r.val : ℝ) * heatWeight n a (Real.log r.val)

theorem heatMangoldt_split (n : ℝ) {a : ℝ} (ha : 0 < a) :
    heatMangoldt n a =
      (∑ p ∈ heatPrimes n, Real.log p * Real.exp (-((Real.log p - n)^2) / a)) /
        Real.sqrt (Real.pi * a) + heatOmitted n a := by
  rw [heatMangoldt, ← (summable_heatMangoldt n ha).sum_add_tsum_compl (s := heatPrimes n)]
  congr 1
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  rw [ArithmeticFunction.vonMangoldt_apply_prime hprime, heatWeight]
  ring

/-- Exact bridge to the finite reading with the whole complement retained. -/
theorem primeReading_heat_split {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    primeReading k m =
      let n := (m : ℝ) * (k : ℝ)^4
      let a := (m : ℝ) * (k : ℝ)^2
      (Real.exp (n + a / 4) - heatMangoldt n a + heatOmitted n a) /
        Real.exp (n / 2 + a / 16) := by
  let n := (m : ℝ) * (k : ℝ)^4
  let a := (m : ℝ) * (k : ℝ)^2
  have ha : 0 < a := by unfold a; positivity
  change (Real.exp (n + a / 4) -
      (∑ p ∈ heatPrimes n, Real.log p * Real.exp (-((Real.log p - n)^2) / a)) /
        Real.sqrt (Real.pi * a)) / Real.exp (n / 2 + a / 16) =
    (Real.exp (n + a / 4) - heatMangoldt n a + heatOmitted n a) /
      Real.exp (n / 2 + a / 16)
  rw [heatMangoldt_split n ha]
  ring

#print axioms heat_logDeriv_inversion
#print axioms primeReading_heat_split

end RiemannResearch.Analysis.GaussianPrimePowerTest
