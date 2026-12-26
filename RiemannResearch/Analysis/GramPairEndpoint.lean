import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# One-sided tests at the pair-correlation endpoint

Analytic components of GUE_GRAM_PAIR_ENDPOINT.md. The frequency support
and the small signed arithmetic moments are not proved here.
-/

noncomputable section
open MeasureTheory Set

namespace RiemannResearch.Analysis.GramPairEndpoint

/-- A positive spectral tail, or a signed tail expressed via a real weight. -/
def discrepancy (μ : Measure ℝ) (w : ℝ → ℝ) (a v : ℝ) : ℝ :=
  ∫ x, 2 * Real.exp (-(4 * Real.pi * a) * x) * Real.cos (2 * Real.pi * v * x) * w x ∂μ

/-- The starting width is one. Thus only integrability of an exponentially
damped weight is needed, including for unbounded spectral measures. -/
theorem tail_bound (μ : Measure ℝ) (w : ℝ → ℝ) {κ a : ℝ}
    (hs : ∀ᵐ x ∂μ, κ ≤ x) (ha : 1 ≤ a) (v : ℝ)
    (hi : Integrable (fun x => 2 * Real.exp (-(4 * Real.pi) * x) * |w x|) μ) :
    |discrepancy μ w a v| ≤ Real.exp (-(4 * Real.pi * (a - 1)) * κ) *
      ∫ x, 2 * Real.exp (-(4 * Real.pi) * x) * |w x| ∂μ := by
  rw [discrepancy, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards [hs] with x hx
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : Real.exp (-(4 * Real.pi * a) * x) ≤
      Real.exp (-(4 * Real.pi * (a - 1)) * κ) * Real.exp (-(4 * Real.pi) * x) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := mul_nonneg (mul_nonneg (show 0 ≤ 4 * Real.pi by positivity)
      (sub_nonneg.mpr ha)) (sub_nonneg.mpr hx)
    linarith
  calc
    _ ≤ 2 * (Real.exp (-(4 * Real.pi * (a - 1)) * κ) *
        Real.exp (-(4 * Real.pi) * x)) * 1 * |w x| := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)) (abs_nonneg _)
    _ = _ := by ring


/-- Compact moment coordinates for the two alternating shifts. -/
def coord (x : ℝ) := Real.exp (-(8 * Real.pi) * x)
def tilt (x : ℝ) := Real.exp (-(4 * Real.pi) * x) * Real.cos (Real.pi * x)

theorem tilt_negative {x : ℝ} (hx : 1 ≤ x) (hy : x < 3 / 2) : tilt x < 0 := by
  have hp := Real.pi_pos
  have hc : 0 < Real.cos (Real.pi * x - Real.pi) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith
  rw [Real.cos_sub_pi] at hc
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

theorem even_moment (μ : Measure ℝ) (w : ℝ → ℝ) (j : ℕ) :
    discrepancy μ w (2 * (j : ℝ) + 2) 0 =
      ∫ x, 2 * coord x * coord x ^ j * w x ∂μ := by
  unfold discrepancy coord
  apply integral_congr_ae
  filter_upwards with x
  have he : Real.exp (-(4 * Real.pi * (2 * (j : ℝ) + 2)) * x) =
      Real.exp (-(8 * Real.pi) * x) * Real.exp (-(8 * Real.pi) * x) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [he, mul_zero, zero_mul, Real.cos_zero]
  ring

theorem odd_moment (μ : Measure ℝ) (w : ℝ → ℝ) (j : ℕ) :
    discrepancy μ w (2 * (j : ℝ) + 3) (1 / 2) =
      ∫ x, 2 * coord x * coord x ^ j * tilt x * w x ∂μ := by
  unfold discrepancy coord tilt
  apply integral_congr_ae
  filter_upwards with x
  have he : Real.exp (-(4 * Real.pi * (2 * (j : ℝ) + 3)) * x) =
      (Real.exp (-(8 * Real.pi) * x) * Real.exp (-(8 * Real.pi) * x) ^ j) *
        Real.exp (-(4 * Real.pi) * x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [he, show 2 * Real.pi * (1 / 2) * x = Real.pi * x by ring]
  ring

/-- Deterministic upper bound on the remaining positive spectral mass from
a translated test. The physical-space nonnegativity is hpos. The two
integrals of the autocorrelation on the positive half are u and v. -/
theorem endpoint_mass {m u v : ℝ} (hpos : 0 ≤ (1 + 2 * v) - ((u - v) + m))
    (hu : u = 4 * (2 / 3) / Real.pi^2) (hv : v = (2 / 3)^2 / Real.pi^2) :
    m ≤ 1 - 4 / (3 * Real.pi^2) := by
  have he : 1 + 2 * v - (u - v) = 1 - 4 / (3 * Real.pi^2) := by
    rw [hu, hv]
    field_simp
    <;> ring
  linarith

/-- Recover the bound on the nonnegative Taylor coefficients from a shifted
identity with a negative analytic multiplier. The numbers p, q and d already
include the common radius power. -/
theorem two_shift_majorant (p q d e : ℕ → ℝ) {c M : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hd : ∀ n, ∑ i ∈ Finset.range n, |d (i + 1)| ≤ c / 2)
    (he : ∀ n, e n ≤ M)
    (hid : ∀ n, q n = -c * p n + e n +
      ∑ i ∈ Finset.range n, d (i + 1) * p (n - (i + 1))) :
    ∀ n, p n ≤ 2 * M / c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs : (∑ i ∈ Finset.range n, d (i + 1) * p (n - (i + 1))) ≤ M := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, |d (i + 1)| * (2 * M / c) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          exact mul_le_mul (le_abs_self _) (ih _ (by omega)) (hp _) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range n, |d (i + 1)|) * (2 * M / c) := by rw [Finset.sum_mul]
        _ ≤ c / 2 * (2 * M / c) := mul_le_mul_of_nonneg_right (hd _) (by positivity)
        _ = M := by field_simp
    rw [le_div_iff₀ hc]
    linarith [hid n, he n, hq n]

end RiemannResearch.Analysis.GramPairEndpoint
