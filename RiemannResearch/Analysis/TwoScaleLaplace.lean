import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Signed finite-moment comparison for two Laplace functionals

See Hughes and Rudnick, https://arxiv.org/abs/math/0208220, Theorem 1.1
for the restricted zeta moments motivating the application. The analytic
input is separate. This file proves the comparison, including the full
signed remainder on each side, on arbitrary probability spaces.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.TwoScaleLaplace

private theorem exp_iterated (j : ℕ) : iteratedDeriv j Real.exp = Real.exp := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (Real.hasDerivAt_exp x).deriv

def series (n : ℕ) (c x : ℝ) :=
  ∑ j ∈ Finset.range (n + 1), (Real.exp c / j.factorial) * (x - c)^j

/-- Exact Lagrange remainder with its intermediate point on the same half-line. -/
theorem exp_exact (n : ℕ) (c x : ℝ) :
    ∃ y ∈ uIcc c x, Real.exp x - series n c x =
      Real.exp y * (x - c)^(n + 1) / (n + 1).factorial := by
  by_cases h : c = x
  · subst x
    refine ⟨c, left_mem_uIcc, ?_⟩
    simp [series, Finset.sum_range_succ', zero_pow]
  have hd : ContDiffOn ℝ (↑n + 1) Real.exp (uIcc c x) := Real.contDiff_exp.contDiffOn
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h hd
  refine ⟨y, ⟨hy.1.le,hy.2.le⟩, ?_⟩
  have ht : taylorWithinEval Real.exp n (uIcc c x) c x = series n c x := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hj : ContDiffAt ℝ j Real.exp c := Real.contDiff_exp.contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) hj left_mem_uIcc,
      exp_iterated]
    simp only [smul_eq_mul]
    ring
  rw [ht, exp_iterated] at he
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using he

theorem exp_bracket {n : ℕ} (hn : Even (n + 1)) {c x : ℝ} (hc : c ≤ 0) (hx : x ≤ 0) :
    0 ≤ Real.exp x - series n c x ∧
    Real.exp x - series n c x ≤ (x - c)^(n + 1) / (n + 1).factorial := by
  obtain ⟨y,hy,he⟩ := exp_exact n c x
  have hy' : y ≤ 0 := hy.2.trans (max_le hc hx)
  have hpow := hn.pow_nonneg (x - c)
  rw [he]
  exact ⟨by positivity, div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hpow (Real.exp_le_one_iff.mpr hy')) (by positivity)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {Ξ : Type*} [MeasurableSpace Ξ]

/-- x is the nonpositive log of the Laplace integrand, c its chosen center. -/
def moment (μ : Measure Ω) (x : Ω → ℝ) (c : ℝ) (j : ℕ) :=
  ∫ w, (x w - c)^j ∂μ

def value (μ : Measure Ω) (x : Ω → ℝ) := ∫ w, Real.exp (x w) ∂μ

def polynomialMean (μ : Measure Ω) (x : Ω → ℝ) (c : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n + 1), (Real.exp c / j.factorial) * moment μ x c j

def budget (μ : Measure Ω) (x : Ω → ℝ) (c : ℝ) (n : ℕ) :=
  moment μ x c (n + 1) / (n + 1).factorial

def remainder (μ : Measure Ω) (x : Ω → ℝ) (c : ℝ) (n : ℕ) :=
  ∫ w, Real.exp (x w) - series n c (x w) ∂μ

structure Admissible (μ : Measure Ω) (x : Ω → ℝ) (c : ℝ) (n : ℕ) : Prop where
  sign : ∀ᵐ w ∂μ, x w ≤ 0
  exp_int : Integrable (fun w => Real.exp (x w)) μ
  powers : ∀ j ≤ n + 1, Integrable (fun w => (x w - c)^j) μ

theorem split {μ : Measure Ω} {x : Ω → ℝ} {c : ℝ} {n : ℕ}
    (h : Admissible μ x c n) :
    value μ x - polynomialMean μ x c n = remainder μ x c n := by
  have hi (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :=
    (h.powers j (Finset.mem_range.mp hj).le).const_mul (Real.exp c / j.factorial)
  unfold remainder series
  rw [integral_sub h.exp_int (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp only [integral_const_mul, value, polynomialMean, moment]

theorem remainder_bounds {μ : Measure Ω} {x : Ω → ℝ} {c : ℝ} {n : ℕ}
    (h : Admissible μ x c n) (hn : Even (n + 1)) (hc : c ≤ 0) :
    0 ≤ remainder μ x c n ∧ remainder μ x c n ≤ budget μ x c n := by
  have hi : Integrable (fun w => series n c (x w)) μ :=
    integrable_finsetSum _ fun j hj =>
      (h.powers j (Finset.mem_range.mp hj).le).const_mul (Real.exp c / j.factorial)
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [h.sign] with w hw using (exp_bracket hn hc hw).1
  · unfold budget moment
    rw [← integral_div]
    apply integral_mono_ae (h.exp_int.sub hi) ((h.powers (n+1) le_rfl).div_const _)
    filter_upwards [h.sign] with w hw using (exp_bracket hn hc hw).2

/-- The complete signed difference. In particular no cancellation of
higher moments is presupposed. -/
theorem comparison_identity {μ : Measure Ω} {ν : Measure Ξ}
    {x : Ω → ℝ} {y : Ξ → ℝ} {c : ℝ} {n : ℕ}
    (h : Admissible μ x c n) (k : Admissible ν y c n) :
    value μ x - value ν y = polynomialMean μ x c n - polynomialMean ν y c n +
      (remainder μ x c n - remainder ν y c n) := by
  rw [← split h, ← split k]
  ring

theorem one_budget {μ : Measure Ω} {ν : Measure Ξ}
    {x : Ω → ℝ} {y : Ξ → ℝ} {c : ℝ} {n : ℕ}
    (h : Admissible μ x c n) (k : Admissible ν y c n)
    (hn : Even (n + 1)) (hc : c ≤ 0) :
    |value μ x - value ν y| ≤ |polynomialMean μ x c n - polynomialMean ν y c n| +
      max (budget μ x c n) (budget ν y c n) := by
  rw [comparison_identity h k]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  obtain ⟨ha,hb⟩ := remainder_bounds h hn hc
  obtain ⟨ka,kb⟩ := remainder_bounds k hn hc
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ka).trans (hb.trans (le_max_left _ _)),
    (sub_le_self _ ha).trans (kb.trans (le_max_right _ _))⟩

/-- Pointwise agreement of finitely many centered moments gives convergence
of the entire signed polynomial part. -/
theorem prefix_limit {μ : ℝ → Measure Ω} {ν : Measure Ξ}
    {x : ℝ → Ω → ℝ} {y : Ξ → ℝ} {c : ℝ} {n : ℕ}
    (hm : ∀ j ≤ n + 1, Tendsto (fun T => moment (μ T) (x T) c j) atTop
      (𝓝 (moment ν y c j))) :
    Tendsto (fun T => polynomialMean (μ T) (x T) c n) atTop (𝓝 (polynomialMean ν y c n)) := by
  exact tendsto_finsetSum _ fun j hj =>
    (hm j (Finset.mem_range.mp hj).le).const_mul (Real.exp c / j.factorial)

/-- The law of the second process need only have its Laplace value M
converging to the reference value. No moment assumptions on M are used. -/
theorem comparison_eventually {μ : ℝ → Measure Ω} {ν : Measure Ξ}
    {x : ℝ → Ω → ℝ} {y : Ξ → ℝ} {c : ℝ} {n : ℕ} {M : ℝ → ℝ}
    (h : ∀ᶠ T in atTop, Admissible (μ T) (x T) c n)
    (k : Admissible ν y c n) (hn : Even (n + 1)) (hc : c ≤ 0)
    (hm : ∀ j ≤ n + 1, Tendsto (fun T => moment (μ T) (x T) c j) atTop
      (𝓝 (moment ν y c j)))
    (hM : Tendsto M atTop (𝓝 (value ν y))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, |value (μ T) (x T) - M T| ≤ budget ν y c n + ε := by
  have hp := ((prefix_limit hm).sub_const (polynomialMean ν y c n)).abs
  have hb := ((hm (n+1) le_rfl).div_const ((n+1).factorial : ℝ)).max
    (tendsto_const_nhds (x := budget ν y c n))
  have hv := (tendsto_const_nhds (x := value ν y) |>.sub hM).abs
  have ha : Tendsto (fun T => |polynomialMean (μ T) (x T) c n - polynomialMean ν y c n| +
      max (budget (μ T) (x T) c n) (budget ν y c n) + |value ν y - M T|)
      atTop (𝓝 (budget ν y c n)) := by
    simpa only [budget, sub_self, abs_zero, zero_add, add_zero, max_self] using (hp.add hb).add hv
  filter_upwards [h, ha.eventually_lt_const (lt_add_of_pos_right _ he)] with T ht hu
  exact (abs_sub_le _ (value ν y) _).trans
    ((add_le_add (one_budget ht k hn hc) le_rfl).trans hu.le)

/-- Under the same restricted moments, full Laplace matching for the given
test is equivalent to matching one nonnegative remainder. -/
theorem match_iff_remainder {μ : ℝ → Measure Ω} {ν : Measure Ξ}
    {x : ℝ → Ω → ℝ} {y : Ξ → ℝ} {c : ℝ} {n : ℕ}
    (h : ∀ᶠ T in atTop, Admissible (μ T) (x T) c n)
    (k : Admissible ν y c n)
    (hm : ∀ j ≤ n + 1, Tendsto (fun T => moment (μ T) (x T) c j) atTop
      (𝓝 (moment ν y c j))) :
    Tendsto (fun T => value (μ T) (x T)) atTop (𝓝 (value ν y)) ↔
    Tendsto (fun T => remainder (μ T) (x T) c n) atTop (𝓝 (remainder ν y c n)) := by
  have hp := prefix_limit hm
  constructor
  · intro hv
    rw [← split k]
    exact (hv.sub hp).congr' (h.mono fun _ ht => split ht)
  · intro hr
    have he := hr.add hp
    rw [← split k, sub_add_cancel] at he
    refine he.congr' (h.mono fun T ht => ?_)
    dsimp only
    rw [← split ht, sub_add_cancel]

/-- The reference moment is the Gaussian even moment of a variance
t²/(6q²) test at order 2q. This is a conditional application, not an
assumption that the full law is Gaussian. -/
theorem sinc_budget {ν : Measure Ξ} {y : Ξ → ℝ} {t : ℝ} {n q : ℕ}
    (hq : n + 1 = 2 * q)
    (h : moment ν y (-t) (2 * q) =
      ((2 * q).factorial : ℝ) / (2 ^ q * (q.factorial : ℝ)) * (t ^ 2 / (6 * (q : ℝ) ^ 2)) ^ q) :
    budget ν y (-t) n = (t ^ 2 / (12 * (q : ℝ) ^ 2)) ^ q / q.factorial := by
  rw [budget, hq, h, show t ^ 2 / (6 * (q : ℝ) ^ 2) = 2 * (t ^ 2 / (12 * (q : ℝ) ^ 2)) by
    rw [show 12 * (q : ℝ) ^ 2 = 2 * (6 * (q : ℝ) ^ 2) by ring, div_mul_eq_div_div]
    ring, mul_pow]
  have hn : 0 < ((2 * q).factorial : ℝ) := by positivity
  have hp : 0 < (q.factorial : ℝ) := by positivity
  field_simp

theorem third_width : ((1 : ℝ) ^ 2 / (12 * (3 : ℝ) ^ 2)) ^ 3 / (3 : ℕ).factorial =
    1 / 7558272 := by norm_num [Nat.factorial]

end RiemannResearch.Analysis.TwoScaleLaplace
