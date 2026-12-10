import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Binary multiple-occupancy tests and shrinking-window factorial moments

The Atlas truncates the count at a cutoff to obtain equivalence. Direct
cubic interpolation gives a finite-height inequality with constant one and
no cutoff. Every count includes all occurrence labels.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.Probability.BinaryFactorialTransfer

def second (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)-1)
def binary (n : ℕ) : ℝ := if 2 ≤ n then 1 else 0

theorem second_bounds (n : ℕ) : 0 ≤ second n ∧ 2*binary n ≤ second n ∧ second n ≤ (n:ℝ)^3 := by
  cases n with
  | zero => norm_num [second,binary]
  | succ n =>
    cases n with
    | zero => norm_num [second,binary]
    | succ n =>
      have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ (n:ℝ)^3 := pow_nonneg hp _
      simp only [second,binary,show 2 ≤ n+1+1 by omega, if_true,Nat.cast_succ]
      constructor
      · nlinarith [sq_nonneg (n:ℝ)]
      · constructor <;> nlinarith [sq_nonneg (n:ℝ)]

private theorem cubic_majorant (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    3*t*second n ≤ 2*(n:ℝ)^3 + t^3*binary n := by
  by_cases hn : 2 ≤ n
  · have h := mul_nonneg (sq_nonneg (t-(n:ℝ))) (add_nonneg ht (by positivity : 0 ≤ 2*(n:ℝ)))
    simp only [second, binary, if_pos hn, mul_one]
    nlinarith [mul_nonneg ht (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> norm_num [second,binary]

/-- A sharp cubic bound for the second factorial moment in terms of the
third raw moment and the probability of observing at least two labels. -/
theorem moment_binary_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {N : Ω → ℕ} (hN : Measurable N) (h3 : Integrable (fun ω => (N ω:ℝ)^3) μ) :
    2*μ.real {ω | 2 ≤ N ω} ≤ (∫ ω, second (N ω) ∂μ) ∧
    (∫ ω, second (N ω) ∂μ)^3 ≤ (∫ ω, (N ω:ℝ)^3 ∂μ)^2 * μ.real {ω | 2 ≤ N ω} := by
  let E := {ω | 2 ≤ N ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hN
  have hb (ω : Ω) : binary (N ω) = E.indicator (1 : Ω → ℝ) ω := by
    classical
    by_cases hw : ω ∈ E <;> simp [binary, Set.indicator_apply,E] at hw ⊢ <;> simp [hw]
  have hB : Integrable (fun ω => binary (N ω)) μ := by
    simp_rw [hb]
    exact (integrable_const 1).indicator hE
  have eB : (∫ ω, binary (N ω) ∂μ) = μ.real E := by simp_rw [hb]; exact integral_indicator_one hE
  have hS : Integrable (fun ω => second (N ω)) μ := by
    apply h3.mono' ((measurable_of_countable second).comp hN).aestronglyMeasurable
    filter_upwards [] with ω
    change ‖second (N ω)‖ ≤ (N ω:ℝ)^3
    rw [Real.norm_eq_abs,abs_of_nonneg (second_bounds (N ω)).1]
    exact (second_bounds (N ω)).2.2
  have low := integral_mono (hB.const_mul 2) hS (fun ω => (second_bounds (N ω)).2.1)
  rw [integral_const_mul,eB] at low
  refine ⟨low, ?_⟩
  let A := ∫ ω, second (N ω) ∂μ
  let C := ∫ ω, (N ω:ℝ)^3 ∂μ
  change A^3 ≤ C^2 * μ.real E
  have ha : 0 ≤ A := integral_nonneg fun ω => (second_bounds (N ω)).1
  have hac : A ≤ C := integral_mono hS h3 fun ω => (second_bounds (N ω)).2.2
  rcases eq_or_lt_of_le ha with hzero | hp
  · rw [←hzero,zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg C) measureReal_nonneg
  have hc := hp.trans_le hac
  let t := C/A
  have ht : 0 ≤ t := div_nonneg hc.le hp.le
  have hI : Integrable (fun ω => 2*(N ω:ℝ)^3+t^3*binary (N ω)) μ :=
    (h3.const_mul 2).add (hB.const_mul _)
  have H := integral_mono (hS.const_mul (3*t)) hI (fun ω => cubic_majorant (N ω) ht)
  rw [integral_add (h3.const_mul 2) (hB.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, eB] at H
  change 3*t*A ≤ 2*C+t^3*μ.real E at H
  have hmul := mul_le_mul_of_nonneg_right H (pow_nonneg hp.le 3)
  have e₁ : (3*t*A)*A^3 = 3*C*A^3 := by dsimp [t]; field_simp
  have e₂ : (2*C+t^3*μ.real E)*A^3 = 2*C*A^3+C^3*μ.real E := by dsimp [t]; field_simp <;> ring
  rw [e₁,e₂] at hmul
  apply le_of_mul_le_mul_left (a := C) _ hc
  nlinarith only [hmul]

/-- With the third raw moment bounded at the shrinking-window scale, the
binary test and the second factorial test vanish at exactly the same scale. -/
theorem vanishing_iff {α : Type*} {l : Filter α} {A C P r : α → ℝ} {K : ℝ}
    (hr : ∀ᶠ t in l, 0 < r t)
    (h : ∀ᶠ t in l, 0 ≤ P t ∧ 0 ≤ C t ∧ C t ≤ K*r t ∧
      2*P t ≤ A t ∧ (A t)^3 ≤ (C t)^2 * P t) :
    Tendsto (fun t => A t/r t) l (𝓝 0) ↔ Tendsto (fun t => P t/r t) l (𝓝 0) := by
  constructor
  · intro hA
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr,h,hA.eventually_lt_const hε] with t ht H he
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg H.1 ht.le)]
    exact (div_le_div_of_nonneg_right (by linarith [H.1,H.2.2.2.1] : P t ≤ A t) ht.le).trans_lt he
  · intro hP
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hKP : Tendsto (fun t => K^2*(P t/r t)) l (𝓝 0) := by simpa using hP.const_mul (K^2)
    have he := hKP.eventually_lt_const (show 0 < ε^3 by positivity)
    filter_upwards [hr,h,he] with t ht H hh
    have ha : 0 ≤ A t := by linarith [H.1,H.2.2.2.1]
    have hsq := pow_le_pow_left₀ H.2.1 H.2.2.1 2
    have hcube : (A t/r t)^3 ≤ K^2*(P t/r t) := by
      rw [div_pow, div_le_iff₀ (pow_pos ht 3)]
      have e : K^2*(P t/r t)*(r t)^3 = (K*r t)^2 * P t := by field_simp <;> ring
      rw [e]
      exact H.2.2.2.2.trans (mul_le_mul_of_nonneg_right hsq H.1)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg ha ht.le)]
    by_contra! hn
    have hh' : K^2*(P t/r t) < ε^3 := by simpa using hh
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hn 3)) (hcube.trans_lt hh')

end RiemannResearch.Probability.BinaryFactorialTransfer
