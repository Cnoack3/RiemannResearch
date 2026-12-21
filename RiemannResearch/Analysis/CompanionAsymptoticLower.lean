import RiemannResearch.Analysis.CompanionMainTerm
import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.Analysis.CompanionProportion
import RiemannResearch.Analysis.VerticalWindowRuns
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Functional
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Mult
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# An explicit lower bound at all sufficiently large nodes under RH

The analytic input is the imported cumulative distinct theorem of
Alpöge and Furman (arXiv:2608.13637, Theorem D), transferred in
CompanionProportion. Taylor estimates for both trigonometric factors
certify a rational lower approximation to the same constant.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.CompanionPoisson

def fraction : ℝ := 83625035183970582286 / 10 ^ 20

/-- Group the tail into pairs of terms of opposite sign. -/
private theorem alternating_side {u : ℕ → ℝ} {a : ℝ}
    (ha : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * u n) a)
    (hu : ∀ n, u (n + 1) ≤ u n) {N : ℕ} {c : ℝ} (hc : c * (-1) ^ N = 1) :
    c * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * u n) ≤ c * a := by
  let f (n : ℕ) := (-1 : ℝ) ^ n * u n
  have hn : Tendsto (fun m : ℕ => N + 2 * m) atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => m) (fun m => by omega) tendsto_id
  have hh : Tendsto (fun m : ℕ => c * ∑ n ∈ Finset.range (N + 2 * m), f n)
      atTop (nhds (c * a)) := (ha.tendsto_sum_nat.comp hn).const_mul c
  refine ge_of_tendsto hh (Eventually.of_forall fun m => ?_)
  induction m with
  | zero => simp [f]
  | succ m ih =>
    have he : c * (-1) ^ (N + 2 * m) = 1 := by
      rw [pow_add, pow_mul, show (-1:ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one, hc]
    have hp : c * (f (N + 2 * m) + f (N + 2 * m + 1)) = u (N + 2 * m) - u (N + 2 * m + 1) := by
      unfold f
      rw [pow_succ]
      linear_combination (u (N + 2 * m) - u (N + 2 * m + 1)) * he
    rw [show N + 2 * (m + 1) = N + 2 * m + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [ih, hp, hu (N + 2 * m)]

private theorem term_decreases (p : ℕ) {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    (1 / 2 : ℝ) ^ (m + 1) * y / (Nat.factorial (2 * (m + 1) + p) : ℝ) ≤
    (1 / 2 : ℝ) ^ m * y / (Nat.factorial (2 * m + p) : ℝ) := by
  have hf : 0 < (Nat.factorial (2 * m + p) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have he : (Nat.factorial (2 * m + p) : ℝ) ≤ Nat.factorial (2 * (m + 1) + p) := by
    exact_mod_cast Nat.factorial_le (show 2 * m + p ≤ 2 * (m + 1) + p by omega)
  refine (div_le_div_of_nonneg_left (by positivity) hf he).trans ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hy) hf.le
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

private theorem trig_estimates {x : ℝ} (hx : 0 < x) (he : x ^ 2 = 1 / 2) :
    Real.cos x ≤ 631330340499026305187 / 830430552124293120000 ∧
    48065069817327742592279 / 52317124783830466560000 * x ≤ Real.sin x := by
  have hcos : HasSum (fun n : ℕ => (-1 : ℝ) ^ n *
      ((1 / 2) ^ n * 1 / (Nat.factorial (2 * n + 0) : ℝ))) (Real.cos x) := by
    apply (Real.hasSum_cos x).congr_fun
    intro n
    rw [pow_mul, he, Nat.add_zero]
    ring
  have hsin : HasSum (fun n : ℕ => (-1 : ℝ) ^ n *
      ((1 / 2) ^ n * x / (Nat.factorial (2 * n + 1) : ℝ))) (Real.sin x) := by
    apply (Real.hasSum_sin x).congr_fun
    intro n
    rw [pow_succ, pow_mul, he]
    ring
  have hc := alternating_side hcos (term_decreases 0 zero_le_one) (N := 11) (c := -1) (by norm_num)
  have hs := alternating_side hsin (term_decreases 1 hx.le) (N := 10) (c := 1) (by norm_num)
  constructor
  · norm_num [Finset.sum_range_succ, Nat.factorial] at hc
    linarith only [hc]
  · norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith only [hs, hx]

theorem fraction_lt : fraction < ThmD.GD 1 := by
  have hh : 67250070367941164572 / (10:ℝ) ^ 20 < ThmD.HD 1 := by
    rw [ThmD.HD_one]
    let x := (Real.sqrt 2)⁻¹
    have hx : 0 < x := by unfold x; positivity
    have he : x ^ 2 = 1 / 2 := by
      unfold x
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    obtain ⟨hc, hs⟩ := trig_estimates hx he
    have hp : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hs
    change _ < 3 / 2 - x * (Real.cos x / Real.sin x)
    rw [← mul_div_assoc, lt_sub_comm, div_lt_iff₀ hp]
    linarith only [hs, mul_le_mul_of_nonneg_left hc hx.le, hx]
  rw [ThmD.GD_eq]
  unfold fraction
  norm_num
  linarith only [hh]

private theorem keep_constant {c : ℝ} (hc : 0.83 ≤ c)
    (h : ∀ᶠ n : ℕ in atTop, c * full (node n) ≤ mass (node n)) :
    ∀ᶠ n : ℕ in atTop, c * main (node n) + 7 / 5 ≤ mass (node n) := by
  filter_upwards [h, eventually_ge_atTop (4:ℕ)]
    with n hn h4
  have hq : 9 ≤ node n := by
    rw [node_eq]
    have : (4:ℝ) ≤ n := by exact_mod_cast h4
    linarith
  have hi : 1 / (2 * node n) ≤ 1 / 18 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hl := (abs_le.mp (full_estimate n h4)).1
  have hs : 61 / 36 ≤ full (node n) - main (node n) := by linarith only [hl, hi]
  have he := mul_le_mul hc hs (by norm_num) (by linarith)
  linarith only [he, hn]

/-- The loss in the leading coefficient is explicit. The additive term
exceeds the additive term in the simplicity test on all these nodes. -/
theorem eventual_lower (rh : RiemannHypothesis) :
    ∀ᶠ n : ℕ in atTop, fraction * main (node n) + 7 / 5 ≤ mass (node n) := by
  exact keep_constant (by unfold fraction; norm_num)
    (proved_proportion rh (by unfold fraction; norm_num) fraction_lt)

/-- Conditional use of the cumulative bound reported by Sofia de la Cerda at
https://www.riemannzeta.fun/submissions/distinct-shared-gram-k24-r146-v2 .
The external proof is not imported. -/
theorem external_lower (rh : RiemannHypothesis)
    (input : VerticalWindows.DistinctInput (34302470793 / 40000000000))
    {c : ℝ} (hc : 0.83 ≤ c) (hu : c < 34302470793 / 40000000000) :
    ∀ᶠ n : ℕ in atTop, c * main (node n) + 7 / 5 ≤ mass (node n) :=
  keep_constant hc (mass_of_proportion rh input (by linarith) hu)

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.fraction_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fraction_lt

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.eventual_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventual_lower

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.external_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms external_lower

end RiemannResearch.Analysis.CompanionPoisson
