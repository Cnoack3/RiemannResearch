/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoFourierTwins
import RiemannResearch.Analysis.FMZBandReconstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signed Pareto covariance on a refined wheel

For the dyadic gap-two test in paper 2261, first invert the centered Pareto
rows, then split the zero evaluation over congruence classes. The signed
within-class term is an average of products of first differences. The
remaining term is controlled by two *one-row* mean square budgets. Neither
the analytic budgets nor cancellation inside the classes are assumed proved.
-/

noncomputable section
open Finset AddCircle Filter Topology

namespace RiemannResearch.Analysis.ParetoWheelCovariance
open ParetoFourierTwins PrimeWordSampling FMZBands

def left (N : ℕ) (c : ℕ → ℝ) (n : ℕ) := ParetoFourierTwins.bit N n - c n

def right (N : ℕ) (d : ℕ → ℝ) (n : ℕ) := ParetoFourierTwins.bit N (n+2) - d n

theorem centered_inverse {I : Finset ℕ} {N n : ℕ} (c d : ℕ → ℝ)
    (hn : n ∈ I) (hl : 1 < n) (hu : n + 2 ≤ N) :
    fourierCoeff (cross I (left N c) (right N d)) (n : ℤ) =
      (((primeBit n - c n) * (primeBit (n+2) - d n) : ℝ) : ℂ) := by
  rw [cross_eq_wave, wave_coeff _ _ hn]
  simp only [left, right, bit_exact hl (by omega : n ≤ N),
    bit_exact (by omega : 1 < n+2) hu]

theorem zero_eval (I : Finset ℕ) (u v : ℕ → ℝ) :
    (cross I u v 0).re = ∑ n ∈ I, u n * v n := by
  rw [cross_eq_wave]
  simp [wave, Complex.re_sum]

def marginal (I : Finset ℕ) (c d : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, (primeBit n * d n + c n * primeBit (n+2) - c n * d n)

theorem count_split {I : Finset ℕ} {N : ℕ} (c d : ℕ → ℝ)
    (h : ∀ n ∈ I, 1 < n ∧ n + 2 ≤ N) :
    (twinCount I : ℝ) = (cross I (left N c) (right N d) 0).re + marginal I c d := by
  rw [count_bits, zero_eval, marginal, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := h n hn
  simp only [left, right, bit_exact hl (by omega : n ≤ N),
    bit_exact (by omega : 1 < n+2) hu]
  ring

def cell (I : Finset ℕ) (Q a : ℕ) := I.filter fun n => n % Q = a

def projected (J : Finset ℕ) (u v : ℕ → ℝ) : ℝ :=
  (∑ n ∈ J, u n) * (∑ n ∈ J, v n) / (J.card : ℝ)

def differences (J : Finset ℕ) (u v : ℕ → ℝ) : ℝ :=
  (∑ n ∈ J, ∑ m ∈ J, (u n - u m) * (v n - v m)) / (2 * (J.card : ℝ))

theorem cell_split (J : Finset ℕ) (u v : ℕ → ℝ) :
    ∑ n ∈ J, u n * v n = differences J u v + projected J u v := by
  by_cases h : J = ∅
  · simp [h,differences,projected]
  have hc : (J.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
  have inner (n : ℕ) :
      ∑ m ∈ J, (u n - u m) * (v n - v m) =
        (J.card : ℝ) * (u n * v n) - u n * (∑ m ∈ J, v m) -
        (∑ m ∈ J, u m) * v n + ∑ m ∈ J, u m * v m := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← sum_mul]
    ring
  unfold differences projected
  simp_rw [inner]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, ← mul_sum]
  field_simp
  ring

def coarse (I : Finset ℕ) (Q : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range Q, projected (cell I Q a) u v

def fine (I : Finset ℕ) (Q : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range Q, differences (cell I Q a) u v

theorem split (I : Finset ℕ) {Q : ℕ} (hq : 0 < Q) (u v : ℕ → ℝ) :
    (cross I u v 0).re = fine I Q u v + coarse I Q u v := by
  rw [zero_eval, fine, coarse, ← sum_add_distrib]
  simp_rw [← cell_split, cell, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp [Nat.mod_lt n hq]

theorem coarse_budget (I : Finset ℕ) (Q : ℕ) (u v : ℕ → ℝ) :
    2 * |coarse I Q u v| ≤ coarse I Q u u + coarse I Q v v := by
  unfold coarse
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  unfold projected
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (cell I Q a).card : (0:ℝ) ≤ _),
    ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_mul]
  nlinarith [sq_nonneg (|(∑ n ∈ cell I Q a, u n)| - |(∑ n ∈ cell I Q a, v n)|),
    sq_abs (∑ n ∈ cell I Q a, u n), sq_abs (∑ n ∈ cell I Q a, v n)]

theorem count_budget {I : Finset ℕ} {N Q : ℕ} (hq : 0 < Q) (c d : ℕ → ℝ)
    (h : ∀ n ∈ I, 1 < n ∧ n + 2 ≤ N) :
    2 * |(twinCount I : ℝ) - marginal I c d - fine I Q (left N c) (right N d)| ≤
      coarse I Q (left N c) (left N c) + coarse I Q (right N d) (right N d) := by
  rw [count_split c d h, split I hq, add_sub_cancel_right, add_sub_cancel_left]
  exact coarse_budget _ _ _ _

/-- A one-row mean-square estimate controls the projection even for unequal
class sizes. The inequality involving H is only needed on occupied classes. -/
theorem coarse_le (I : Finset ℕ) (Q : ℕ) (u : ℕ → ℝ) (H : ℝ)
    (h : ∀ a ∈ range Q, (cell I Q a).Nonempty → H ≤ ((cell I Q a).card : ℝ)) :
    H * coarse I Q u u ≤ ∑ a ∈ range Q, (∑ n ∈ cell I Q a, u n)^2 := by
  rw [coarse, mul_sum]
  apply sum_le_sum
  intro a ha
  by_cases he : (cell I Q a).Nonempty
  · have hp : (0:ℝ) < ((cell I Q a).card : ℝ) := by exact_mod_cast card_pos.mpr he
    rw [projected, ← pow_two, ← mul_div_assoc, div_le_iff₀ hp, mul_comm H]
    exact mul_le_mul_of_nonneg_left (h a ha he) (sq_nonneg _)
  · simp [projected, not_nonempty_iff_eq_empty.mp he]

/-- Conditional reduction to the signed within-class differences. The two
analytic limits here are inputs, not consequences of the Fourier identities. -/
theorem limit_iff
    (I : ℕ → Finset ℕ) (N Q : ℕ → ℕ) (c d : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (S : ℝ)
    (hq : ∀ x, 0 < Q x) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, ∀ n ∈ I x, 1 < n ∧ n + 2 ≤ N x)
    (hm : Tendsto (fun x => w x * marginal (I x) (c x) (d x)) atTop (𝓝 S))
    (he : Tendsto (fun x => w x * (coarse (I x) (Q x) (left (N x) (c x)) (left (N x) (c x)) +
        coarse (I x) (Q x) (right (N x) (d x)) (right (N x) (d x)))) atTop (𝓝 0)) :
    Tendsto (fun x => w x * (twinCount (I x) : ℝ)) atTop (𝓝 S) ↔
    Tendsto (fun x => w x * fine (I x) (Q x) (left (N x) (c x)) (right (N x) (d x)))
      atTop (𝓝 0) := by
  let r := fun x => w x * coarse (I x) (Q x) (left (N x) (c x)) (right (N x) (d x))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hneg := he.neg
    rw [neg_zero] at hneg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg he ?_ ?_
    · intro x
      dsimp [r]
      rw [← mul_neg]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      have hb := coarse_budget (I x) (Q x) (left (N x) (c x)) (right (N x) (d x))
      linarith [neg_le_abs (coarse (I x) (Q x) (left (N x) (c x)) (right (N x) (d x))),
        abs_nonneg (coarse (I x) (Q x) (left (N x) (c x)) (right (N x) (d x)))]
    · intro x
      dsimp [r]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      have hb := coarse_budget (I x) (Q x) (left (N x) (c x)) (right (N x) (d x))
      linarith [le_abs_self (coarse (I x) (Q x) (left (N x) (c x)) (right (N x) (d x))),
        abs_nonneg (coarse (I x) (Q x) (left (N x) (c x)) (right (N x) (d x)))]
  constructor
  · intro ht
    have hc := (ht.sub hm).sub hr
    rw [sub_self,sub_zero] at hc
    refine hc.congr' ?_
    filter_upwards with x
    dsimp [r]
    rw [count_split _ _ (h x), split _ (hq x)]
    ring
  · intro hf
    have hc := (hf.add hr).add hm
    rw [zero_add,zero_add] at hc
    refine hc.congr' ?_
    filter_upwards with x
    dsimp [r]
    rw [count_split _ _ (h x), split _ (hq x)]
    ring

/-- Changing either row by a class-constant function leaves the signed
within-class term unchanged. This covers two different centers at once. -/
theorem fine_invariant (I : Finset ℕ) (Q : ℕ) (u v c d : ℕ → ℝ) :
    fine I Q (fun n => u n - c (n % Q)) (fun n => v n - d (n % Q)) =
      fine I Q u v := by
  unfold fine
  refine sum_congr rfl fun a _ => ?_
  unfold differences
  congr 1
  refine sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
  dsimp only
  rw [(mem_filter.mp hn).2, (mem_filter.mp hm).2]
  ring

/-- Finite error estimate for the product of class totals A and B against
independent models M and N. No assumption on their joint distribution. -/
theorem model_budget (A B M N ε : ℝ) (hε : 0 ≤ ε) :
    2 * ε * |A * B - M * N| ≤
      (1 + ε) * ((A - M)^2 + (B - N)^2) + ε^2 * (M^2 + N^2) := by
  rcases le_total (A*B-M*N) 0 with h|h
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (A-M+ε*N), sq_nonneg (B-N+ε*M),
      mul_nonneg hε (sq_nonneg ((A-M)+(B-N)))]
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (A-M-ε*N), sq_nonneg (B-N-ε*M),
      mul_nonneg hε (sq_nonneg ((A-M)-(B-N)))]

/-- Sum the one-row budgets over arbitrary occupied cells, with reciprocal
sizes in w. This retains the sign in the sum before taking absolute values. -/
theorem total_model_budget (J : Finset ℕ) (w A B M N : ℕ → ℝ)
    (hw : ∀ a ∈ J, 0 ≤ w a) (ε : ℝ) (hε : 0 ≤ ε) :
    2 * ε * |∑ a ∈ J, w a * (A a * B a - M a * N a)| ≤
      (1 + ε) * (∑ a ∈ J, w a * ((A a - M a)^2 + (B a - N a)^2)) +
      ε^2 * (∑ a ∈ J, w a * (M a^2 + N a^2)) := by
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
    (by positivity : 0 ≤ 2 * ε)) ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [abs_mul, abs_of_nonneg (hw a ha)]
  linarith only [mul_le_mul_of_nonneg_left (model_budget (A a) (B a) (M a) (N a) ε hε) (hw a ha)]

/--
info: 'RiemannResearch.Analysis.ParetoWheelCovariance.centered_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_inverse

/--
info: 'RiemannResearch.Analysis.ParetoWheelCovariance.count_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms count_budget

/--
info: 'RiemannResearch.Analysis.ParetoWheelCovariance.coarse_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coarse_le

/--
info: 'RiemannResearch.Analysis.ParetoWheelCovariance.fine_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fine_invariant

/--
info: 'RiemannResearch.Analysis.ParetoWheelCovariance.total_model_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms total_model_budget

/--
info: 'RiemannResearch.Analysis.ParetoWheelCovariance.limit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_iff

end RiemannResearch.Analysis.ParetoWheelCovariance
