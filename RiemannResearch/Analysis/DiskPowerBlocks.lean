/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DiskPowerDetection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Detection on a prescribed block of powers

Source: The Critical Line, signed prime average. This is a Turán-type
estimate for the disk poles. We use the project's one_sided_peak at
stride M and propagate the first n readings forward by removing one
base at a time. The resulting loss permits a short terminal block in
the prime test. Repeated bases and collisions under powering are allowed.

Source: user-provided argument for the binomial loss. Pascal's recurrence
sums the eliminated trace without taking a second maximum over time.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.DiskPowerDetection

variable {ι : Type*}

def traceAt (S : Finset ι) (z c : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ S, c i * z i ^ j

/-- Exact first-order difference eliminates the chosen occurrence. -/
theorem trace_step [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S)
    (z c : ι → ℂ) (j : ℕ) :
    traceAt (insert a S) z c (j+1) - z a * traceAt (insert a S) z c j =
      traceAt S z (fun i => c i * (z i - z a)) j := by
  simp only [traceAt, Finset.sum_insert ha, mul_add, Finset.mul_sum]
  rw [add_sub_add_comm, show c a * z a ^ (j+1) - z a * (c a * z a ^ j) = 0 by
    rw [pow_succ]; ring, zero_add, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- The empty trace has zero cost. Otherwise the last term has degree n-1. -/
def binomialLoss (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, 2 ^ j * (k.choose j : ℝ)

theorem binomialLoss_nonneg (n k : ℕ) : 0 ≤ binomialLoss n k := by
  unfold binomialLoss
  exact Finset.sum_nonneg fun _ _ => by positivity

@[simp] theorem binomialLoss_empty (k : ℕ) : binomialLoss 0 k = 0 := by
  simp [binomialLoss]

@[simp] theorem binomialLoss_start (n : ℕ) : binomialLoss (n+1) 0 = 1 := by
  simp [binomialLoss, Finset.sum_range_succ']

/-- Discrete antiderivative of twice the preceding loss. -/
theorem binomialLoss_step (n k : ℕ) :
    binomialLoss (n+1) (k+1) = binomialLoss (n+1) k + 2 * binomialLoss n k := by
  unfold binomialLoss
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (n := n) (f := fun j =>
    (2:ℝ)^j * (k.choose j : ℝ))]
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, mul_one, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h : (∑ j ∈ Finset.range n, (2:ℝ)^(j+1) * (k.choose j : ℝ)) =
      ∑ j ∈ Finset.range n, 2 * (2^j * (k.choose j : ℝ)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [h]
  ring

theorem binomialLoss_mono (n : ℕ) : Monotone (binomialLoss n) := by
  refine monotone_nat_of_le_succ fun k => ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [binomialLoss_step]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (binomialLoss_nonneg _ _))

/-- Direct comparison with the old loss, already saving a full factor
of 1 + 2k before using the variable-count estimate. -/
theorem binomialLoss_degree (d k : ℕ) :
    binomialLoss (d+1) k ≤ (1 + 2*(k:ℝ))^d := by
  induction d with
  | zero => simp [binomialLoss]
  | succ d ih =>
    let Q := (1 + 2*(k:ℝ))^d
    have hQ : 1 ≤ Q := one_le_pow₀ (by simp)
    have hu : ∀ l ≤ k, binomialLoss (d+1+1) l ≤ 1 + 2*(l:ℝ)*Q := by
      intro l hl
      induction l with
      | zero => simp
      | succ l ihl =>
        have hh : binomialLoss (d+1) l ≤ Q :=
          (binomialLoss_mono _ (Nat.le_of_succ_le hl)).trans ih
        rw [binomialLoss_step]
        push_cast
        linarith only [ihl (Nat.le_of_succ_le hl),hh]
    rw [pow_succ]
    change _ ≤ Q * _
    linarith only [hu k le_rfl,hQ]

/-- Exponential generating bound for variable numbers of poles. For d > 0
and d ≤ 2k, use q = d/(2k) to obtain (2 e k/d)^d. -/
theorem binomialLoss_tilt (d k : ℕ) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) :
    q^d * binomialLoss (d+1) k ≤ (1+2*q)^k := by
  induction k generalizing d with
  | zero =>
    rw [binomialLoss_start, mul_one, pow_zero]
    exact pow_le_one₀ hq h1
  | succ k ih =>
    rw [binomialLoss_step, pow_succ (1+2*q)]
    cases d with
    | zero =>
      rw [binomialLoss_empty, mul_zero, add_zero]
      exact (ih 0).trans (le_mul_of_one_le_right (by positivity) (by simp [hq]))
    | succ d =>
      have hs := mul_le_mul_of_nonneg_right (ih d) (show 0 ≤ 2*q by positivity)
      linarith only [ih (d+1), hs, show q^(d+1) * (2 * binomialLoss (d+1) k) =
        q^d * binomialLoss (d+1) k * (2*q) by rw [pow_succ]; ring]

/-- Propagate a block to its actual offset k. No separation, distinctness,
or nonvanishing condition on the bases is needed. -/
theorem power_propagation (S : Finset ι) (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    {B : ℝ} (h : ∀ j < S.card, ‖traceAt S z c j‖ ≤ B) (k : ℕ) :
    ‖traceAt S z c k‖ ≤ binomialLoss S.card k * B := by
  classical
  induction S using Finset.induction_on generalizing c B k with
  | empty => simp [traceAt]
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h ⊢
    let f := traceAt (insert a S) z c
    let g := traceAt S z (fun i => c i * (z i - z a))
    have hd (j : ℕ) : f (j+1) - z a * f j = g j := trace_step ha z c j
    have hm (j : ℕ) : ‖z a * f j‖ ≤ ‖f j‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz a)
    have hg : ∀ j < S.card, ‖g j‖ ≤ 2*B := by
      intro j hj
      rw [← hd]
      have h₀ : ‖f j‖ ≤ B := h j (by omega)
      have h₁ : ‖f (j+1)‖ ≤ B := h (j+1) (by omega)
      exact (norm_sub_le _ _).trans (by linarith only [h₁,hm j,h₀])
    have hi (l : ℕ) : ‖g l‖ ≤ binomialLoss S.card l * (2*B) :=
      ih (fun i => c i * (z i - z a)) hg l
    change ‖f k‖ ≤ _
    induction k with
    | zero => simpa only [binomialLoss_start, one_mul] using h 0 (Nat.succ_pos _)
    | succ k ihk =>
      rw [show f (k+1) = g k + z a * f k from sub_eq_iff_eq_add.mp (hd k),
        binomialLoss_step]
      refine (norm_add_le _ _).trans ?_
      linarith only [hi k, hm k, ihk]

/-- Worst offset from the start to a detected multiple, including the
subtraction of the starting order. -/
def blockLoss (n M : ℕ) : ℝ := binomialLoss n (M * (8*n) - M)

theorem blockLoss_nonneg (n M : ℕ) : 0 ≤ blockLoss n M := binomialLoss_nonneg _ _

/-- A normalized power sum cannot stay small throughout any prescribed
block of n consecutive powers, including M = 0. -/
theorem block_power_peak [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (i : ι) (hi : ‖z i‖ = 1) (M : ℕ) :
    ∃ j < Fintype.card ι, 1 / 4 <
      blockLoss (Fintype.card ι) M *
        ‖∑ a, z a ^ (M+j)‖ := by
  classical
  let n := Fintype.card ι
  let T := M*(8*n)-M
  let c (a : ι) := z a ^ M
  let p := traceAt Finset.univ z c
  have he (k : ℕ) : p k = ∑ a, z a ^ (M+k) := by simp only [p, traceAt, c, pow_add]
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range n) (fun k => ‖p k‖)
    ⟨0, Finset.mem_range.mpr hn⟩
  have hb : ∀ k < (Finset.univ : Finset ι).card, ‖p k‖ ≤ ‖p j‖ := by
    simpa only [Finset.card_univ, Finset.mem_range, n] using hmax
  obtain ⟨m,hm,hupper,hpeak⟩ := one_sided_peak (fun a => z a ^ M)
    (fun a => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz a))
    i (by rw [norm_pow,hi,one_pow])
  let k := M*m-M
  have hk : k ≤ T := Nat.sub_le_sub_right (Nat.mul_le_mul_left M hupper) M
  have heq : M+k = M*m := Nat.add_sub_of_le (Nat.le_mul_of_pos_right M hm)
  have hl : 1/4 < (p k).re := by
    rw [he, heq, Complex.re_sum]
    simpa only [pow_mul] using hpeak
  refine ⟨j, Finset.mem_range.mp hj, ?_⟩
  rw [← he j]
  have hu := power_propagation Finset.univ z c hz hb k
  rw [Finset.card_univ] at hu
  exact (hl.trans_le (Complex.re_le_norm _)).trans_le (hu.trans
    (mul_le_mul_of_nonneg_right (binomialLoss_mono n hk) (norm_nonneg (p j))))

/-- The signed sum on a conjugate double is real. This is essential
when the instrument only reads the real part of the original trace. -/
theorem conj_double_sum [Fintype ι] (z : ι → ℂ) (k : ℕ) :
    (∑ i : ι ⊕ ι, (Sum.elim z (fun j => conj (z j)) i)^k) =
      ((2 * ∑ j, (z j ^ k).re : ℝ) : ℂ) := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_sum]
  rw [Complex.add_conj, Complex.re_sum]

/-- A signed real trace is detected in twice the complex block length.
The absolute value is indispensable at a prescribed starting order. -/
theorem real_block_peak [Fintype ι] (z : ι → ℂ)
    {R : ℝ} (hR : 0 < R) (hz : ∀ i, ‖z i‖ ≤ R)
    (i : ι) (hi : ‖z i‖ = R) (M : ℕ) :
    ∃ j < 2 * Fintype.card ι, R^(M+j) / 4 <
      blockLoss (2 * Fintype.card ι) M * |2 * ∑ a, (z a ^ (M+j)).re| := by
  let u : ι ⊕ ι → ℂ := Sum.elim z (fun j => conj (z j))
  let w (a : ι ⊕ ι) := u a / (R : ℂ)
  have hn (a : ι ⊕ ι) : ‖w a‖ = ‖u a‖ / R := by
    rw [show w a = u a / (R:ℂ) from rfl, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
  have hw (a : ι ⊕ ι) : ‖w a‖ ≤ 1 := by
    rw [hn, div_le_one hR]
    cases a with
    | inl j => exact hz j
    | inr j => simpa [u] using hz j
  have ha : ‖w (Sum.inl i)‖ = 1 := by
    rw [hn, show ‖u (Sum.inl i)‖ = R from hi, div_self hR.ne']
  obtain ⟨j,hj,hp⟩ := block_power_peak w hw _ ha M
  rw [Fintype.card_sum, ← two_mul] at hj hp
  refine ⟨j,hj,?_⟩
  have hsum (m : ℕ) : (∑ a, w a ^ m) = (∑ a, u a ^ m) / (R:ℂ)^m := by
    simp only [w, div_pow]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hsum] at hp
  rw [show (∑ a, u a ^ (M+j)) = _ from conj_double_sum z (M+j),
    norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hR, ← mul_div_assoc] at hp
  linarith only [(lt_div_iff₀ (pow_pos hR (M+j))).mp hp]

/-- A coarse estimate uniform over block starts, used when an exponential
growth rate swamps even the whole binomial expansion. -/
theorem blockLoss_le_pow (n M : ℕ) :
    blockLoss n M ≤ ((3:ℝ)^(8*n))^M := by
  rw [← pow_mul, Nat.mul_comm (8*n)]
  refine (binomialLoss_mono n (Nat.sub_le (M*(8*n)) M)).trans ?_
  cases n with
  | zero => simp
  | succ d =>
    have h := binomialLoss_tilt d (M*(8*(d+1))) (q := 1) zero_le_one le_rfl
    rw [one_pow, one_mul, mul_one, show (1:ℝ)+2=3 by norm_num] at h
    exact h

#print axioms conj_double_sum
#print axioms real_block_peak
#print axioms blockLoss_le_pow

#print axioms trace_step
#print axioms binomialLoss_step
#print axioms binomialLoss_degree
#print axioms binomialLoss_tilt
#print axioms power_propagation
#print axioms block_power_peak

end RiemannResearch.Analysis.DiskPowerDetection
