import RiemannResearch.Analysis.FiniteDirichletTaylor
import Mathlib.Tactic

/-! Explicit truncation error for the integer Dirichlet moments on Re(c)=2.
The finite length X uses d<X, so the telescoping bound starts at X−1. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FourEdgeDirichletHead
open FiniteDirichletTaylor

private theorem log_pow_le {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    (Real.log x)^k ≤ ((k.factorial : ℝ) * 2^k) * Real.sqrt x := by
  have hp : 0 < x := by linarith
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (x := Real.log x / 2)
    (div_nonneg (Real.log_nonneg hx) (by norm_num)) k
  rw [Real.exp_half, Real.exp_log hp, div_pow] at h
  have h' := (div_le_iff₀ (by positivity : (0:ℝ)<2^k)).mp ((div_le_iff₀ hf).mp h)
  nlinarith only [h']

private theorem log_iterate (k d : ℕ) :
    (LSeries.logMul^[k] (1 : ℕ → ℂ)) d = Complex.log d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change Complex.log d * (LSeries.logMul^[k] (1 : ℕ → ℂ)) d = _
    rw [ih, pow_succ]; ring

private theorem term_le {c : ℂ} (hc : c.re=2) (k : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    ‖LSeries.term (LSeries.logMul^[k] (1 : ℕ → ℂ)) c d‖ ≤
      ((k.factorial : ℝ) * 2^k) / ((d:ℝ)*Real.sqrt d) := by
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : 0 < (d:ℝ) := by linarith
  have hb := log_pow_le h1 k
  have hs := Real.sq_sqrt hp.le
  have hsp := Real.sqrt_pos.mpr hp
  rw [LSeries.norm_term_eq, if_neg (by omega), log_iterate, norm_pow,
      ← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg h1), hc, Real.rpow_two]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos hp hsp)).mpr
  calc
    _ ≤ ((k.factorial : ℝ) * 2^k * Real.sqrt d) * ((d:ℝ) * Real.sqrt d) :=
      mul_le_mul_of_nonneg_right hb (mul_pos hp hsp).le
    _ = _ := by linear_combination (k.factorial : ℝ) * 2^k * (d:ℝ) * hs

private def tail (x : ℕ) : ℝ := 2 / Real.sqrt ((x:ℝ)-1)

private theorem telescopes {d : ℕ} (hd : 2 ≤ d) :
    1 / ((d:ℝ)*Real.sqrt d) ≤ tail d - tail (d+1) := by
  have hx : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  let a := Real.sqrt ((d:ℝ)-1)
  let b := Real.sqrt (d:ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr hp
  have hle : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a^2 = (d:ℝ)-1 := Real.sq_sqrt (by linarith)
  have hb2 : b^2 = (d:ℝ) := Real.sq_sqrt hp.le
  have hdb : (b-a)*(a+b)=1 := by nlinarith only [ha2,hb2]
  have hab : a*b ≤ (d:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_right hle hb.le,hb2]
  have hm : a ≤ 2*(d:ℝ)*(b-a) := by
    apply le_of_mul_le_mul_right (a := a+b) _ (by linarith)
    calc a*(a+b) ≤ 2*(d:ℝ) := by nlinarith only [ha2,hab,hx]
         _ = (2*(d:ℝ)*(b-a))*(a+b) := by rw [mul_assoc, hdb, mul_one]
  unfold tail
  push_cast
  simp only [add_sub_cancel_right]
  change 1 / ((d:ℝ)*b) ≤ 2/a - 2/b
  field_simp [ha.ne',hb.ne',hp.ne']
  nlinarith only [hm]

private theorem increment {c : ℂ} (hc : c.re=2) (k : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    ‖jet c k (N+1)-jet c k N‖ ≤
    (k.factorial * (2:ℝ)^k) * (tail N-tail (N+1)) := by
  rw [jet, jet, Finset.sum_range_succ, mul_add, add_sub_cancel_left, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (term_le hc k hN).trans (by
    rw [div_eq_mul_inv, ← one_div ((N:ℝ)*Real.sqrt N)]
    exact mul_le_mul_of_nonneg_left (telescopes hN) (by positivity))

/-- The exact error in the k-th Dirichlet jet is bounded uniformly on Re(c)=2. -/
theorem jet_error {c : ℂ} (hc : c.re=2) (k X : ℕ) (hX : 2 ≤ X) :
    ‖iteratedDeriv k riemannZeta c - jet c k X‖ ≤
      (k.factorial * (2:ℝ)^k) * (2/Real.sqrt ((X:ℝ)-1)) := by
  let C : ℝ := k.factorial * 2^k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hNX (N : ℕ) (hN : X ≤ N) :
      ‖jet c k N - jet c k X‖ ≤ C * (tail X-tail N) := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      exact (norm_sub_le_norm_sub_add_norm_sub (jet c k (N+1)) (jet c k N) (jet c k X)).trans
        (by linarith only [ih, increment hc k (hX.trans hN)])
  apply le_of_tendsto ((jet_tendsto (c:=c) (by rw [hc]; norm_num) k).sub_const (jet c k X)).norm
  filter_upwards [eventually_ge_atTop X] with N hN
  have ht : 0 ≤ tail N := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  exact (hNX N hN).trans (mul_le_mul_of_nonneg_left (sub_le_self _ ht) hC)

def exactHead (q J : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range J, (k.factorial : ℂ)⁻¹ • (s-center s)^k •
    iteratedDeriv (k+q) riemannZeta (center s)

private theorem head_bound (q J X : ℕ) (s : ℂ) {D : ℝ} (hD : ‖s-center s‖ ≤ D)
    (hX : 2 ≤ X) :
    ‖reading q (J,X) s - exactHead q J s‖ ≤ ∑ k ∈ Finset.range J,
      (k.factorial:ℝ)⁻¹ * (D^k * (((k+q).factorial * (2:ℝ)^(k+q)) *
        (2/Real.sqrt ((X:ℝ)-1)))) := by
  unfold reading exactHead
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  simp only [← smul_sub, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
  have hk := jet_error (c:=center s) rfl (k+q) X hX
  rw [norm_sub_rev] at hk
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  gcongr

theorem value_head_error (J X : ℕ) (s : ℂ) {D : ℝ} (hD : ‖s-center s‖ ≤ D)
    (hX : 2 ≤ X) : ‖reading 0 (J,X) s - exactHead 0 J s‖ ≤
      (2/Real.sqrt ((X:ℝ)-1)) * ∑ k ∈ Finset.range J, (2*D)^k := by
  apply (head_bound 0 J X s hD hX).trans_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hf : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  simp only [Nat.add_zero, mul_pow]
  field_simp [hf] <;> ring

theorem derivative_head_error (J X : ℕ) (s : ℂ) {D : ℝ} (hD : ‖s-center s‖ ≤ D)
    (hX : 2 ≤ X) : ‖reading 1 (J,X) s - exactHead 1 J s‖ ≤
      (4/Real.sqrt ((X:ℝ)-1)) * ∑ k ∈ Finset.range J, ((k:ℝ)+1)*(2*D)^k := by
  apply (head_bound 1 J X s hD hX).trans_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hf : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, mul_pow]
  ring_nf
  field_simp [hf] <;> ring

#print axioms jet_error
#print axioms value_head_error
#print axioms derivative_head_error
end RiemannResearch.Analysis.FourEdgeDirichletHead
