import RiemannResearch.Analysis.LogarithmicFejerAngularArc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic changes of Fourier-polynomial centering

Source: the user-proposed periodic-centering argument following
commit e3be3d734679a4c1a89fc2c47457144adbe200e4.
The exact geometric identity and the diagonal-energy estimate are independent
of prime-pair asymptotics. The final application retains the arithmetic limit
as a hypothesis on either of the equivalent observables.
-/

noncomputable section
open Finset Filter MeasureTheory Set AddCircle
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.FractionalFejer

theorem polynomial_add (I : Finset ℕ) (a b : ℕ → ℝ) (t : Circle₁) :
    polynomial I (fun n => a n + b n) t = polynomial I a t + polynomial I b t := by
  simp only [polynomial, Complex.ofReal_add, add_mul, sum_add_distrib]

theorem integral_power_half_period (I : Finset ℕ) (a : ℕ → ℝ) :
    (∫ x in -(1 / 2 : ℝ)..1 / 2, ‖polynomial I a (x : Circle₁)‖ ^ 2) =
      ∑ n ∈ I, (a n)^2 := by
  have h := integral_polynomial_sq I a
  rw [integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.integral_preimage 1 (-(1 / 2 : ℝ)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at h
  exact h

/-- Any central subinterval costs at most the full diagonal energy. -/
theorem integral_power_le_diagonal (I : Finset ℕ) (a : ℕ → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    (∫ x in -r..r, ‖polynomial I a (x : Circle₁)‖ ^ 2) ≤ ∑ n ∈ I, (a n)^2 := by
  have hc : Continuous (fun x : ℝ => ‖polynomial I a (x : Circle₁)‖ ^ 2) :=
    ((continuous_polynomial I a).norm.pow 2).comp (by fun_prop)
  calc
    _ ≤ ∫ x in -(1 / 2 : ℝ)..1 / 2, ‖polynomial I a (x : Circle₁)‖ ^ 2 := by
      apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) hr'
        (Eventually.of_forall fun x => sq_nonneg _) (hc.intervalIntegrable _ _)
    _ = _ := integral_power_half_period I a

/-- Young's inequality prices both the cross term and the added square. -/
theorem abs_norm_add_sq_sub_le (z w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    |‖z + w‖ ^ 2 - ‖z‖ ^ 2| ≤ ε * ‖z‖ ^ 2 + (1 + 1 / ε) * ‖w‖ ^ 2 := by
  have hd : |‖z + w‖ - ‖z‖| ≤ ‖w‖ := by
    simpa using abs_norm_sub_norm_le (z + w) z
  have hs : ‖z + w‖ + ‖z‖ ≤ 2 * ‖z‖ + ‖w‖ := by
    linarith [norm_add_le z w]
  have hy : 2 * ‖z‖ * ‖w‖ ≤ ε * ‖z‖ ^ 2 + ‖w‖ ^ 2 / ε := by
    by_contra! hn
    have hm := mul_lt_mul_of_pos_right hn hε
    rw [add_mul, div_mul_cancel₀ _ hε.ne'] at hm
    nlinarith [sq_nonneg (ε * ‖z‖ - ‖w‖)]
  calc
    _ = |‖z + w‖ - ‖z‖| * (‖z + w‖ + ‖z‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
      ring
    _ ≤ ‖w‖ * (2 * ‖z‖ + ‖w‖) :=
      mul_le_mul hd hs (by positivity) (norm_nonneg _)
    _ ≤ ε * ‖z‖ ^ 2 + (1 + 1 / ε) * ‖w‖ ^ 2 := by
      simp only [div_eq_mul_inv, one_mul] at hy ⊢
      nlinarith

/-- A bounded correction on the tested interval gives a finite, adjustable
error bound. The input energy is the exact sum of squared coefficients. -/
theorem interval_power_change_bound (I : Finset ℕ) (a b : ℕ → ℝ)
    {r K ε : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hε : 0 < ε)
    (hK : 0 ≤ K)
    (hb : ∀ x ∈ Icc (-r) r, ‖polynomial I b (x : Circle₁)‖ ≤ K) :
    |(∫ x in -r..r, ‖polynomial I (fun n => a n + b n) (x : Circle₁)‖ ^ 2) -
      (∫ x in -r..r, ‖polynomial I a (x : Circle₁)‖ ^ 2)| ≤
      ε * (∑ n ∈ I, (a n)^2) + (1 + 1 / ε) * (2 * r) * K^2 := by
  let P (x : ℝ) := polynomial I a (x : Circle₁)
  let Q (x : ℝ) := polynomial I b (x : Circle₁)
  let f (x : ℝ) := ‖P x + Q x‖^2 - ‖P x‖^2
  let m (x : ℝ) := ε * ‖P x‖^2 + (1 + 1 / ε) * K^2
  have hP : Continuous P := (continuous_polynomial I a).comp (by fun_prop)
  have hQ : Continuous Q := (continuous_polynomial I b).comp (by fun_prop)
  have hf : Continuous f := ((hP.add hQ).norm.pow 2).sub (hP.norm.pow 2)
  have hm : Continuous m := (hP.norm.pow 2).const_mul ε |>.add continuous_const
  have hpoint (x : ℝ) (hx : x ∈ Icc (-r) r) : |f x| ≤ m x := by
    apply (abs_norm_add_sq_sub_le (P x) (Q x) hε).trans
    dsimp [m]
    gcongr
    exact hb x hx
  have hu : (∫ x in -r..r, f x) ≤ ∫ x in -r..r, m x := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (hf.intervalIntegrable _ _) (hm.intervalIntegrable _ _)
    intro x hx
    exact (abs_le.mp (hpoint x hx)).2
  have hl : -(∫ x in -r..r, m x) ≤ ∫ x in -r..r, f x := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on (by linarith)
      (hm.neg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    intro x hx
    exact (abs_le.mp (hpoint x hx)).1
  have hi := abs_le.mpr ⟨hl, hu⟩
  have hmInt : (∫ x in -r..r, m x) =
      ε * (∫ x in -r..r, ‖P x‖^2) + (1 + 1 / ε) * (2 * r) * K^2 := by
    rw [show m = (fun x => ε * ‖P x‖^2 + (1 + 1 / ε) * K^2) from rfl,
      intervalIntegral.integral_add (f := fun x => ε * ‖P x‖^2)
        (g := fun _ => (1 + 1 / ε) * K^2)
        ((hP.norm.pow 2).const_mul ε |>.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hmInt] at hi
  simp_rw [polynomial_add]
  change |(∫ x in -r..r, ‖P x + Q x‖^2) - (∫ x in -r..r, ‖P x‖^2)| ≤ _
  rw [← intervalIntegral.integral_sub (f := fun x => ‖P x + Q x‖^2)
    (g := fun x => ‖P x‖^2) (((hP.add hQ).norm.pow 2).intervalIntegrable _ _)
    ((hP.norm.pow 2).intervalIntegrable _ _)]
  exact hi.trans (add_le_add
    (mul_le_mul_of_nonneg_left (integral_power_le_diagonal I a hr hr') hε.le) le_rfl)

theorem fourier_nat_pow (n : ℕ) (t : Circle₁) :
    fourier (n : ℤ) t = (fourier 1 t)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, ih, pow_succ]

/-- Exact alternating geometric sum, with both annular endpoints. -/
theorem alternating_geometric_exact (a b : ℕ) (hab : a ≤ b) (z : ℂ) :
    (1 + z) * (∑ n ∈ Ioc a b, (-z)^n) = (-z)^(a+1) - (-z)^(b+1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      rw [sum_Ioc_succ_top hab, mul_add, ih]
      simp only [pow_succ]
      ring

/-- The annular alternating sum is bounded away from its half-period pole. -/
theorem alternating_geometric_bound (a b : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    {c : ℝ} (hc : 0 < c) (hden : c ≤ ‖1 + z‖) :
    ‖∑ n ∈ Ioc a b, (-z)^n‖ ≤ 2 / c := by
  by_cases hab : a ≤ b
  · have he := congrArg norm (alternating_geometric_exact a b hab z)
    rw [norm_mul] at he
    have hn : ‖(-z)^(a+1) - (-z)^(b+1)‖ ≤ 2 := by
      convert norm_sub_le ((-z)^(a+1)) ((-z)^(b+1)) using 1 <;>
        norm_num [norm_pow, norm_neg, hz]
    apply (le_div_iff₀ hc).mpr
    nlinarith [mul_le_mul_of_nonneg_right hden
      (norm_nonneg (∑ n ∈ Ioc a b, (-z)^n))]
  · simp only [Finset.Ioc_eq_empty_of_le (by omega : b ≤ a), sum_empty, norm_zero]
    exact div_nonneg (by norm_num) hc.le

end RiemannResearch.Analysis.FractionalFejer
