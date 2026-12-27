import RiemannResearch.Analysis.TwinLogSeparation
import RiemannResearch.Analysis.TwinLogInversion
import RiemannResearch.Analysis.TwinLogTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The signed trigonometric integral on the finite band

No analytic estimate on the prime polynomial is taken as an input.
The strict sign infinitely often remains a separate question.
-/
noncomputable section
open Finset MeasureTheory
namespace RiemannResearch.Analysis.TwinLogFilter

def power (S : Finset ℕ) (v : ℝ) : ℝ :=
  (∑ p ∈ S, Real.cos (v*Real.log p))^2 + (∑ p ∈ S, Real.sin (v*Real.log p))^2

def energy (X : ℝ) (S : Finset ℕ) (u : ℝ) :=
  Real.cos (3*u/2) * power S (X*u)

def band (k : ℕ) := Set.Icc (-(16*(k:ℝ))) (16*k)

def signed (X : ℝ) (S : Finset ℕ) :=
  (∫ u in band (degree X), weight (degree X) u * energy X S u) / (2*Real.pi)

def J (X : ℝ) := signed X (primes X)

theorem energy_expand (X : ℝ) (S : Finset ℕ) (u : ℝ) :
    energy X S u = ∑ p ∈ S, ∑ q ∈ S, Real.cos (u * offset X p q) := by
  let c (p : ℕ) := Real.cos (X*u*Real.log p)
  let s (p : ℕ) := Real.sin (X*u*Real.log p)
  have h (p q : ℕ) : Real.cos (u * offset X p q) =
      Real.cos (3*u/2) * (c p * c q + s p * s q) +
      Real.sin (3*u/2) * (c p * s q - s p * c q) := by
    rw [show u * offset X p q = (X*u*Real.log q - X*u*Real.log p) - 3*u/2 by
      unfold offset; ring, Real.cos_sub, Real.cos_sub, Real.sin_sub]
    unfold c s
    ring
  simp_rw [h]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  unfold energy power c s
  ring

theorem energy_abs (X : ℝ) (S : Finset ℕ) (u : ℝ) :
    |energy X S u| ≤ (S.card : ℝ)^2 := by
  rw [energy_expand]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ =>
      Real.abs_cos_le_one (u * offset X p q))).trans (by simp [sq]))

theorem full {X : ℝ} (hx : 16 ≤ X) :
    (∫ u : ℝ, weight (degree X) u * energy X (primes X) u) / (2*Real.pi) =
      ((hits X).card : ℝ) := by
  have hi (p q : ℕ) : Integrable (fun u : ℝ =>
      weight (degree X) u * Real.cos (u * offset X p q)) := by
    refine (weight_integrable (degree_bounds hx).1).mono
      (Continuous.aestronglyMeasurable (by unfold weight; fun_prop)) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [← exact_sum hx]
  simp_rw [energy_expand, mul_sum]
  rw [integral_finsetSum (primes X) (fun p _ => integrable_finsetSum (primes X)
    (fun q _ => hi p q)), sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum (primes X) (fun q _ => hi p q), sum_div]
  rfl

theorem truncation {X : ℝ} (hx : 16 ≤ X) :
    |J X - ((hits X).card : ℝ)| ≤ 2*X^2/(Real.pi * degree X * 2^degree X) := by
  let k := degree X
  have hk : 0 < k := (degree_bounds hx).1
  let S := band k
  have hs : MeasurableSet S := measurableSet_Icc
  let f := fun u => weight k u * energy X (primes X) u
  have hdom := (weight_integrable hk).abs.const_mul (X^2)
  have hnorm (u : ℝ) : ‖f u‖ ≤ X^2 * |weight k u| := by
    unfold f
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((energy_abs _ _ _).trans
      (pow_le_pow_left₀ (by positivity) (card_bound hx) 2)) (abs_nonneg _)
  have hi : Integrable f := hdom.mono' (Continuous.aestronglyMeasurable
    (by unfold f weight energy power; fun_prop)) (Filter.Eventually.of_forall hnorm)
  have ht : |∫ u in Sᶜ, f u| ≤ X^2 * (4 / ((k:ℝ)*2^k)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on hi.norm.integrableOn hdom.integrableOn hs.compl
      (fun u _ => hnorm u)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (weight_tail hk) (sq_nonneg _)
  rw [abs_sub_comm, ← full hx]
  change |(∫ u, f u) / (2*Real.pi) - (∫ u in S, f u)/(2*Real.pi)| ≤
    2*X^2/(Real.pi * k * 2^k)
  rw [← sub_div, ← integral_add_compl hs hi, add_sub_cancel_left, abs_div,
      abs_of_pos (by positivity : 0 < 2*Real.pi)]
  refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 2*Real.pi)).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem margin {X : ℝ} (hx : 16 ≤ X) :
    |J X - ((hits X).card : ℝ)| ≤ 1 / X := by
  have hx' : 0 < X := by linarith
  obtain ⟨hk,hk'⟩ := degree_bounds hx
  refine (truncation hx).trans ?_
  rw [div_le_div_iff₀ (by positivity) hx', one_mul]
  have hk1 : (1 : ℝ) ≤ degree X := by exact_mod_cast hk
  have ha : 2 ≤ Real.pi * degree X :=
    le_trans (by linarith [Real.pi_gt_three] : 2 ≤ Real.pi)
      (le_mul_of_one_le_right Real.pi_pos.le hk1)
  nlinarith only [mul_le_mul ha hk' (by positivity : 0 ≤ X^3) (by positivity)]

theorem crossing {X : ℝ} (hx : 16 ≤ X) :
    (hits X).Nonempty ↔ 1/2 < J X := by
  have hb := (margin hx).trans (show 1 / X ≤ 1 / 16 from
    one_div_le_one_div_of_le (by norm_num) hx)
  constructor
  · intro h
    have hn : (1:ℝ) ≤ (hits X).card := by exact_mod_cast card_pos.mpr h
    linarith [abs_le.mp hb]
  · intro h
    apply card_pos.mp
    by_contra! he
    rw [show (hits X).card = 0 by omega, Nat.cast_zero] at hb
    linarith [abs_le.mp hb]

end RiemannResearch.Analysis.TwinLogFilter
