/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.PrimeTupleCountLaws
import RiemannResearch.Analysis.TwinPowerTransfer
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Fixed tuples with von Mangoldt weights

Source: THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md, §7, prime convention.
The injection for one translated coordinate follows LogarithmicPrimePairSieve.
No admissibility, distribution or zero-location hypothesis enters the estimate.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TiltedTuplePowers
open TiltedPrimeOrdinate PrimeTupleCountLaws

def row (D : Finset ℕ) (n : ℕ) : ℝ := ∏ d ∈ D, Λ (n + (d - 1))

def raw (D : Finset ℕ) (X : ℕ) : ℝ := ∑ n ∈ Ioc X (2 * X), row D n

def masked (D : Finset ℕ) (X : ℕ) : ℝ := ∑ n ∈ actual D X, row D n

private theorem nonprime_shift_le (a b j : ℕ) {Y : ℝ} (hb : b + j ≤ ⌊Y⌋₊) :
    (∑ n ∈ Ioc a b, if (n+j).Prime then 0 else Λ (n+j)) ≤ Chebyshev.psi Y - Chebyshev.theta Y := by
  let J := (Ioc a b).filter (fun n => ¬(n+j).Prime)
  have he : (∑ n ∈ Ioc a b, if (n+j).Prime then 0 else Λ (n+j)) = ∑ n ∈ J, Λ (n+j) := by
    simp only [J,sum_filter,ite_not]
  rw [he,Chebyshev.psi_sub_theta_eq_sum_not_prime]
  let f := fun n : ℕ => n+j
  have hi : Set.InjOn f (J:Set ℕ) := fun _ _ _ _ e => Nat.add_right_cancel e
  have hs : J.image f ⊆ (Ioc 0 ⌊Y⌋₊).filter (fun m => ¬m.Prime) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    have hn' := mem_Ioc.mp hn
    simpa only [mem_filter,mem_Ioc,f] using
      (show (0 < n+j ∧ n+j ≤ ⌊Y⌋₊) ∧ ¬(n+j).Prime from ⟨⟨by omega,by omega⟩,hp⟩)
  calc
    _ = ∑ m ∈ J.image f, Λ m := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)


private theorem row_le (D : Finset ℕ) (n : ℕ) {K : ℝ}
    (hk : 0 ≤ K) (hu : ∀ d ∈ D, Λ (n + (d - 1)) ≤ K) :
    row D n - (if ∀ d ∈ D, (n + (d - 1)).Prime then row D n else 0) ≤
      K^(D.card - 1) * ∑ d ∈ D, if (n + (d - 1)).Prime then 0 else Λ (n + (d - 1)) := by
  have hn (d : ℕ) : 0 ≤ (if (n + (d - 1)).Prime then 0 else Λ (n + (d - 1))) := by
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg
  split
  · rw [sub_self]
    exact mul_nonneg (pow_nonneg hk _) (sum_nonneg fun i _ => hn i)
  · next h =>
      push Not at h
      obtain ⟨d,hd,hp⟩ := h
      have hb : (∏ i ∈ D.erase d, Λ (n + (i-1))) ≤ K^(D.card - 1) := by
        rw [← card_erase_of_mem hd, ← prod_const]
        exact prod_le_prod (fun _ _ => vonMangoldt_nonneg)
          (fun i hi => hu i (mem_of_mem_erase hi))
      have hs := single_le_sum
        (f := fun i => if (n + (i-1)).Prime then (0:ℝ) else Λ (n + (i-1)))
        (fun i _ => hn i) hd
      rw [if_neg hp] at hs
      rw [sub_zero, row, ← prod_erase_mul D _ hd]
      exact mul_le_mul hb hs vonMangoldt_nonneg (pow_nonneg hk _)

theorem finite_error (D : Finset ℕ) (X : ℕ) {K Y : ℝ} (hk : 0 ≤ K)
    (hu : ∀ n ∈ Ioc X (2 * X), ∀ d ∈ D, Λ (n + (d - 1)) ≤ K)
    (hb : ∀ d ∈ D, 2 * X + (d - 1) ≤ ⌊Y⌋₊) :
    0 ≤ raw D X - masked D X ∧
    raw D X - masked D X ≤ K^(D.card - 1) *
      ((D.card:ℝ) * (Chebyshev.psi Y - Chebyshev.theta Y)) := by
  unfold raw masked actual
  rw [sum_filter, ← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun n _ => ?_
    split
    · exact le_of_eq (sub_self _).symm
    · rw [sub_zero]
      exact prod_nonneg fun _ _ => vonMangoldt_nonneg
  · refine (sum_le_sum (fun n hn => row_le D n hk (hu n hn))).trans ?_
    rw [← mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hk _)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun d hd => nonprime_shift_le X (2 * X) (d - 1) (hb d hd)

private theorem window (D : Finset ℕ) :
    ∀ᶠ X : ℕ in atTop, 3 ≤ X ∧ ∀ d ∈ D, d ≤ X := by
  filter_upwards [eventually_ge_atTop (3:ℕ), eventually_ge_atTop (D.sup id)] with X hx hD
  exact ⟨hx, fun d hd => (le_sup (f := id) hd).trans hD⟩

private theorem log_bounds {X n d : ℕ} (hx : 3 ≤ X)
    (hn : n ∈ Ioc X (2 * X)) (hd : d ≤ X) :
    Real.log X ≤ Real.log (n + (d - 1) : ℕ) ∧
    Real.log (n + (d - 1) : ℕ) ≤ Real.log 3 + Real.log X := by
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  have hxp : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  constructor
  · exact Real.log_le_log hxp (by exact_mod_cast (by omega : X ≤ n + (d - 1)))
  · rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hxp.ne']
    apply Real.log_le_log
    · exact_mod_cast (by omega : 0 < n + (d - 1))
    · exact_mod_cast (by omega : n + (d - 1) ≤ 3*X)

/-- A fixed tuple of size r loses at most O_D(√X log^(r-1) X).
The inequality also covers the empty set of offsets. -/
theorem proper_power_bound (D : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      0 ≤ raw D X - masked D X ∧
      raw D X - masked D X ≤ C * (Real.sqrt X * Real.log X ^ (D.card - 1)) := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A : ℝ := 2^(D.card - 1) * D.card * max 1 c * Real.sqrt 3
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [window D] with X hx
  obtain ⟨hx,hd⟩ := hx
  have h3 : (3:ℝ) ≤ X := by exact_mod_cast hx
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hu (n : ℕ) (hn : n ∈ Ioc X (2 * X)) (d : ℕ) (h : d ∈ D) :
      Λ (n + (d - 1)) ≤ 2*Real.log X := by
    refine vonMangoldt_le_log.trans ((log_bounds hx hn (hd d h)).2.trans ?_)
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 3) h3]
  have hb (d : ℕ) (h : d ∈ D) : 2 * X + (d - 1) ≤ ⌊3*(X:ℝ)⌋₊ := by
    apply Nat.le_floor
    have := hd d h
    exact_mod_cast (by omega : 2 * X + (d - 1) ≤ 3*X)
  obtain ⟨h0,h1⟩ := finite_error D X (by positivity) hu hb
  refine ⟨h0,h1.trans ?_⟩
  have hs := (hc (3*X)).trans (mul_le_mul_of_nonneg_right (le_max_right 1 c)
    (Real.sqrt_nonneg _))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (Nat.cast_nonneg D.card)) (by positivity : 0 ≤ (2 * Real.log X)^(D.card - 1))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 A) (by positivity))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), mul_pow]
  unfold A
  exact le_of_eq (by ring)

theorem proper_power_limit (D : Finset ℕ) :
    Tendsto (fun X : ℕ => (raw D X - masked D X) / X) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := proper_power_bound D
  have hl := (TwinPowerTransfer.envelope_zero (D.card - 1)).const_mul C
  rw [mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [hC] with X h
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 (by positivity)),
    TwinPowerTransfer.envelope, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h.2 (by positivity)

theorem masked_bounds (D : Finset ℕ) :
    ∀ᶠ X : ℕ in atTop, rate D X ≤ masked D X / X ∧
      masked D X / X ≤ (1 + Real.log 3 / Real.log X)^D.card * rate D X := by
  filter_upwards [window D] with X hx
  obtain ⟨hx,hd⟩ := hx
  have h3 : (3:ℝ) ≤ X := by exact_mod_cast hx
  have hxp : (0:ℝ) < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hs (n : ℕ) (hn : n ∈ actual D X) :
      Real.log X ^ D.card ≤ row D n ∧ row D n ≤ (Real.log 3 + Real.log X)^D.card := by
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    unfold row
    rw [← prod_const, ← prod_const]
    constructor
    · refine prod_le_prod (fun _ _ => hl.le) fun d h => ?_
      rw [vonMangoldt_apply_prime (hp d h)]
      exact (log_bounds hx hn (hd d h)).1
    · refine prod_le_prod (fun _ _ => vonMangoldt_nonneg) fun d h => ?_
      rw [vonMangoldt_apply_prime (hp d h)]
      exact (log_bounds hx hn (hd d h)).2
  have h1 := sum_le_sum (s := actual D X) (fun n hn => (hs n hn).1)
  have h2 := sum_le_sum (s := actual D X) (fun n hn => (hs n hn).2)
  rw [sum_const, nsmul_eq_mul] at h1 h2
  unfold masked rate scale
  constructor
  · rw [div_mul_eq_mul_div, mul_comm (Real.log X ^ D.card)]
    exact div_le_div_of_nonneg_right h1 hxp.le
  · refine (div_le_div_of_nonneg_right h2 hxp.le).trans ?_
    have he : Real.log 3 + Real.log X = (1 + Real.log 3 / Real.log X) * Real.log X := by
      field_simp
      <;> ring
    rw [he, mul_pow]
    exact le_of_eq (by ring)

/-- Dyadic Hardy–Littlewood for the fixed tuple implies the corresponding
von Mangoldt main term at exactly the same endpoints. -/
theorem weighted_of_hl {D : Finset ℕ} (h : HardyLittlewood D) :
    Tendsto (fun X : ℕ => raw D X / X) atTop (𝓝 (tupleSingularSeries D)) := by
  unfold HardyLittlewood at h
  have hs : Tendsto (fun X : ℕ => Real.log 3 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hu := ((hs.const_add 1).pow D.card).mul h
  rw [add_zero, one_pow, one_mul] at hu
  have hm : Tendsto (fun X : ℕ => masked D X / X) atTop (𝓝 (tupleSingularSeries D)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu
      ((masked_bounds D).mono fun _ h' => h'.1) ((masked_bounds D).mono fun _ h' => h'.2)
  simpa only [sub_div, sub_add_cancel, zero_add] using (proper_power_limit D).add hm

end RiemannResearch.Analysis.TiltedTuplePowers
