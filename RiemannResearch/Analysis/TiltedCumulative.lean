/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TiltedTuplePowers
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.PrimeTupleCountLaws
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# From dyadic tuple estimates to all cumulative endpoints

Source: THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md, §7.
The recursion at floor(N / 2) keeps the extra singleton for odd N.
It works for signed weights and all integer endpoints.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TiltedTuplePowers
open TiltedPrimeOrdinate PrimeTupleCountLaws

def prefixSum (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Ioc 0 N, f n
def dyadicSum (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Ioc N (2 * N), f n

theorem odd_endpoint (f : ℕ → ℝ) (N : ℕ) :
    prefixSum f N =
      prefixSum f (N / 2) + dyadicSum f (N / 2) +
        (if 2 * (N / 2) = N then 0 else f N) := by
  have h (m : ℕ) : prefixSum f m + dyadicSum f m = prefixSum f (2 * m) :=
    sum_Ioc_consecutive f (Nat.zero_le m) (by omega)
  rw [h]
  split
  · next he => rw [he, add_zero]
  · next he =>
    have ho : N = 2 * (N / 2) + 1 := by omega
    exact (show ∀ m : ℕ, N = m + 1 → prefixSum f N = prefixSum f m + f N by
      intro m hm
      rw [hm]
      exact sum_Ioc_succ_top (Nat.zero_le m) f) _ ho

private theorem eventual_raw_bound {g : ℕ → ℝ}
    (hg : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |g n| ≤ δ * n := by
  filter_upwards [Metric.tendsto_nhds.mp hg δ hd, eventually_gt_atTop (0:ℕ)] with n h hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0:ℝ) < n)] at h
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp h).le

theorem prefix_zero {g : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ => dyadicSum g n / n) atTop (𝓝 0))
    (hp : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => prefixSum g n / n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd : 0 < ε / 8 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((eventual_raw_bound hb hd).and (eventual_raw_bound hp hd)).and
      (eventually_gt_atTop (0:ℕ)))
  let C := ∑ j ∈ range (2 * N), |prefixSum g j|
  have hB (n : ℕ) : |prefixSum g n| ≤ C + ε/2 * n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 2 * N
      · have hs : |prefixSum g n| ≤ C :=
          single_le_sum (f := fun j => |prefixSum g j|) (fun _ _ => abs_nonneg _)
            (mem_range.mpr hn)
        exact le_add_of_le_of_nonneg hs (by positivity)
      have hn0 := (hN N le_rfl).2
      have hm := ih (n / 2) (by omega)
      have hd' := (hN (n / 2) (by omega)).1.1
      have hp' := (hN n (by omega)).1.2
      have hw : |if 2 * (n / 2) = n then (0:ℝ) else g n| ≤ ε/8 * n := by
        split
        · rw [abs_zero]
          positivity
        · exact hp'
      have hmn : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      rw [odd_endpoint g n]
      refine (abs_add_le _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add hm hd')) hw).trans ?_)
      linarith only [mul_le_mul_of_nonneg_left hmn he.le,
        mul_nonneg he.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hc : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually (gt_mem_nhds (half_pos he)),
    eventually_gt_atTop (0:ℕ)] with n h hn
  have hn' : (0:ℝ) < n := by positivity
  have h' : C < ε/2 * n := (div_lt_iff₀ hn').mp h
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  linarith only [hB n,h']

/-- The one-point condition controls the uncovered endpoint even for signed f. -/
theorem cumulative_of_dyadic {f : ℕ → ℝ} {s : ℝ}
    (hb : Tendsto (fun n : ℕ => dyadicSum f n / n) atTop (𝓝 s))
    (hp : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => prefixSum f n / n) atTop (𝓝 s) := by
  let g := fun n => f n - s
  have hc : Tendsto (fun n : ℕ => s / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp' : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 0) := by
    simpa only [g, sub_div, sub_zero] using hp.sub hc
  have hb' : Tendsto (fun n : ℕ => dyadicSum g n / n) atTop (𝓝 0) := by
    have h := hb.sub_const s
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [dyadicSum, g, sum_sub_distrib, sum_const, Nat.card_Ioc,
      show 2*n-n = n by omega, nsmul_eq_mul]
    field_simp
    all_goals ring
  have h := (prefix_zero hb' hp').add_const s
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [prefixSum, g, sum_sub_distrib, sum_const, Nat.card_Ioc,
    Nat.sub_zero, nsmul_eq_mul]
  field_simp
  all_goals ring

private theorem row_window (D : Finset ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hd : ∀ d ∈ D, d ≤ n) : 0 ≤ row D n ∧ row D n ≤ (2 * Real.log n)^D.card := by
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  unfold row
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d D h ih =>
    have hdn := hd d (mem_insert_self _ _)
    obtain ⟨h₀,h₁⟩ := ih (fun j hj => hd j (mem_insert_of_mem hj))
    have hm : Λ (n + (d-1)) ≤ 2 * Real.log n := by
      refine vonMangoldt_le_log.trans ?_
      have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hnp : (0:ℝ) < n := by linarith
      have hs : ((n + (d-1) : ℕ) : ℝ) ≤ 2 * n := by
        exact_mod_cast (by omega : n + (d-1) ≤ 2*n)
      refine (Real.log_le_log (by exact_mod_cast (by omega : 0 < n + (d-1))) hs).trans ?_
      rw [Real.log_mul (by norm_num) hnp.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) h2]
    rw [prod_insert h, card_insert_of_notMem h, pow_succ']
    exact ⟨mul_nonneg vonMangoldt_nonneg h₀,
      mul_le_mul hm h₁ h₀ (by positivity)⟩

theorem row_sublinear (D : Finset ℕ) :
    Tendsto (fun n : ℕ => row D n / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => Real.log x ^ D.card / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_pow_atTop (1:ℝ) D.card (by norm_num)
  have hu := (ht.comp tendsto_natCast_atTop_atTop).const_mul ((2:ℝ)^D.card)
  rw [mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_ge_atTop (D.sup id)] with n hn hD
  obtain ⟨h0,h1⟩ := row_window D n hn (fun _ hd => (le_sup (f := id) hd).trans hD)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by positivity))]
  change row D n / n ≤ 2^D.card * (Real.log n ^ D.card / n)
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem cumulative_weighted_of_hl {D : Finset ℕ} (h : HardyLittlewood D) :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, row D n) / (N:ℝ))
      atTop (𝓝 (tupleSingularSeries D)) :=
  cumulative_of_dyadic (f := row D) (weighted_of_hl h) (row_sublinear D)

end RiemannResearch.Analysis.TiltedTuplePowers
