import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# A finite Mellin test for a twin start beyond a prescribed integer

Source: user-provided prime-shift rigidity problem. A positive moment
bounds the farthest point in a finite section. A fixed witness eventually
forces the test as both the section and moment order increase.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

def potential (n : ℕ) : ℝ := 1 / (max (n : ℝ) 2)

theorem potential_decreasing (n : ℕ) : potential (n + 1) ≤ potential n := by
  unfold potential
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  exact max_le_max (by linarith) le_rfl

theorem weight_majorant {n : ℕ} (h : 2 ≤ n) : weight n ≤ potential n - potential (n + 1) := by
  have hn : 2 ≤ (n : ℝ) := by exact_mod_cast h
  have hp : 0 < (n : ℝ) := by linarith
  rw [potential,potential,Nat.cast_add,Nat.cast_one,max_eq_left hn,
    max_eq_left (by linarith : 2 ≤ (n : ℝ) + 1)]
  calc
    _ ≤ 1 / ((n : ℝ) * (n + 1)) := by
      unfold weight
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
      norm_num
    _ = _ := by field_simp; ring

theorem weight_budget (X : ℕ) :
    (∑ n ∈ starts X, weight n) + potential (X + 1) ≤ 1 / 2 := by
  have h1 : (∑ n ∈ starts X, weight n) ≤
      ∑ n ∈ range (X + 1), (potential n - potential (n + 1)) := by
    refine (sum_le_sum (s := starts X) (fun n hn =>
      weight_majorant ((mem_starts _ _).mp hn).1.1.two_le)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => sub_nonneg.mpr (potential_decreasing i))
  have h2 := sum_range_sub potential (X + 1)
  have h3 : potential 0 = 1 / 2 := by norm_num [potential]
  have h4 : ∑ n ∈ range (X + 1), (potential n - potential (n + 1)) =
      -(∑ n ∈ range (X + 1), (potential (n + 1) - potential n)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith only [h1,h2,h3,h4]

theorem ratio_strict : StrictMono ratio := by
  intro p q hpq
  have h : (p : ℝ) < q := by exact_mod_cast hpq
  unfold ratio
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem moment_witness {N X k : ℕ} (h : ratio N ^ k / 2 < moment X k) :
    ∃ p ∈ starts X, N < p := by
  by_contra! hd
  have h0 : 0 ≤ ratio N := by unfold ratio; positivity
  have h1 : moment X k ≤ (∑ p ∈ starts X, weight p) * ratio N ^ k := by
    rw [moment, sum_mul]
    refine sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold ratio; positivity) (ratio_strict.monotone (hd p hp)) k)
      (by unfold weight; positivity)
  have h2 := weight_budget X
  have h3 : 0 ≤ potential (X + 1) := by unfold potential; positivity
  have hw : (∑ p ∈ starts X, weight p) ≤ 1 / 2 := by linarith
  linarith only [h,h1,mul_le_mul_of_nonneg_right hw (pow_nonneg h0 k)]

theorem witness_eventual {p N : ℕ} (hp : Twin p) (hn : N < p) :
    ∀ᶠ X : ℕ in atTop, ratio N ^ X / 2 < moment X X := by
  have hr := (ratio_mem hp.1.pos).1
  have h0 : 0 ≤ ratio N := by unfold ratio; positivity
  have hw : 0 < weight p := by
    have := hp.1.pos
    unfold weight
    positivity
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h0 hr.le)
    ((div_lt_one hr).mpr (ratio_strict hn))
  filter_upwards [eventually_ge_atTop (p + 2),
    hd.eventually (gt_mem_nhds (by positivity : 0 < 2 * weight p))] with X hX he
  have hs := single_le_sum (f := fun n => weight n * ratio n ^ X)
    (fun n _ => by unfold weight ratio; positivity) ((mem_starts X p).mpr ⟨hp,hX⟩)
  rw [div_pow, div_lt_iff₀ (pow_pos hr _)] at he
  exact lt_of_lt_of_le (by linarith only [he]) hs

end RiemannResearch.Analysis.PrimeShift.Reversible
