import RiemannResearch.Analysis.TwinDivisorMertens
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.RH.MertensPrimeDiscrepancy
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Removing higher powers in the long-divisor sum

The translated fiber size estimate and the higher-power part of Mertens'
formula suffice. The cutoff may tend to infinity arbitrarily slowly.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open TwinPowerTransfer PrimorialProjection RiemannResearch.RH

theorem extraWeight_summable : Summable extraWeight := by
  obtain ⟨C,_,h⟩ := extraWeight_bounded
  have hb : ∀ N, (∑ i ∈ range N, extraWeight i) ≤ C := by
    intro N
    refine le_trans ?_ (h (N + 1) (Nat.succ_pos _))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => extraWeight_nonneg i)
    intro i hi
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_range.mp hi).le.trans (Nat.le_succ _)⟩
  exact summable_of_sum_range_le extraWeight_nonneg hb

theorem row_width {X d : ℕ} (hx : 2 ≤ X) (hd : 0 < d) (hu : d ≤ 2 * X + 2) :
    row X d ≤ (4 * (X : ℝ) / d) * (2 * Real.log X) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hl := Real.log_pos hx'
  have hp := zero_lt_one.trans hx'
  have hm : 1 ≤ 3 * (X : ℝ) / d := by
    rw [le_div_iff₀ hd', one_mul]
    exact_mod_cast (show d ≤ 3 * X by omega)
  have hcard : ((fiber X d (-2)).card : ℝ) ≤ 4 * X / d := by
    have he := (abs_le.mp (size_error X d (-2))).2
    rw [show 4 * (X : ℝ) / d = X / (d : ℝ) + 3 * X / d by ring]
    linarith only [he,hm]
  rw [row_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity))
  rw [show ((fiber X d (-2)).card : ℝ) * (2 * Real.log X) =
    ∑ _n ∈ fiber X d (-2), 2 * Real.log X by rw [sum_const,nsmul_eq_mul]]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hna,hnb⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  change Λ n ≤ _
  refine vonMangoldt_le_log.trans ?_
  rw [two_mul, ← Real.log_mul hp.ne' hp.ne']
  exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast hnb.trans (Nat.mul_le_mul_right X hx))

theorem power_tail_estimate (D : ℕ) {X : ℕ} (hx : 2 ≤ X) :
    ((∑ d ∈ Ioc D (2 * X + 2), if d.Prime then 0 else Λ d * row X d) : ℝ) /
      (X * Real.log X) ≤
      8 * ((∑' d, extraWeight d) - ∑ d ∈ range (D + 1), extraWeight d) := by
  have hdis : Disjoint (Ioc D (2 * X + 2)) (range (D + 1)) := by
    rw [disjoint_left]
    intro d h1 h2
    have h3 := (mem_Ioc.mp h1).1
    have h4 := mem_range.mp h2
    omega
  have htail : (∑ d ∈ Ioc D (2 * X + 2), extraWeight d) ≤
      (∑' d, extraWeight d) - ∑ d ∈ range (D + 1), extraWeight d := by
    rw [le_sub_iff_add_le, ← sum_union hdis]
    exact extraWeight_summable.sum_le_tsum _ (fun i _ => extraWeight_nonneg i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 8))
  rw [sum_div,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd₁,hd₂⟩ := mem_Ioc.mp hd
  have hdp : 0 < d := by omega
  have hdp' : (0 : ℝ) < d := by exact_mod_cast hdp
  have hx' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hl := Real.log_pos hx'
  have hp := zero_lt_one.trans hx'
  by_cases hprime : d.Prime
  · simp [extraWeight,hprime]
  rw [extraWeight,if_neg hprime,if_neg hprime]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (row_width hx hdp hd₂) vonMangoldt_nonneg)
    (mul_pos hp hl).le) ?_
  exact le_of_eq (by field_simp; ring)

theorem tails_small {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) :
    Tendsto (fun X : ℕ => ((∑ d ∈ Ioc (D X) (2 * X + 2),
      if d.Prime then 0 else Λ d * row X d) : ℝ) / (X * Real.log X)) atTop (𝓝 0) := by
  have hD' : Tendsto (fun X => D X + 1) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_succ (D X)) hD
  have he : Tendsto (fun X => ∑ d ∈ range (D X + 1), extraWeight d) atTop
      (𝓝 (∑' d, extraWeight d)) := extraWeight_summable.hasSum.tendsto_sum_nat.comp hD'
  have hn : Tendsto (fun _ : ℕ => ∑' d, extraWeight d) atTop (𝓝 (∑' d, extraWeight d)) :=
    tendsto_const_nhds
  have hu : Tendsto (fun X => 8 * ((∑' d, extraWeight d) -
      ∑ d ∈ range (D X + 1), extraWeight d)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (hn.sub he).const_mul 8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with X hx
    apply div_nonneg
    · refine sum_nonneg fun d _ => ?_
      split
      · exact le_rfl
      apply mul_nonneg vonMangoldt_nonneg
      unfold row
      refine sum_nonneg fun n _ => ?_
      split
      · exact vonMangoldt_nonneg
      · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ X by omega)))
  · filter_upwards [eventually_ge_atTop 2] with X hx
    exact power_tail_estimate (D X) hx

end RiemannResearch.Analysis.TwinDivisorProgressions
