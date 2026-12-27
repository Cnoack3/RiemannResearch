import RiemannResearch.Analysis.TwinDivisorLimits
import RiemannResearch.Analysis.TwinDivisorPowers
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorMertens
import RiemannResearch.Analysis.TwinDivisorSieve
import RiemannResearch.Analysis.TwinDivisorProgressions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialParseval
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Prime starts with a composite companion and a large prime factor
Source: the TP-06 signed progression calculation in TwinDivisorProgressions.md.
-/
noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open PrimorialProjection TwinPowerTransfer CalibratedTwins LogarithmicPrimePairs
open RiemannResearch.NumberTheory.GRHProgressions

def companions (X D : ℕ) :=
  (block X).filter (fun n => n.Prime ∧ ¬(n + 2).Prime ∧
    ∃ d ∈ Ioc D (2 * X + 2), d.Prime ∧ d ∣ n + 2)

def excess (X D n : ℕ) :=
  ∑ d ∈ Ioc D (2 * X + 2), if d.Prime then 0 else
    if d ∣ n + 2 then Λ d * Λ n else (0 : ℝ)

def latePowers (X D : ℕ) :=
  ∑ d ∈ Ioc D (2 * X + 2), if d.Prime then 0 else Λ d * row X d

theorem excess_nonneg (X D n : ℕ) : 0 ≤ excess X D n := by
  unfold excess
  apply sum_nonneg
  intro d _
  split
  · exact le_rfl
  split
  · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  · exact le_rfl

theorem excess_sum (X D : ℕ) :
    (∑ n ∈ block X, excess X D n) = latePowers X D := by
  unfold excess latePowers
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Prime
  · simp [hd]
  simp only [if_neg hd,row,mul_sum]
  apply sum_congr rfl
  intro n _
  split <;> simp

theorem only_powers {X D n : ℕ} (hn : n ∈ block X) (hd : D ≤ X + 1)
    (h : ¬ ∃ d ∈ Ioc D (2 * X + 2), d.Prime ∧ d ∣ n + 2) :
    contribution D n = excess X D n := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have he : Real.log (n + 2 : ℕ) =
      ∑ d ∈ Icc 1 (2 * X + 2), if d ∣ n + 2 then Λ d else 0 := by
    rw [← sum_filter]
    have hf : ((Icc 1 (2 * X + 2)).filter (fun d => d ∣ n + 2)) = (n + 2).divisors := by
      ext d
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      constructor
      · exact fun a => ⟨a.2,by omega⟩
      · intro a
        have ha := Nat.pos_of_dvd_of_pos a.1 (by omega : 0 < n + 2)
        have hb := Nat.le_of_dvd (by omega : 0 < n + 2) a.1
        exact ⟨⟨ha,by omega⟩,a.1⟩
    rw [hf]
    exact ArithmeticFunction.vonMangoldt_sum.symm
  have hu' : Icc 1 (2 * X + 2) = Icc 1 D ∪ Ioc D (2 * X + 2) := by
    ext d
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hdis : Disjoint (Icc 1 D) (Ioc D (2 * X + 2)) := by
    rw [disjoint_left]
    exact fun d h1 h2 => (not_lt_of_ge (mem_Icc.mp h1).2) (mem_Ioc.mp h2).1
  rw [contribution,he,hu',sum_union hdis,add_sub_cancel_left,mul_sum,excess]
  refine sum_congr rfl fun d hm => ?_
  by_cases hp : d ∣ n + 2
  · have hn' : ¬d.Prime := fun hd' => h ⟨d,hm,hd',hp⟩
    rw [if_pos hp,if_neg hn',if_pos hp,mul_comm]
  · simp [hp]

def ceilingLog (X : ℕ) := Real.log X + Real.log 4

theorem log_cap {X n : ℕ} (hx : 2 ≤ X) (hn : n ∈ block X) :
    Real.log (n + 2 : ℕ) ≤ ceilingLog X ∧ Λ n ≤ ceilingLog X ∧
    0 ≤ ceilingLog X ∧ ceilingLog X ≤ 3 * Real.log X := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hp : (0:ℝ) < X := by positivity
  have h4 : Real.log 4 ≤ 2 * Real.log X := by
    rw [two_mul,← Real.log_mul hp.ne' hp.ne']
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (show 4 ≤ X * X by nlinarith)
  have h : Real.log (n + 2 : ℕ) ≤ ceilingLog X := by
    rw [ceilingLog,← Real.log_mul hp.ne' (by norm_num : (4:ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show n + 2 ≤ X * 4 by omega))
  have hn' : 0 < n := by omega
  refine ⟨h,vonMangoldt_le_log.trans ((Real.log_le_log (by positivity) ?_).trans h),?_,?_⟩
  · exact_mod_cast (show n ≤ n + 2 by omega)
  · unfold ceilingLog; positivity
  · unfold ceilingLog; linarith

theorem contribution_cap (D n : ℕ) :
    contribution D n ≤ Λ n * Real.log (n + 2 : ℕ) := by
  apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
  apply sub_le_self
  apply sum_nonneg
  intro d _
  split
  · exact vonMangoldt_nonneg
  · exact le_rfl

theorem companion_row {X D n : ℕ} (hx : 2 ≤ X) (hd : D ≤ X + 1) (hn : n ∈ block X) :
    (if (n + 2).Prime then 0 else contribution D n) ≤
      (if n ∈ companions X D then ceilingLog X ^ 2 else 0) +
        (6 * size X) * extraWeight n + excess X D n := by
  obtain ⟨h1,h2,h3,h4⟩ := log_cap hx hn
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have he := excess_nonneg X D n
  have hf : 0 ≤ (6 * size X) * extraWeight n :=
    mul_nonneg (by unfold size; positivity) (extraWeight_nonneg n)
  have hg : 0 ≤ (if n ∈ companions X D then ceilingLog X ^ 2 else 0) := by
    split
    · exact sq_nonneg _
    · exact le_rfl
  by_cases hq : (n + 2).Prime
  · rw [if_pos hq]
    exact add_nonneg (add_nonneg hg hf) he
  rw [if_neg hq]
  by_cases hp : n.Prime
  · by_cases hh : ∃ d ∈ Ioc D (2 * X + 2), d.Prime ∧ d ∣ n + 2
    · have hm : n ∈ companions X D := mem_filter.mpr ⟨hn,hp,hq,hh⟩
      rw [if_pos hm]
      have hcap := (contribution_cap D n).trans (mul_le_mul h2 h1
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))) h3)
      rw [← sq] at hcap
      linarith only [hcap,hf,he]
    · rw [only_powers hn hd hh]
      exact le_add_of_nonneg_left (add_nonneg hg hf)
  · have hn' := mem_Ioc.mp hn
    have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hu : (n:ℝ) ≤ 2 * X := by exact_mod_cast hn'.2
    have hv : 0 ≤ Λ n := vonMangoldt_nonneg
    have hbound : Λ n * Real.log (n + 2 : ℕ) ≤ (6 * size X) * extraWeight n := by
      rw [extraWeight,if_neg hp,size,← mul_div_assoc, le_div_iff₀ hnp]
      have h := mul_le_mul (h1.trans h4) hu hnp.le (by positivity)
      linarith only [mul_le_mul_of_nonneg_left h hv]
    exact (contribution_cap D n).trans (hbound.trans
      ((le_add_of_nonneg_left hg).trans (le_add_of_nonneg_right he)))

theorem companion_block {X D : ℕ} (hx : 2 ≤ X) (hd : D ≤ X + 1) :
    compositeLarge X D ≤
      ((companions X D).card:ℝ) * ceilingLog X ^ 2 +
      6 * size X * (∑ n ∈ block X, extraWeight n) + latePowers X D := by
  have h := sum_le_sum (fun n (hn : n ∈ block X) => companion_row hx hd hn)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← mul_sum, excess_sum] at h
  have hh : ((block X).filter fun n => n ∈ companions X D) = companions X D := by
    ext n
    exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨(mem_filter.mp a).1,a⟩⟩
  rw [hh,sum_const,nsmul_eq_mul] at h
  exact h

theorem extra_blocks_zero :
    Tendsto (fun X : ℕ => ∑ n ∈ block X, extraWeight n) atTop (𝓝 0) := by
  have hh := extraWeight_summable.hasSum.tendsto_sum_nat
  have ht : Tendsto (fun X : ℕ => X + 1) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_succ X) tendsto_id
  have hu := (tendsto_const_nhds (x := ∑' n, extraWeight n)).sub (hh.comp ht)
  rw [sub_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun X => sum_nonneg fun i _ => extraWeight_nonneg i) ?_
  filter_upwards with X
  change _ ≤ _ - ∑ n ∈ range (X + 1), extraWeight n
  have hdis : Disjoint (block X) (range (X + 1)) := by
    rw [disjoint_left]
    intro d h1 h2
    have := (mem_Ioc.mp h1).1
    have := mem_range.mp h2
    omega
  rw [le_sub_iff_add_le,← sum_union hdis]
  exact extraWeight_summable.sum_le_tsum _ (fun i _ => extraWeight_nonneg i)

/-- For any fixed c < 1/2 there are eventually more than c X / log X
prime starts with a composite companion having a prime factor above the cutoff. -/
theorem many_composite_companions (grh : Goldbach.GRH) {c : ℝ} (hc : c < 1 / 2) :
    ∀ᶠ X : ℕ in atTop, c * X / Real.log X < ((companions X (cutoff X)).card : ℝ) := by
  have hh : Tendsto (fun X : ℕ => (ceilingLog X / Real.log X)^2) atTop (𝓝 1) := by
    have ht := ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := Real.log 4)).div_atTop log_top)).pow 2
    rw [add_zero,one_pow] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
    have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
    rw [ceilingLog,add_div,div_self hl.ne']
  have ht := ((((composite_limit grh).sub (extra_blocks_zero.const_mul 6)).sub
    (tails_small cutoff_top)).div hh one_ne_zero)
  rw [mul_zero,sub_zero,sub_zero,div_one] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hc),cutoff_le,eventually_ge_atTop 2] with X h hd hx
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hp : (0:ℝ) < X := by positivity
  have hcap : 0 < ceilingLog X := by unfold ceilingLog; positivity
  have hs : 0 < size X := mul_pos hp hl
  have hm := companion_block hx (hd.1.trans (Nat.le_succ _))
  have hb : c < (compositeLarge X (cutoff X) / size X -
      6 * (∑ n ∈ block X, extraWeight n) - latePowers X (cutoff X) / size X) /
      (ceilingLog X / Real.log X)^2 := h
  have hv : c * X / Real.log X * ceilingLog X ^ 2 <
      compositeLarge X (cutoff X) - 6 * size X * (∑ n ∈ block X, extraWeight n)
        - latePowers X (cutoff X) := by
    have hu := (lt_div_iff₀ (by positivity : 0 < (ceilingLog X / Real.log X)^2)).mp hb
    have hz := mul_lt_mul_of_pos_right hu hs
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne'] at hz
    rw [show c * X / Real.log X * ceilingLog X ^ 2 =
      c * (ceilingLog X / Real.log X)^2 * size X by rw [size]; field_simp]
    linarith only [hz]
  exact lt_of_mul_lt_mul_right (by linarith only [hm,hv] :
    c * X / Real.log X * ceilingLog X ^ 2 <
      ((companions X (cutoff X)).card : ℝ) * ceilingLog X ^ 2) (sq_nonneg _)

end RiemannResearch.Analysis.TwinDivisorProgressions
