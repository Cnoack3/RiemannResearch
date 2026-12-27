import RiemannResearch.Analysis.TwinDivisorCompanions
import RiemannResearch.Analysis.TwinDivisorSurplus
import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwinDivisorLimits
import RiemannResearch.Analysis.TwinDivisorPowers
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Large factors and the cofactor-one term
Source: user-provided divisor-switching argument for TP-06.
See TwinDivisorSwitching.md for the analytic input.
-/
noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open PrimorialProjection TwinPowerTransfer CalibratedTwins LogarithmicPrimePairs
open RiemannResearch.NumberTheory.GRHProgressions

def tailFactors (X D n : ℕ) : Finset ℕ :=
  (Ioc D (2 * X + 2)).filter fun r => r.Prime ∧ r ∣ n + 2

theorem contribution_split {X D n : ℕ} (hn : n ∈ block X) (hd : D ≤ X + 1) :
    contribution D n = (∑ r ∈ tailFactors X D n, Λ n * Λ r) + excess X D n := by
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
  rw [contribution,he,hu',sum_union hdis,add_sub_cancel_left,mul_sum,
    tailFactors,sum_filter,excess,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hp : d.Prime <;> by_cases hm : d ∣ n + 2 <;> simp [hp,hm,mul_comm]

open scoped Classical in
/-- Count high factors and all collisions, regardless of the sizes of
the individual factors involved in a collision. -/
def exceptionalRows (X D : ℕ) (a : ℝ) : Finset ℕ :=
  (companions X D).filter fun n =>
    ¬ ∃ r : ℕ, tailFactors X D n = {r} ∧ Real.log r ≤ a * Real.log X

theorem switched_row {X D n : ℕ} {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hx : 2 ≤ X) (hd : D ≤ X + 1) (hn : n ∈ block X) :
    (if (n + 2).Prime then 0 else contribution D n) ≤
      (if n ∈ companions X D then a * ceilingLog X ^ 2 else 0) +
      (if n ∈ exceptionalRows X D a then (1 - a) * ceilingLog X ^ 2 else 0) +
      (6 * size X) * extraWeight n + excess X D n := by
  classical
  have h := companion_row hx hd hn
  by_cases hm : n ∈ companions X D
  · rw [if_pos hm] at h ⊢
    by_cases he : n ∈ exceptionalRows X D a
    · rw [if_pos he]
      linarith only [h]
    rw [if_neg he, add_zero]
    have hs : ∃ r : ℕ, tailFactors X D n = {r} ∧ Real.log r ≤ a * Real.log X := by
      by_contra hh
      exact he (mem_filter.mpr ⟨hm,hh⟩)
    obtain ⟨r,hr,hl⟩ := hs
    have hp := (mem_filter.mp hm).2.2.1
    rw [if_neg hp,contribution_split hn hd,hr,sum_singleton]
    obtain ⟨_,h2,h3,_⟩ := log_cap hx hn
    have hu : Real.log X ≤ ceilingLog X :=
      le_add_of_nonneg_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
    have hv : Λ r ≤ a * ceilingLog X :=
      vonMangoldt_le_log.trans (hl.trans (mul_le_mul_of_nonneg_left hu ha))
    have ht := mul_le_mul h2 hv vonMangoldt_nonneg h3
    have hf : 0 ≤ (6 * size X) * extraWeight n :=
      mul_nonneg (by unfold size; positivity) (extraWeight_nonneg n)
    linarith only [ht,hf]
  · rw [if_neg hm] at h ⊢
    have h0 : 0 ≤ (if n ∈ exceptionalRows X D a then (1 - a) * ceilingLog X ^ 2 else 0) := by
      split
      · exact mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _)
      · exact le_rfl
    linarith only [h,h0]

theorem switched_block {X D : ℕ} {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hx : 2 ≤ X) (hd : D ≤ X + 1) :
    compositeLarge X D ≤
      (a * (companions X D).card + (1 - a) * (exceptionalRows X D a).card) *
        ceilingLog X ^ 2 + 6 * size X * (∑ n ∈ block X, extraWeight n) + latePowers X D := by
  classical
  have h := sum_le_sum (fun n (hn : n ∈ block X) => switched_row ha hb hx hd hn)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    excess_sum] at h
  have hh (s : Finset ℕ) (hs : s ⊆ block X) :
      ((block X).filter fun n => n ∈ s) = s := by
    ext n
    exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨hs a,a⟩⟩
  have hcomp : companions X D ⊆ block X := filter_subset _ _
  have he : exceptionalRows X D a ⊆ block X := (filter_subset _ _).trans hcomp
  rw [hh _ hcomp,hh _ he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_sum] at h
  unfold compositeLarge
  linarith only [h]

/-- Any eventual saving on the exceptional count propagates to the
actual companion count. The sieve estimate is a separate input. -/
theorem many_switched (grh : Goldbach.GRH) {a b c : ℝ} (ha : 0 < a) (hb : a ≤ 1)
    (hc : a * c + (1 - a) * b < 1 / 2)
    (hsieve : ∀ᶠ X : ℕ in atTop,
      ((exceptionalRows X (cutoff X) a).card : ℝ) ≤ b * X / Real.log X) :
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
  let k := a * c + (1 - a) * b
  filter_upwards [hsieve,ht.eventually (lt_mem_nhds hc),cutoff_le,eventually_ge_atTop 2]
    with X he h hd hx
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hp : (0:ℝ) < X := by positivity
  have hcap : 0 < ceilingLog X := by unfold ceilingLog; positivity
  have hs : 0 < size X := mul_pos hp hl
  have hm := switched_block ha.le hb hx (hd.1.trans (Nat.le_succ _))
  have hk : k < (compositeLarge X (cutoff X) / size X -
      6 * (∑ n ∈ block X, extraWeight n) - latePowers X (cutoff X) / size X) /
      (ceilingLog X / Real.log X)^2 := h
  have hv : k * X / Real.log X * ceilingLog X ^ 2 <
      compositeLarge X (cutoff X) - 6 * size X * (∑ n ∈ block X, extraWeight n)
        - latePowers X (cutoff X) := by
    have hu := (lt_div_iff₀ (by positivity : 0 < (ceilingLog X / Real.log X)^2)).mp hk
    have hz := mul_lt_mul_of_pos_right hu hs
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne'] at hz
    rw [show k * X / Real.log X * ceilingLog X ^ 2 =
      k * (ceilingLog X / Real.log X)^2 * size X by rw [size]; field_simp]
    linarith only [hz]
  by_contra! hsmall
  have hi := add_le_add (mul_le_mul_of_nonneg_left hsmall ha.le)
    (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hb))
  have hi' := mul_le_mul_of_nonneg_right hi (sq_nonneg (ceilingLog X))
  rw [show a * (c * X / Real.log X) + (1 - a) * (b * X / Real.log X) =
    k * X / Real.log X by dsimp [k]; ring] at hi'
  linarith only [hm,hv,hi']

/-- Character sign on prime starts above three. -/
def classSign (n : ℕ) : ℝ := if n % 3 = 1 then 1 else -1

theorem twin_sign {n : ℕ} (hn : 3 < n) (hp : (n + 2).Prime) : classSign n = -1 := by
  have h : n % 3 ≠ 1 := by
    intro he
    have hd : 3 ∣ n + 2 := by omega
    rcases (Nat.dvd_prime hp).mp hd with a | a <;> omega
  exact if_neg h

/-- The calibration uses all prime starts with short divisors, higher
powers and the observed total retained. -/
def calibration (X D : ℕ) : ℝ :=
  ∑ n ∈ block X, if n.Prime then classSign n * (excess X D n - contribution D n) else 0

/-- A statistic of composite companions only. -/
def classMass (X D a : ℕ) : ℝ :=
  ∑ n ∈ block X, if n.Prime ∧ ¬(n + 2).Prime ∧ n % 3 = a then
    ∑ r ∈ tailFactors X D n, Λ n * Λ r else 0

theorem tailFactors_of_prime {X D n : ℕ} (hn : n ∈ block X) (hd : D ≤ X + 1)
    (hq : (n + 2).Prime) : tailFactors X D n = {n + 2} := by
    ext r
    rw [tailFactors,mem_filter,mem_Ioc,mem_singleton]
    constructor
    · rintro ⟨_,hr,hrd⟩
      exact ((Nat.dvd_prime hq).mp hrd).resolve_left hr.ne_one
    · rintro rfl
      have hh := mem_Ioc.mp hn
      exact ⟨⟨by omega,by omega⟩,hq,dvd_refl _⟩

theorem class_balance {X : ℕ} (hx : 3 ≤ X) (hd : cutoff X ≤ X + 1) :
    correctedSurplus X = calibration X (cutoff X) +
      classMass X (cutoff X) 1 - classMass X (cutoff X) 2 := by
  rw [correctedSurplus_exact hd,primeOnlyBlock,calibration,classMass,classMass,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h : 3 < n := lt_of_le_of_lt hx (mem_Ioc.mp hn).1
  rw [contribution_split hn hd]
  by_cases hp : n.Prime
  · by_cases hq : (n + 2).Prime
    · have ht := tailFactors_of_prime hn hd hq
      rw [twin_sign h hq,ht,sum_singleton]
      simp only [hp,hq,not_true_eq_false,false_and,true_and,if_true,if_false]
      ring
    · have h0 : n % 3 ≠ 0 := by
        intro he
        have hh : 3 ∣ n := by omega
        rcases (Nat.dvd_prime hp).mp hh with h1 | h1 <;> omega
      have hc : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hc with hc | hc <;> simp [classSign,hp,hq,hc] <;> ring
  · simp [hp]

/-- Exact single-pair criterion retaining the calibration. -/
theorem tp06_iff_class_balance :
    (∀ B : ℕ, ∃ p > B, p.Prime ∧ (p + 2).Prime) ↔
      ∃ᶠ X : ℕ in atTop, classMass X (cutoff X) 2 - classMass X (cutoff X) 1 <
        calibration X (cutoff X) := by
  rw [tp06_iff_corrected_positive]
  have he : ∀ᶠ X : ℕ in atTop, signedError X (cutoff X) + leakage X < measured X ↔
      classMass X (cutoff X) 2 - classMass X (cutoff X) 1 < calibration X (cutoff X) := by
    filter_upwards [cutoff_le,eventually_ge_atTop 3] with X hd hx
    have h := class_balance hx (hd.1.trans (Nat.le_succ _))
    unfold correctedSurplus at h
    constructor <;> intro ht <;> linarith only [ht,h]
  constructor
  · intro h
    exact (h.and_eventually he).mono fun _ hh => hh.2.mp hh.1
  · intro h
    exact (h.and_eventually he).mono fun _ hh => hh.2.mpr hh.1

/-- A signed test of the complementary factor, with all prime divisors
above the cutoff counted. -/
def switchedTest (X D : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ block X, if n.Prime then ∑ r ∈ tailFactors X D n,
    Λ n * Λ r * f ((n + 2) / r) else 0

theorem cofactor_nonunit {X D n r : ℕ} (hr : r ∈ tailFactors X D n)
    (hn : ¬(n + 2).Prime) : (n + 2) / r ≠ 1 := by
  obtain ⟨_,hp,hd⟩ := mem_filter.mp hr
  intro he
  have hh := Nat.div_mul_cancel hd
  rw [he,one_mul] at hh
  exact hn (hh ▸ hp)

theorem cofactor_one {X : ℕ} (hd : cutoff X ≤ X + 1) :
    switchedTest X (cutoff X) (fun m => if m = 1 then 1 else 0) = correctedSurplus X := by
  rw [correctedSurplus_exact hd,switchedTest,primeOnlyBlock]
  refine sum_congr rfl fun n hn => ?_
  by_cases hp : n.Prime
  · by_cases hq : (n + 2).Prime
    · rw [tailFactors_of_prime hn hd hq,sum_singleton,Nat.div_self hq.pos]
      simp [hp,hq]
    · rw [if_pos hp,if_neg (show ¬(n.Prime ∧ (n + 2).Prime) from fun h => hq h.2)]
      exact sum_eq_zero fun r hr => by rw [if_neg (cofactor_nonunit hr hq),mul_zero]
  · simp [hp]

/-- Transfer a pointwise one-sided approximation of the unit selector.
No uniqueness assumption on the large factor is used. -/
theorem switchedTest_bounds {X : ℕ} {f : ℕ → ℝ} {e : ℝ}
    (hx : 2 ≤ X) (hd : cutoff X ≤ X + 1) (he : 0 ≤ e)
    (hf : ∀ n ∈ block X, n.Prime → ∀ r ∈ tailFactors X (cutoff X) n,
      let m := (n + 2) / r
      (if m = 1 then 1 else 0 : ℝ) - f m ∈ Set.Icc 0 e) :
    correctedSurplus X - switchedTest X (cutoff X) f ∈
      Set.Icc 0 ((X : ℝ) * ceilingLog X ^ 2 * e) := by
  rw [← cofactor_one hd,switchedTest,switchedTest,← sum_sub_distrib]
  let g (n : ℕ) := (if n.Prime then ∑ r ∈ tailFactors X (cutoff X) n,
      Λ n * Λ r * (if (n + 2) / r = 1 then 1 else 0 : ℝ) else 0) -
    (if n.Prime then ∑ r ∈ tailFactors X (cutoff X) n, Λ n * Λ r * f ((n + 2) / r) else 0)
  have hr (n : ℕ) (hn : n ∈ block X) : g n ∈ Set.Icc 0 (ceilingLog X ^ 2 * e) := by
    by_cases hp : n.Prime
    · unfold g
      rw [if_pos hp,if_pos hp,← sum_sub_distrib]
      simp only [← mul_sub]
      constructor
      · exact sum_nonneg fun r h => mul_nonneg
          (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) (hf n hn hp r h).1
      · have ht : (∑ r ∈ tailFactors X (cutoff X) n, Λ n * Λ r) ≤ ceilingLog X ^ 2 := by
          obtain ⟨h1,h2,h3,_⟩ := log_cap hx hn
          have h := (contribution_cap (cutoff X) n).trans (mul_le_mul h2 h1
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))) h3)
          rw [contribution_split hn hd,← sq] at h
          exact (le_add_of_nonneg_right (excess_nonneg X (cutoff X) n)).trans h
        refine le_trans ?_ (mul_le_mul_of_nonneg_right ht he)
        rw [sum_mul]
        exact sum_le_sum fun r h => mul_le_mul_of_nonneg_left (hf n hn hp r h).2
          (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
    · unfold g
      rw [if_neg hp,if_neg hp,sub_self]
      exact ⟨le_rfl,by positivity⟩
  change (∑ n ∈ block X, g n) ∈ Set.Icc _ _
  refine ⟨sum_nonneg fun n hn => (hr n hn).1, ?_⟩
  have ht := sum_le_sum (fun n hn => (hr n hn).2)
  have hc : (block X).card = X := by rw [block,Nat.card_Ioc]; omega
  rw [sum_const,hc,nsmul_eq_mul,← mul_assoc] at ht
  exact ht

theorem switchedTest_hit {X : ℕ} {f : ℕ → ℝ} {e : ℝ}
    (hx : 2 ≤ X) (hd : cutoff X ≤ X + 1) (he : 0 ≤ e)
    (hf : ∀ n ∈ block X, n.Prime → ∀ r ∈ tailFactors X (cutoff X) n,
      let m := (n + 2) / r
      (if m = 1 then 1 else 0 : ℝ) - f m ∈ Set.Icc 0 e)
    (hbudget : (X : ℝ) * ceilingLog X ^ 2 * e < (Real.log X)^2) :
    0 < switchedTest X (cutoff X) f ↔ 0 < count (block X) := by
  obtain ⟨hl,hu⟩ := switchedTest_bounds hx hd he hf
  rcases correctedSurplus_gap hx hd with ⟨hz,hs⟩ | ⟨hp,hs⟩
  · constructor
    · intro h
      linarith only [hl,hs,h]
    · intro h
      exact False.elim (h.ne' hz)
  · exact iff_of_true (by linarith only [hu,hbudget,hs]) hp

run_cmd do
  for decl in [``contribution_split,
      ``switched_row,
      ``switched_block,
      ``many_switched,
      ``twin_sign,
      ``tailFactors_of_prime,
      ``class_balance,
      ``tp06_iff_class_balance,
      ``cofactor_nonunit,
      ``cofactor_one,
      ``switchedTest_bounds,
      ``switchedTest_hit] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
end
