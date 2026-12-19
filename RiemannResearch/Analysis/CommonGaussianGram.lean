/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CommonMovingCutoff
import RiemannResearch.Analysis.CommonPrimeWindow
import RiemannResearch.Analysis.CommonOverlap
import RiemannResearch.Analysis.CommonOrdinateGram
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.FMZPrimeRHComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Common Gaussian weights on the positive zero occurrences

Source: user-provided Gaussian ordinate proposal, 2026-12-18.
The separation, finite identities and recovery implications below are algebraic.
The explicit-formula estimate is a separate analytic obligation.
-/
noncomputable section
open Finset Filter
namespace RiemannResearch.Analysis.OneOrdinate.Common.Gaussian
open Real ActualZeroOrdinate ZeroOrdinate Zeta23

/-- With the larger site first, the two lower bounds cover zero and
the closest signed log of any integer at least two. -/
theorem frequency_gaps {x : ℝ} (hx : 1 ≤ x) {r s : ℕ}
    (hr : r ∈ window x) (hs : s ∈ window x) (h : s < r)
    {n : ℕ} (hn : 2 ≤ n) :
    1 / (2*x) ≤ log r - log s ∧
    1 / (4*x) ≤ log n - (log r - log s) := by
  obtain ⟨hrl,hru⟩ := window_bounds hx hr
  obtain ⟨hsl,hsu⟩ := window_bounds hx hs
  have hp : 0 < (r:ℝ) := by linarith
  have hq : 0 < (s:ℝ) := by linarith
  have hc : (s:ℝ) < r := by exact_mod_cast h
  have ht : (r:ℝ) < 2*s := by linarith
  have ht' : r < 2*s := by exact_mod_cast ht
  have hi : (r:ℝ) + 1 ≤ 2*s := by exact_mod_cast (show r + 1 ≤ 2*s by omega)
  have hp' : 0 < log r - log s := sub_pos.mpr (log_lt_log hq hc)
  constructor
  · have hb := (window_ratio hx hr hs h).2.2.2
    rw [log_div hp.ne' hq.ne',div_le_iff₀ hp'] at hb
    rw [div_le_iff₀ (by linarith : 0 < 2*x),mul_comm]
    exact hb
  · have ha := log_le_sub_one_of_pos (show 0 < (r:ℝ)/(2*s) by positivity)
    rw [log_div hp.ne' (by positivity),log_mul (by norm_num) hq.ne'] at ha
    have ha' : 1 - (log 2 - (log r - log s)) ≤ (r:ℝ)/(2*s) := by linarith
    have hb := (le_div_iff₀ (by positivity : 0 < (2:ℝ)*s)).mp ha'
    have hd : 0 < log 2 - (log r - log s) := by
      have he := log_lt_log hp ht
      rw [log_mul (by norm_num) hq.ne'] at he
      linarith
    have he : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
    refine le_trans (b := log 2 - (log r - log s)) ?_ (by linarith)
    rw [div_le_iff₀ (by linarith : 0 < 4*x)]
    nlinarith only [hb,hi,mul_le_mul_of_nonneg_left
      (show 2*(s:ℝ) ≤ 4*x by linarith) hd.le]

def weight (D H t : ℝ) := exp (-(((t-H)/D)^2)) + exp (-(((t+H)/D)^2))

def mass (D H T : ℝ) := ∑ i : Copies T, weight D H (copyOrdinate T i)

def kernel (D H T : ℝ) (r s : ℕ) :=
  (∑ i : Copies T, weight D H (copyOrdinate T i) *
    cos ((log r - log s) * copyOrdinate T i)) / mass D H T

def column (D H T : ℝ) (A : Finset ℕ) (s : ℕ) := ∑ r ∈ A, kernel D H T r s

def reading (D H T : ℝ) (A B : Finset ℕ) := ∑ s ∈ B, column D H T A s

theorem mass_pos (D H : ℝ) {T : ℝ} (h : 0 < Ncount 0 T) : 0 < mass D H T := by
  apply sum_pos
  · intro i _
    unfold weight
    positivity
  · rw [← card_pos,card_univ,card_copies]
    exact h

theorem diagonal {D H T : ℝ} (h : 0 < mass D H T) (r : ℕ) :
    kernel D H T r r = 1 := by
  simp only [kernel,sub_self,zero_mul,cos_zero,mul_one]
  exact div_self h.ne'

theorem waves (D H T : ℝ) (A B : Finset ℕ) :
    reading D H T A B = (∑ i : Copies T, weight D H (copyOrdinate T i) *
      (wave A (fun _ => 1) (copyOrdinate T i) *
        star (wave B (fun _ => 1) (copyOrdinate T i))).re) / mass D H T := by
  have he (r s : ℕ) (t : ℝ) :
      cos ((log r - log s)*t) = (phase (log r) t * star (phase (log s) t)).re := by
    rw [← phase_sub]
    have hp (u : ℝ) : (phase u t).re = cos (u*t) := by simp [phase,Complex.exp_re]
    exact (hp _).symm
  unfold reading column kernel
  simp_rw [he,← Finset.sum_div]
  congr 1
  rw [show (∑ s ∈ B, ∑ r ∈ A, ∑ i : Copies T, weight D H (copyOrdinate T i) *
      (phase (log r) (copyOrdinate T i) * star (phase (log s) (copyOrdinate T i))).re) = _
    from sum_congr rfl (fun _ _ => sum_comm),sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [wave,Complex.ofReal_one,one_mul,star_sum,mul_sum,sum_mul,Complex.re_sum]

theorem exact_error {D H T : ℝ} (hm : 0 < mass D H T) (A B : Finset ℕ) :
    reading D H T A B - (B ∩ A).card =
      ∑ s ∈ B, ∑ r ∈ A.erase s, kernel D H T r s := by
  have col (s : ℕ) : column D H T A s - (if s ∈ A then (1:ℝ) else 0) =
      ∑ r ∈ A.erase s, kernel D H T r s := by
    unfold column
    by_cases h : s ∈ A
    · rw [if_pos h,← add_sum_erase A (fun r => kernel D H T r s) h,diagonal hm]
      ring
    · rw [if_neg h,sub_zero,erase_eq_of_notMem h]
  simp_rw [← col]
  rw [sum_sub_distrib,sum_boole,filter_mem_eq_inter]
  rfl

theorem error_bound {D H T δ : ℝ} {A B U : Finset ℕ}
    (hm : 0 < mass D H T) (ha : A ⊆ U) (hb : B ⊆ U)
    (he : ∀ r ∈ U, ∀ s ∈ U, r ≠ s → |kernel D H T r s| ≤ δ) :
    |reading D H T A B - (B ∩ A).card| ≤
      ((A.card : ℝ)*B.card - (B ∩ A).card)*δ := by
  rw [exact_error hm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (s : ℕ) (h : s ∈ B) :
      |∑ r ∈ A.erase s, kernel D H T r s| ≤
        ((A.card:ℝ) - if s ∈ A then (1:ℝ) else 0)*δ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (s := A.erase s) (g := fun _ => δ) fun r hr =>
      he r (ha (mem_erase.mp hr).2) s (hb h) (mem_erase.mp hr).1).trans ?_
    rw [sum_const,nsmul_eq_mul]
    by_cases hm' : s ∈ A
    · rw [if_pos hm',card_erase_of_mem hm',Nat.cast_sub (card_pos.mpr ⟨s,hm'⟩),Nat.cast_one]
    · rw [if_neg hm',erase_eq_of_notMem hm',sub_zero]
  refine (sum_le_sum hs).trans ?_
  rw [← sum_mul,sum_sub_distrib,sum_boole,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The error condition is for the whole reading. It permits cancellation
and can also be supplied by an entry estimate. -/
def Accurate (D H T : ℝ) (U : Finset ℕ) : Prop :=
  ∀ A ⊆ U, ∀ B ⊆ U, |reading D H T A B - (B ∩ A).card| < 1/2

theorem accurate_of_entries {D H T δ : ℝ} {U : Finset ℕ}
    (hm : 0 < mass D H T) (hd : 0 ≤ δ)
    (he : ∀ r ∈ U, ∀ s ∈ U, r ≠ s → |kernel D H T r s| ≤ δ)
    (hs : (U.card : ℝ) * U.card * δ < 1 / 2) : Accurate D H T U := by
  intro A ha B hb
  refine (error_bound hm ha hb he).trans_lt (lt_of_le_of_lt ?_ hs)
  refine mul_le_mul_of_nonneg_right ((sub_le_self _ (Nat.cast_nonneg _)).trans ?_) hd
  exact mul_le_mul (by exact_mod_cast card_le_card ha) (by exact_mod_cast card_le_card hb)
    (by positivity) (by positivity)

def excludes (D H T : ℝ) (U A B : Finset ℕ) (b : ℕ) : Prop :=
  (family U A B.card b).Nonempty →
    ∃ t z : ℝ, 0 ≤ z ∧ price U A B.card b (column D H T A) t z < reading D H T A B

theorem sound {D H T : ℝ} {U A B : Finset ℕ} {b : ℕ} (hb : B ⊆ U)
    (h : excludes D H T U A B b) : b < (B ∩ A).card := by
  by_contra! hn
  exact lt_irrefl _ ((price_exclusion_iff ..).mp h B (mem_family.mpr ⟨⟨hb,rfl⟩,hn⟩))

theorem all_budgets {D H T : ℝ} {U A B : Finset ℕ} (h : Accurate D H T U)
    (ha : A ⊆ U) (hb : B ⊆ U) (b : ℕ) :
    excludes D H T U A B b ↔ b < (B ∩ A).card := by
  refine ⟨sound hb,fun hi => (price_exclusion_iff ..).mpr ?_⟩
  intro Y hy
  obtain ⟨⟨hu,_⟩,hl⟩ := mem_family.mp hy
  have hgap : ((Y ∩ A).card:ℝ) + 1 ≤ (B ∩ A).card := by
    exact_mod_cast (show (Y ∩ A).card + 1 ≤ (B ∩ A).card by omega)
  change reading D H T A Y < reading D H T A B
  linarith only [hgap,(abs_lt.mp (h A ha Y hu)).2,(abs_lt.mp (h A ha B hb)).1]

theorem threshold {D H T : ℝ} {U A B : Finset ℕ} (h : Accurate D H T U)
    (ha : A ⊆ U) (hb : B ⊆ U) (b : ℕ) :
    (b:ℝ) + 1/2 < reading D H T A B ↔ b < (B ∩ A).card := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (h A ha B hb)
  constructor
  · intro hh
    by_contra! hn
    have he : ((B ∩ A).card:ℝ) ≤ b := by exact_mod_cast hn
    linarith
  · intro hh
    have he : (b:ℝ) + 1 ≤ (B ∩ A).card := by exact_mod_cast Nat.succ_le_of_lt hh
    linarith

#print axioms frequency_gaps
#print axioms all_budgets
#print axioms waves
#print axioms accurate_of_entries

end RiemannResearch.Analysis.OneOrdinate.Common.Gaussian
