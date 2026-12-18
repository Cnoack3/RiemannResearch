/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunJumpBand
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Reciprocal mass of slopes with persistent jump bias

The progression, bias size and sequence of window lengths can all depend on
the slope. Below the strip the biased slopes support a convergent power sum.
At the boundary every sufficiently large slope has bias.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- The progression is fixed before choosing arbitrarily long windows. -/
def jumpBias (d : ℝ) (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ a : ℕ,
    δ * N < |jumpCount j k d a N - (1/2)*N|

open scoped Classical in
def biasWeight (d t : ℝ) (j : ℕ) : ℝ :=
  if jumpBias d j then (j:ℝ)^(-t) else 0

theorem jumpBias_of_strip {j : ℕ} (hj : 4 ≤ j) {d : ℝ}
    (hd : maximalDisplacement ≤ d) : jumpBias d j := by
  refine ⟨hj,0,1/4,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [jumpFrequency_zero hj 0 hd (1/8) (by norm_num),
    eventually_gt_atTop (0:ℕ)] with N hn hp
  refine ⟨0,lt_of_lt_of_le ?_ (neg_le_abs _)⟩
  have h := (abs_le.mp (hn 0)).2
  have hr : (0:ℝ) < N := by exact_mod_cast hp
  linarith only [h,hr]

theorem jumpBias_outlier {j : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hr : d < slopeRate j) (h : jumpBias d j) : jumpOutlier j := by
  obtain ⟨_,k,δ,hδ,hk⟩ := h
  refine ⟨k,d,hd,hr,?_⟩
  intro hf
  obtain ⟨N,⟨a,ha⟩,hn⟩ := (hk.and_eventually (hf δ hδ)).exists
  exact ha.not_ge (hn a)

/-- A decaying cost per doubling gives bounded partial sums. -/
private theorem summable_of_doubling (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {C r : ℝ} (hc : 0 < C) (hr : r < 0)
    (h : ∀ᶠ M : ℕ in atTop, (∑ j ∈ Finset.range (2*M), f j) ≤
      (∑ j ∈ Finset.range M, f j) + C * (M:ℝ)^r) : Summable f := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  have hl := (hL L le_rfl).2
  have hp : (2:ℝ)^r < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hr
  let K := C / (1 - (2:ℝ)^r)
  have hk : 0 < K := div_pos hc (sub_pos.mpr hp)
  have he : K * (1 - (2:ℝ)^r) = C := div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hp))
  let S (n : ℕ) := ∑ j ∈ Finset.range n, f j
  let B := S L + K * (L:ℝ)^r
  have cover (n : ℕ) : ∃ M : ℕ, L ≤ M ∧ n ≤ M ∧ S M + K * (M:ℝ)^r ≤ B := by
    induction n with
    | zero => exact ⟨L,le_rfl,Nat.zero_le _,le_rfl⟩
    | succ n ih =>
      obtain ⟨M,hm,hn,hb⟩ := ih
      refine ⟨2*M,by omega,by omega,?_⟩
      have hstep : S (2*M) ≤ S M + C * (M:ℝ)^r := (hL M hm).1
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
        (Nat.cast_nonneg M)]
      rw [← he] at hstep
      linarith only [hstep,hb]
  apply summable_of_sum_range_le hf (c := B)
  intro n
  obtain ⟨M,_,hn,hb⟩ := cover n
  have hs : S n ≤ S M := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hn) (fun j _ _ => hf j)
  exact hs.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ K * (M:ℝ)^r)).trans hb)

open scoped Classical in
def slopeWeight (P : ℕ → Prop) (t : ℝ) (j : ℕ) : ℝ :=
  if P j then (j:ℝ)^(-t) else 0

open scoped Classical in
private theorem bias_block {M : ℕ} (hm : 2 ≤ M) {P Q : ℕ → Prop}
    (hd : ∀ j ≥ M, P j → Q j) {s t : ℝ} (ht : 0 < t)
    (hc : (((Finset.Icc M (M^2)).filter Q).card:ℝ) ≤ (2*(M:ℝ))^s) :
    (∑ j ∈ Finset.range (2*M), slopeWeight P t j) ≤
      (∑ j ∈ Finset.range M, slopeWeight P t j) + (2:ℝ)^s * (M:ℝ)^(s-t) := by
  let f := fun j => slopeWeight P t j
  let I := Finset.Icc M (M^2)
  have hp : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hsub : Finset.range (2*M) ⊆ Finset.range M ∪ I := by
    intro j hj
    have h := Finset.mem_range.mp hj
    have hsq : 2*M ≤ M^2 := by nlinarith
    by_cases hj' : j < M
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hj')
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have hdis : Disjoint (Finset.range M) I := by
    refine Finset.disjoint_left.mpr ?_
    intro j h₁ h₂
    exact (Finset.mem_range.mp h₁).not_ge (Finset.mem_Icc.mp h₂).1
  have hnon (j : ℕ) : 0 ≤ f j := by
    unfold f slopeWeight
    split <;> positivity
  calc
    _ ≤ ∑ j ∈ Finset.range M ∪ I, f j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnon j)
    _ = (∑ j ∈ Finset.range M, f j) + ∑ j ∈ I, f j := Finset.sum_union hdis
    _ ≤ (∑ j ∈ Finset.range M, f j) +
        ∑ j ∈ I, if Q j then (M:ℝ)^(-t) else 0 := by
      refine add_le_add le_rfl ?_
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_Icc.mp hj).1
      unfold f slopeWeight
      split
      next h =>
        rw [if_pos (hd j hj' h),
          Real.rpow_neg (Nat.cast_nonneg j), Real.rpow_neg hp.le]
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (M:ℝ)^t)
          (Real.rpow_le_rpow hp.le (by exact_mod_cast hj') ht.le)
      next => split <;> positivity
    _ ≤ _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
        (by positivity : 0 ≤ (M:ℝ)^(-t)))).trans_eq
      change (∑ j ∈ Finset.range M, f j) + (2*(M:ℝ))^s * (M:ℝ)^(-t) =
        (∑ j ∈ Finset.range M, f j) + (2:ℝ)^s * (M:ℝ)^(s-t)
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,
        Real.rpow_sub hp, Real.rpow_neg hp.le, div_eq_mul_inv, mul_assoc]

open scoped Classical in
theorem slopeWeight_of_count {P Q : ℕ → Prop} {s t : ℝ} (ht : 0 < t) (hst : s < t)
    (hw : ∀ᶠ j in atTop, P j → Q j)
    (hc : Tendsto (fun M : ℕ => (((Finset.Icc M (M ^ 2)).filter Q).card : ℝ) /
      (2 * (M : ℝ)) ^ s) atTop (𝓝 0)) : Summable (slopeWeight P t) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp hw
  refine summable_of_doubling _ ?_ (show 0 < (2:ℝ)^s by positivity) (sub_neg.mpr hst) ?_
  · intro j
    unfold slopeWeight
    split <;> positivity
  · filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (2:ℕ),
      hc.eventually_lt_const zero_lt_one] with M ha hm h
    have hm' : 0 < M := by omega
    have hpos : 0 < (2*(M:ℝ))^s := by positivity
    have hh := (div_lt_iff₀ hpos).mp h
    rw [one_mul] at hh
    exact bias_block (P := P) (Q := Q) (s := s) hm (fun j hj => hA j (ha.trans hj)) ht hh.le

/-- All exceptional events eventually contained in the *same* outlier set
inherit its summable powers, with no choice of thresholds in the proof. -/
theorem slopeWeight_summable {P : ℕ → Prop} {b t : ℝ}
    (hw : ∀ᶠ j in atTop, P j → jumpOutlier j)
    (hb : 0 ≤ b) (hD : b < maximalDisplacement) (hhalf : b < 1/2)
    (ht : 3*(1/2-b)/(3/2-b) < t) : Summable (slopeWeight P t) := by
  have hq : 0 < 3*(1/2-b)/(3/2-b) := div_pos (by linarith) (by linarith)
  obtain ⟨s,hs,hst⟩ := exists_between ht
  have hs' : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s := by
    rw [show 1 - (1/2 + b) = 1/2-b by ring, show 2 - (1/2 + b) = 3/2-b by ring]
    exact hs
  have hc := jumpOutlier_power_zero hb hD hhalf hs'
  exact slopeWeight_of_count (hq.trans ht) hst hw hc

/-- Any nonnegative threshold schedule with limit strictly below D gives a
summable exceptional set at each power above the indicated density exponent. -/
theorem biasWeight_summable {d : ℕ → ℝ} {u b t : ℝ} (hu : 0 ≤ u)
    (hd : Tendsto d atTop (𝓝 u)) (hn : ∀ᶠ j in atTop, 0 ≤ d j)
    (hb : u < b) (hD : b < maximalDisplacement) (hhalf : b < 1/2)
    (ht : 3*(1/2-b)/(3/2-b) < t) :
    Summable (fun j => biasWeight (d j) t j) := by
  refine slopeWeight_summable (P := fun j => jumpBias (d j) j) ?_ (hu.trans hb.le) hD hhalf ht
  filter_upwards [hn,hd.eventually_lt_const hb,slopeRate_tendsto.eventually_const_lt hD]
    with j hj hj' hj''
  exact jumpBias_outlier hj (hj'.trans hj'')

/-- A separate sequence of window lengths for each slope suffices. -/
theorem biasWeight_iff_strip {d : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u) (hh : u < 1/2)
    (hd : Tendsto d atTop (𝓝 u)) (hl : ∀ᶠ j in atTop, u ≤ d j) :
    (¬ Summable (fun j => biasWeight (d j) (3*(1/2-u)/(3/2-u)) j)) ↔
      maximalDisplacement ≤ u := by
  constructor
  · intro h
    by_contra! hx
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hx hh)
    obtain ⟨hD,hu'⟩ := lt_min_iff.mp hb'
    have ht : 3*(1/2-b)/(3/2-b) < 3*(1/2-u)/(3/2-u) := by
      rw [div_lt_div_iff₀ (by linarith : 0 < 3/2-b) (by linarith : 0 < 3/2-u)]
      linarith only [hb]
    exact h (biasWeight_summable hu hd (hl.mono fun _ hj => hu.trans hj) hb hD hu' ht)
  · intro h hs
    let q := 3*(1/2-u)/(3/2-u)
    have hq : q ≤ 1 := by
      unfold q
      rw [div_le_iff₀ (by linarith : 0 < 3/2-u)]
      linarith
    obtain ⟨A,hA⟩ := eventually_atTop.mp hl
    have he : (fun j : ℕ => biasWeight (d (j+(A+4))) q (j+(A+4))) =
        (fun j : ℕ => ((j+(A+4):ℕ):ℝ)^(-q)) := by
      funext j
      unfold biasWeight
      rw [if_pos (jumpBias_of_strip (by omega) (h.trans (hA _ (by omega))))]
    have htail := (summable_nat_add_iff (A+4)).mpr hs
    change Summable (fun j : ℕ => biasWeight (d (j+(A+4))) q (j+(A+4))) at htail
    rw [he] at htail
    have hall : Summable (fun j : ℕ => (j:ℝ)^(-q)) :=
      (summable_nat_add_iff (A+4)).mp htail
    exact (Real.summable_nat_rpow.mp hall).not_ge (by linarith)

/-- The unscaled unit-jump test with harmonic weights. -/
theorem harmonic_jumpBias_iff_RH :
    (¬ Summable (fun j => biasWeight 0 1 j)) ↔ RiemannHypothesis := by
  have h := biasWeight_iff_strip (u := 0) le_rfl (by norm_num)
    (d := fun _ => 0) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
  norm_num at h
  exact h.trans ⟨fun h' => maximalDisplacement_eq_zero_iff_RH.mp
    (le_antisymm h' maximalDisplacement_nonneg),
    fun h' => (maximalDisplacement_eq_zero_iff_RH.mpr h').le⟩

#print axioms biasWeight_summable
#print axioms biasWeight_iff_strip
#print axioms harmonic_jumpBias_iff_RH

end RiemannResearch.Analysis.PrimeRuns
