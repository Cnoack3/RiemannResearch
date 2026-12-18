/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# One-sided lag-two bounds from the aggregated cosine kernel

First sum the signed contributions of all occurrence labels. Subtract a
unit at shift two and keep the known diagonal. For all other columns the
row bound needs only the number of primes in the window. Each real cut
gives an upper bound, with an exact formula for the slack.

For a fixed design, evaluating a row bound requires no shifted primality
test. Supplying the design and proving independent lower bounds on its
credit for actual ordinate data are separate questions.
-/

noncomputable section
open Filter Finset Real
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling

/-- The contribution before inserting a prime indicator at the column. -/
def Reading.edgeCos (a : Reading) (p s : ℕ) : ℝ :=
  if p ∈ a.sites ∧ s ∈ a.sites then
    a.weight * cos (a.angle + (a.gamma * log p - a.gamma * log s))
  else 0

theorem Reading.rowValue_edges (a : Reading) {x : ℝ} (hw : a.sites ⊆ window x)
    (p : ℕ) : a.rowValue p = ∑ s ∈ primeRows x, a.edgeCos p s := by
  rw [primeRows,sum_filter,Reading.rowValue]
  by_cases hp : p ∈ a.sites
  · rw [if_pos hp]
    refine Eq.trans ?_ (sum_subset hw (f := fun s =>
      if Nat.Prime s then a.edgeCos p s else 0) ?_)
    · apply sum_congr rfl
      intro s hs
      by_cases h : s.Prime <;> simp [primeBit,Reading.edgeCos,hp,hs,h]
    · intro s _ hs
      simp [Reading.edgeCos,hs]
  · simp [Reading.edgeCos,hp]

variable (b : Experiment) (labels : ℝ → Finset ℕ)

/-- The subtraction is at a fixed column regardless of its primality. -/
def lagKernel (x : ℝ) (p s : ℕ) : ℝ :=
  (∑ i ∈ labels x, (b x i).edgeCos p s) - if s = p+2 then 1 else 0

def boundaryBit (x : ℝ) (p : ℕ) :=
  if p+2 ∈ window x then (0:ℝ) else primeBit (p+2)

/-- A partner beyond the right endpoint lowers the true row error. -/
theorem lagKernel_exact {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (p : ℕ) :
    readRow b labels x p - primeBit (p+2) =
      (∑ s ∈ primeRows x, lagKernel b labels x p s) - boundaryBit x p := by
  have hrow : readRow b labels x p =
      ∑ i ∈ labels x, ∑ s ∈ primeRows x, (b x i).edgeCos p s :=
    sum_congr rfl fun i hi => (b x i).rowValue_edges (hw i hi) p
  rw [hrow,sum_comm]
  unfold lagKernel
  rw [sum_sub_distrib]
  have hit : (∑ s ∈ primeRows x, if s = p+2 then (1:ℝ) else 0) =
      if p+2 ∈ primeRows x then 1 else 0 := by simp
  rw [hit]
  by_cases hm : p+2 ∈ window x <;> by_cases hp : (p+2).Prime <;>
    simp [boundaryBit,primeBit,primeRows,hm,hp]

/-- A finite threshold bound for any unknown subset of a known size. -/
def cutSum (S : Finset ℕ) (k : ℕ) (v : ℕ → ℝ) (t : ℝ) :=
  (k:ℝ) * t + ∑ s ∈ S, max (v s - t) 0

theorem cutSum_slack {S T : Finset ℕ} (h : T ⊆ S) (v : ℕ → ℝ) (t : ℝ) :
    cutSum S T.card v t - (∑ s ∈ T, v s) =
      (∑ s ∈ T, max (t - v s) 0) + ∑ s ∈ S \ T, max (v s - t) 0 := by
  rw [cutSum,sum_sdiff_eq_sub h]
  have he : (∑ s ∈ T, max (t - v s) 0) =
      (∑ _s ∈ T, t) + (∑ s ∈ T, max (v s - t) 0) - (∑ s ∈ T, v s) := by
    rw [← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    rcases le_total (v s) t with hs|hs
    · rw [max_eq_left (sub_nonneg.mpr hs),max_eq_right (sub_nonpos.mpr hs)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr hs),max_eq_left (sub_nonneg.mpr hs)]
      ring
  rw [he,sum_const,nsmul_eq_mul]
  ring

theorem sum_le_cutSum {S T : Finset ℕ} (h : T ⊆ S) (v : ℕ → ℝ) (t : ℝ) :
    (∑ s ∈ T, v s) ≤ cutSum S T.card v t := by
  rw [← sub_nonneg,cutSum_slack h]
  exact add_nonneg (sum_nonneg fun _ _ => le_max_right _ _)
    (sum_nonneg fun _ _ => le_max_right _ _)

/-- The diagonal is signed. The count excludes the known prime p. -/
def kernelCap (x : ℝ) (p : ℕ) (t : ℝ) :=
  max (lagKernel b labels x p p + cutSum ((window x).erase p)
    ((primeRows x).card - 1) (lagKernel b labels x p) t) 0

theorem excess_le_kernelCap {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    {p : ℕ} (hp : p ∈ primeRows x) (t : ℝ) :
    excess (readRow b labels x) p ≤ kernelCap b labels x p t := by
  have hs : (primeRows x).erase p ⊆ (window x).erase p :=
    fun _ hm => mem_erase.mpr ⟨(mem_erase.mp hm).1,(mem_filter.mp (mem_erase.mp hm).2).1⟩
  have he := sum_le_cutSum hs (lagKernel b labels x p) t
  rw [card_erase_of_mem hp] at he
  have hb : 0 ≤ boundaryBit x p := by
    unfold boundaryBit primeBit
    split
    · exact le_rfl
    · split <;> norm_num
  rw [excess,lagKernel_exact b labels hw,kernelCap]
  apply max_le_max _ le_rfl
  rw [← add_sum_erase (primeRows x) (lagKernel b labels x p) hp]
  exact (sub_le_self _ hb).trans (add_le_add le_rfl he)

def kernelBudget (x : ℝ) (t : ℕ → ℝ) :=
  ∑ p ∈ primeRows x, kernelCap b labels x p (t p)

theorem cost_le_kernelBudget {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (t : ℕ → ℝ) :
    cost x (readRow b labels x) ≤ kernelBudget b labels x t :=
  sum_le_sum fun p hp => excess_le_kernelCap b labels hw hp (t p)

theorem screened_kernel_cost {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (t : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (u : ℝ) :
    cost x (screened (readRow b labels x) f u) ≤
      ∑ p ∈ primeRows x, if u < towerReading f (p+2) then
        min 1 (kernelCap b labels x p (t p)) else 0 := by
  apply sum_le_sum
  intro p hp
  have h := excess_le_kernelCap b labels hw hp (t p)
  have hz : 0 ≤ kernelCap b labels x p (t p) := le_max_right _ _
  have hu : screened (readRow b labels x) f u p ≤ 1 := by
    unfold screened capRow
    split
    · exact max_le (min_le_right _ _) zero_le_one
    · exact zero_le_one
  by_cases ha : (p+2).Prime
  · rw [excess,primeBit,if_pos ha,max_eq_right (sub_nonpos.mpr hu)]
    split
    · exact le_min zero_le_one hz
    · exact le_rfl
  rw [excess,primeBit,if_neg ha,sub_zero] at h ⊢
  by_cases ht : u < towerReading f (p+2)
  · rw [if_pos ht]
    apply le_min (max_le hu zero_le_one)
    rw [screened,if_pos ht,max_eq_left (le_max_right _ _)]
    exact (max_le_max (min_le_left _ _) le_rfl).trans h
  · simp [screened,ht]

theorem twins_of_kernelBudget (t : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop, (∀ i ∈ labels x, (b x i).sites ⊆ window x) ∧
      kernelBudget b labels x (t x) < moment b labels x) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  apply cosine_surplus b labels
  exact h.mono fun x hx => ⟨hx.1,(cost_le_kernelBudget b labels hx.1 (t x)).trans_lt hx.2⟩

/-- Force the selected rows to be columns as well. All remaining columns
are chosen jointly, so cancellation across the selected rows is retained. -/
def jointCap (x : ℝ) (S : Finset ℕ) (u : ℝ) :=
  (∑ s ∈ S, ∑ p ∈ S, lagKernel b labels x p s) +
    cutSum (window x \ S) ((primeRows x).card - S.card)
      (fun s => ∑ p ∈ S, lagKernel b labels x p s) u

theorem cost_le_jointCap {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x) :
    ∃ S ⊆ primeRows x, ∀ u : ℝ, cost x (readRow b labels x) ≤ jointCap b labels x S u := by
  let e := fun p => readRow b labels x p - primeBit (p+2)
  let S := (primeRows x).filter fun p => 0 < e p
  have hs : S ⊆ primeRows x := filter_subset _ _
  refine ⟨S,hs,fun u => ?_⟩
  have hc : cost x (readRow b labels x) = ∑ p ∈ S, e p := by
    unfold S cost
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    change max (e p) 0 = _
    split
    next h => exact max_eq_left h.le
    next h => exact max_eq_right (le_of_not_gt h)
  have hsub : primeRows x \ S ⊆ window x \ S := by
    intro s h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_filter.mp hm).1,hn⟩
  let v := fun s => ∑ p ∈ S, lagKernel b labels x p s
  have ht := sum_le_cutSum hsub v u
  rw [card_sdiff_of_subset hs] at ht
  rw [hc]
  calc
    _ ≤ ∑ p ∈ S, ∑ s ∈ primeRows x, lagKernel b labels x p s := by
      apply sum_le_sum
      intro p _
      unfold e
      rw [lagKernel_exact b labels hw]
      apply sub_le_self
      unfold boundaryBit primeBit
      split
      · exact le_rfl
      · split <;> norm_num
    _ = (∑ s ∈ S, v s) + ∑ s ∈ primeRows x \ S, v s := by
      rw [sum_comm,sum_sdiff_eq_sub hs]
      change (∑ s ∈ primeRows x, v s) = _
      ring
    _ ≤ _ := add_le_add le_rfl ht

/-- A single column cut at the sum of the individual thresholds
never costs more than granting each row its own choice of columns. -/
theorem jointCap_le_kernelBudget {x : ℝ} {S : Finset ℕ} (hs : S ⊆ primeRows x)
    (t : ℕ → ℝ) :
    jointCap b labels x S (∑ p ∈ S, t p) ≤ kernelBudget b labels x t := by
  let K := lagKernel b labels x
  let k := (primeRows x).card - S.card
  have hw : S ⊆ window x := hs.trans (filter_subset _ _)
  have hcut : cutSum (window x \ S) k (fun s => ∑ p ∈ S, K p s) (∑ p ∈ S, t p) ≤
      ∑ p ∈ S, cutSum (window x \ S) k (K p) (t p) := by
    unfold cutSum
    rw [sum_add_distrib,mul_sum]
    refine add_le_add le_rfl ?_
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro s _
    rw [← sum_sub_distrib]
    exact max_le (sum_le_sum fun _ _ => le_max_left _ _)
      (sum_nonneg fun _ _ => le_max_right _ _)
  have hrow (p : ℕ) (hp : p ∈ S) :
      (∑ s ∈ S, K p s) + cutSum (window x \ S) k (K p) (t p) ≤
        kernelCap b labels x p (t p) := by
    have he := sum_le_cutSum (show S.erase p ⊆ S.erase p from Subset.rfl) (K p) (t p)
    have hi : S.erase p ⊆ (window x).erase p := by
      intro s hm
      exact mem_erase.mpr ⟨(mem_erase.mp hm).1,hw (mem_erase.mp hm).2⟩
    have hd : window x \ S = (window x).erase p \ S.erase p := by
      ext s
      by_cases h : s = p
      · subst s
        simp [hp]
      · simp [h]
    have hk : (primeRows x).card - 1 = (S.erase p).card + k := by
      have hle := card_le_card hs
      have hpos := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
      rw [card_erase_of_mem hp]
      unfold k
      omega
    unfold kernelCap
    refine le_trans ?_ (le_max_left _ _)
    rw [← add_sum_erase S (K p) hp]
    refine le_trans (add_le_add (add_le_add le_rfl he) le_rfl) ?_
    change K p p + _ + _ ≤ K p p + cutSum _ _ (K p) _
    rw [hd,hk]
    unfold cutSum
    rw [sum_sdiff_eq_sub hi,Nat.cast_add]
    exact le_of_eq (by ring)
  unfold jointCap kernelBudget
  rw [sum_comm]
  refine le_trans (add_le_add le_rfl hcut) ?_
  rw [← sum_add_distrib]
  exact (sum_le_sum hrow).trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => le_max_right _ _))

theorem twins_of_jointCap
    (h : ∃ᶠ x in atTop, (∀ i ∈ labels x, (b x i).sites ⊆ window x) ∧
      ∀ S ⊆ primeRows x, ∃ u : ℝ, jointCap b labels x S u < moment b labels x) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  apply cosine_surplus b labels
  apply h.mono
  intro x hx
  obtain ⟨S,hs,he⟩ := cost_le_jointCap b labels hx.1
  obtain ⟨u,hu⟩ := hx.2 S hs
  exact ⟨hx.1,(he u).trans_lt hu⟩

/-- The candidate columns exclude every shifted false positive. -/
def freeColumns (x : ℝ) (S : Finset ℕ) :=
  (window x \ S).filter fun s => ∀ p ∈ S, s ≠ p+2

def screenedJointCap (x : ℝ) (S : Finset ℕ) (u : ℝ) :=
  min (S.card : ℝ) ((∑ s ∈ S, ∑ p ∈ S, lagKernel b labels x p s) +
    cutSum (freeColumns x S) ((primeRows x).card - S.card)
      (fun s => ∑ p ∈ S, lagKernel b labels x p s) u)

/-- Only lag-two independent subsets of the observed screen are needed.
The conclusion uses no shifted prime bits in its budget or subset constraints. -/
theorem screened_cost_le_joint {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (f : ℕ → ℕ → ℝ) (a : ℝ) :
    ∃ S ⊆ primeRows x,
      (∀ p ∈ S, p+2 ∉ S ∧ a < towerReading f (p+2) ∧ 0 < readRow b labels x p) ∧
      (primeRows x).card - S.card ≤ (freeColumns x S).card ∧
      ∀ u : ℝ, cost x (screened (readRow b labels x) f a) ≤ screenedJointCap b labels x S u := by
  let y := readRow b labels x
  let S := (primeRows x).filter fun p =>
    ¬ (p+2).Prime ∧ a < towerReading f (p+2) ∧ 0 < y p
  have hs : S ⊆ primeRows x := filter_subset _ _
  have hn (p : ℕ) (hp : p ∈ S) : ¬ (p+2).Prime := (mem_filter.mp hp).2.1
  have hsub : primeRows x \ S ⊆ freeColumns x S := by
    intro s h
    obtain ⟨hm,hout⟩ := mem_sdiff.mp h
    obtain ⟨hw',hprime⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw',hout⟩,?_⟩
    intro p hp he
    exact hn p hp (he ▸ hprime)
  refine ⟨S,hs,?_,?_,?_⟩
  · intro p hp
    exact ⟨fun h => hn p hp (mem_filter.mp (hs h)).2,(mem_filter.mp hp).2.2⟩
  · rw [← card_sdiff_of_subset hs]
    exact card_le_card hsub
  intro u
  have hc : cost x (screened y f a) = ∑ p ∈ S, min (y p) 1 := by
    unfold cost S
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : (p+2).Prime
    · have hu : screened y f a p ≤ 1 := by
        unfold screened capRow
        split
        · exact max_le (min_le_right _ _) zero_le_one
        · exact zero_le_one
      simp [excess,primeBit,h,max_eq_right (sub_nonpos.mpr hu)]
    rw [excess,primeBit,if_neg h,sub_zero]
    by_cases ha : a < towerReading f (p+2)
    · by_cases hy : 0 < y p
      · have hpos := le_min hy.le (zero_le_one : (0:ℝ) ≤ 1)
        simp [screened,capRow,h,ha,hy,max_eq_left hpos]
      · have hz : min (y p) 1 ≤ 0 := (min_le_left _ _).trans (le_of_not_gt hy)
        simp [screened,capRow,h,ha,hy,max_eq_right hz]
    · simp [screened,ha]
  rw [hc,screenedJointCap]
  apply le_min
  · calc
      _ ≤ ∑ _p ∈ S, (1:ℝ) := sum_le_sum fun _ _ => min_le_right _ _
      _ = _ := by simp
  let v := fun s => ∑ p ∈ S, lagKernel b labels x p s
  have ht := sum_le_cutSum hsub v u
  rw [card_sdiff_of_subset hs] at ht
  calc
    _ ≤ ∑ p ∈ S, ∑ s ∈ primeRows x, lagKernel b labels x p s := by
      apply sum_le_sum
      intro p hp
      have he := lagKernel_exact b labels hw p
      simp [primeBit,hn p hp,boundaryBit] at he
      exact (min_le_left (y p) 1).trans_eq he
    _ = (∑ s ∈ S, v s) + ∑ s ∈ primeRows x \ S, v s := by
      rw [sum_comm,sum_sdiff_eq_sub hs]
      change (∑ s ∈ primeRows x, v s) = _
      ring
    _ ≤ _ := add_le_add le_rfl ht

/-- Unsubtracted cosine total. Occurrence labels are summed individually,
including when their frequencies agree. -/
def rawColumn (x : ℝ) (S : Finset ℕ) (s : ℕ) :=
  ∑ i ∈ labels x, ∑ p ∈ S, (b x i).edgeCos p s

theorem rawColumn_eq_lag {S : Finset ℕ} {s : ℕ}
    (h : ∀ p ∈ S, s ≠ p + 2) (x : ℝ) :
    rawColumn b labels x S s = ∑ p ∈ S, lagKernel b labels x p s := by
  unfold rawColumn
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [lagKernel, if_neg (h p hp), sub_zero]

/-- Expand over all ordered pairs of labels, before taking any absolute values. -/
theorem rawColumn_gram (x : ℝ) (S W : Finset ℕ) :
    (∑ s ∈ W, (rawColumn b labels x S s)^2) =
      ∑ i ∈ labels x, ∑ j ∈ labels x, ∑ s ∈ W,
        (∑ p ∈ S, (b x i).edgeCos p s) * (∑ p ∈ S, (b x j).edgeCos p s) := by
  let g := fun i s => ∑ p ∈ S, (b x i).edgeCos p s
  calc
    _ = ∑ s ∈ W, ∑ i ∈ labels x, ∑ j ∈ labels x, g i s * g j s := by
      apply sum_congr rfl
      intro s _
      rw [pow_two, rawColumn, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]

/-- The modes with the sum and the difference of the frequencies both occur. -/
theorem Reading.edgeCos_pair (u v : Reading) {p q s : ℕ}
    (hu : p ∈ u.sites ∧ s ∈ u.sites) (hv : q ∈ v.sites ∧ s ∈ v.sites) :
    let A := u.angle + u.gamma * log p
    let B := v.angle + v.gamma * log q
    2 * (u.edgeCos p s * v.edgeCos q s) = u.weight * v.weight *
      (cos (A-B-(u.gamma-v.gamma)*log s) + cos (A+B-(u.gamma+v.gamma)*log s)) := by
  intro A B
  rw [Reading.edgeCos, Reading.edgeCos, if_pos hu, if_pos hv]
  have hd : A-B-(u.gamma-v.gamma)*log s =
      (A-u.gamma*log s) - (B-v.gamma*log s) := by ring
  have ha : A+B-(u.gamma+v.gamma)*log s =
      (A-u.gamma*log s) + (B-v.gamma*log s) := by ring
  rw [hd, ha, Real.cos_sub (A-u.gamma*log s) (B-v.gamma*log s),
    Real.cos_add (A-u.gamma*log s) (B-v.gamma*log s)]
  unfold A B
  rw [← add_sub_assoc, ← add_sub_assoc]
  ring

/-- Shifted columns within the window, excluding rows already forced. -/
def shiftedColumns (x : ℝ) (S : Finset ℕ) :=
  (window x \ S) \ freeColumns x S

theorem mem_shiftedColumns {x : ℝ} {S : Finset ℕ} {s : ℕ}
    (hi : ∀ p ∈ S, p + 2 ∉ S) :
    s ∈ shiftedColumns x S ↔ s ∈ window x ∧ ∃ p ∈ S, s = p + 2 := by
  constructor
  · intro h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    refine ⟨(mem_sdiff.mp hm).1,?_⟩
    by_contra he
    exact hn (mem_filter.mpr ⟨hm,fun p hp hsp => he ⟨p,hp,hsp⟩⟩)
  · rintro ⟨hw,p,hp,rfl⟩
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw,hi p hp⟩,
      fun hd => (mem_filter.mp hd).2 p hp rfl⟩

/-- The threshold and scale are independent, even on an empty set. -/
theorem cutSum_offcenter (D : Finset ℕ) (k : ℕ) (v : ℕ → ℝ) (u r : ℝ) :
    4*r * (cutSum D k v u - k*u) + (∑ s ∈ D, (|v s-u|-r)^2) =
      ∑ s ∈ D, (v s-(u-r))^2 := by
  rw [cutSum, add_sub_cancel_left, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rcases le_total (v s-u) 0 with h|h
  · rw [max_eq_right h, abs_of_nonpos h]
    ring
  · rw [max_eq_left h, abs_of_nonneg h]
    ring

/-- Exact costs removed from the full column energy. -/
theorem free_energy_split {x : ℝ} {S : Finset ℕ} (hs : S ⊆ window x)
    (v : ℕ → ℝ) (z : ℝ) :
    (∑ s ∈ freeColumns x S, (v s-z)^2) + (∑ s ∈ S, (v s-z)^2) +
      (∑ s ∈ shiftedColumns x S, (v s-z)^2) =
        ∑ s ∈ window x, (v s-z)^2 := by
  have hd : freeColumns x S ⊆ window x \ S := filter_subset _ _
  rw [shiftedColumns, sum_sdiff_eq_sub hd, sum_sdiff_eq_sub hs]
  ring

/-- A single feasible subset works for every threshold and scale.
The right hand side is the energy of the unmodified cosine columns.
No shifted prime test is used to compute the bound. -/
theorem screened_shift_energy {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (f : ℕ → ℕ → ℝ) (a : ℝ) :
    ∃ S ⊆ primeRows x,
      (∀ p ∈ S, p + 2 ∉ S ∧ a < towerReading f (p + 2) ∧ 0 < readRow b labels x p) ∧
      (primeRows x).card - S.card ≤ (freeColumns x S).card ∧
      let k := (primeRows x).card - S.card
      let v := rawColumn b labels x S
      ∀ u r : ℝ, 0 < r →
        4*r * (cost x (screened (readRow b labels x) f a) - (∑ s ∈ S, v s) - k*u) +
          (∑ s ∈ freeColumns x S, (|v s-u|-r)^2) +
          (∑ s ∈ S, (v s-(u-r))^2) +
          (∑ s ∈ shiftedColumns x S, (v s-(u-r))^2) ≤
          ∑ s ∈ window x, (v s-(u-r))^2 := by
  obtain ⟨S,hs,hi,hk,h⟩ := screened_cost_le_joint b labels hw f a
  refine ⟨S,hs,hi,hk,?_⟩
  intro k v u r hr
  have hw' : S ⊆ window x := hs.trans (filter_subset _ _)
  rw [← free_energy_split hw' v (u-r), ← cutSum_offcenter (freeColumns x S) k v u r]
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hr.le)
  refine sub_le_sub ?_ le_rfl
  apply sub_le_iff_le_add'.mpr
  refine (h u).trans ((min_le_right _ _).trans ?_)
  apply le_of_eq
  congr 1
  · apply sum_congr rfl
    intro s hs'
    exact (rawColumn_eq_lag b labels (S := S) (s := s)
      (fun p hp he => (hi p hp).1 (he ▸ hs')) x).symm
  · unfold cutSum
    congr 1
    apply sum_congr rfl
    intro s hd
    have he : v s = ∑ p ∈ S, lagKernel b labels x p s :=
      rawColumn_eq_lag b labels (mem_filter.mp hd).2 x
    rw [he]

/-- Mask the sample by the reading's sites on each side independently. -/
def Reading.phaseC (d : Reading) (S : Finset ℕ) (t : ℝ) :=
  ∑ p ∈ S, if p ∈ d.sites then cos (t + d.gamma * log p) else 0

def Reading.phaseS (d : Reading) (S : Finset ℕ) (t : ℝ) :=
  ∑ p ∈ S, if p ∈ d.sites then sin (t + d.gamma * log p) else 0

def Reading.phasePower (d : Reading) (S : Finset ℕ) (t : ℝ) :=
  (d.phaseC S t)^2 + (d.phaseS S t)^2

def Reading.phaseGap (d : Reading) (S H : Finset ℕ) :=
  (d.phaseC S d.angle - d.phaseC H 0)^2 + (d.phaseS S d.angle - d.phaseS H 0)^2

/-- Polarize each occurrence before summing. Shifted sites can cross a
support boundary, so the two masked powers need not coincide. -/
theorem Reading.edgeCos_polarize (d : Reading) (S H : Finset ℕ) :
    2 * (∑ s ∈ H, ∑ p ∈ S, d.edgeCos p s) =
      d.weight * (d.phasePower S d.angle + d.phasePower H 0 - d.phaseGap S H) := by
  have he : (∑ s ∈ H, ∑ p ∈ S, d.edgeCos p s) =
      d.weight * (d.phaseC S d.angle * d.phaseC H 0 +
        d.phaseS S d.angle * d.phaseS H 0) := by
    unfold Reading.phaseC Reading.phaseS
    rw [sum_comm, sum_mul, sum_mul, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases hp : p ∈ d.sites
    · by_cases hs : s ∈ d.sites
      · simp only [Reading.edgeCos, hp, hs, and_self, if_true, zero_add,
          ← add_sub_assoc, Real.cos_sub]
      · simp [Reading.edgeCos,hs]
    · simp [Reading.edgeCos,hp]
  rw [he, Reading.phasePower, Reading.phasePower, Reading.phaseGap]
  ring

theorem rawColumn_polarize (x : ℝ) (S H : Finset ℕ) :
    2 * (∑ s ∈ H, rawColumn b labels x S s) =
      ∑ i ∈ labels x, (b x i).weight * ((b x i).phasePower S (b x i).angle +
        (b x i).phasePower H 0 - (b x i).phaseGap S H) := by
  unfold rawColumn
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i _ => (b x i).edgeCos_polarize S H

/-- A lower bound for the energy removed on H using just three
occurrence powers. The free parameter permits either sign. -/
theorem rawColumn_energy_floor (x : ℝ) (S H : Finset ℕ) (z t : ℝ) :
    t * (∑ i ∈ labels x, (b x i).weight * ((b x i).phasePower S (b x i).angle +
      (b x i).phasePower H 0 - (b x i).phaseGap S H)) -
      (H.card : ℝ) * (2*t*z + t^2) ≤
      ∑ s ∈ H, (rawColumn b labels x S s-z)^2 := by
  rw [← rawColumn_polarize b labels x S H, ← mul_assoc, mul_sum]
  have hconst : (H.card : ℝ) * (2*t*z + t^2) = ∑ _s ∈ H, (2*t*z + t^2) := by
    rw [sum_const, nsmul_eq_mul]
  rw [hconst, ← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  linarith only [sq_nonneg (rawColumn b labels x S s-z-t)]

#print axioms Reading.edgeCos_polarize
#print axioms rawColumn_polarize
#print axioms rawColumn_energy_floor

#print axioms rawColumn_gram
#print axioms Reading.edgeCos_pair
#print axioms mem_shiftedColumns
#print axioms cutSum_offcenter
#print axioms free_energy_split
#print axioms screened_shift_energy

/-- A missing endpoint costs one. When both are present use the
smaller of the diameter and the angular distance. -/
def Reading.shiftLoss (d : Reading) (p : ℕ) : ℝ :=
  if p ∈ d.sites then
    if p + 2 ∈ d.sites then
      min 2 |d.angle + d.gamma * log p - d.gamma * log ((p + 2 : ℕ) : ℝ)|
    else 1
  else if p + 2 ∈ d.sites then 1 else 0

private theorem shifted_phase_sum {x : ℝ} {S : Finset ℕ} {d : Reading}
    (hd : d.sites ⊆ window x) (hi : ∀ p ∈ S, p + 2 ∉ S) (g : ℕ → ℝ) :
    (∑ s ∈ shiftedColumns x S, if s ∈ d.sites then g s else 0) =
      ∑ p ∈ S, if p + 2 ∈ d.sites then g (p + 2) else 0 := by
  have hs : shiftedColumns x S ⊆ S.image (fun p => p + 2) := by
    intro s h
    obtain ⟨_,p,hp,he⟩ := (mem_shiftedColumns hi).mp h
    exact mem_image.mpr ⟨p,hp,he.symm⟩
  have heq := sum_subset hs (f := fun s => if s ∈ d.sites then g s else 0) (by
    intro s hm hn
    obtain ⟨p,hp,he⟩ := mem_image.mp hm
    exact if_neg (fun h => hn ((mem_shiftedColumns hi).mpr ⟨hd h,p,hp,he.symm⟩)))
  rw [heq, sum_image]
  intro i _ j _ he
  exact Nat.add_right_cancel he

private theorem phase_dot_le {a b c d u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : a ^ 2 + b ^ 2 ≤ u ^ 2) (k : c ^ 2 + d ^ 2 ≤ v ^ 2) : a * c + b * d ≤ u * v := by
  have hm := mul_le_mul h k (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hsq : (a*c+b*d)^2 ≤ (u*v)^2 := by
    nlinarith only [hm, sq_nonneg (a*d-b*c)]
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (mul_nonneg hu hv)))

private theorem phase_sum_sq (S : Finset ℕ) (f g v : ℕ → ℝ)
    (h : ∀ p, 0 ≤ v p ∧ f p ^ 2 + g p ^ 2 ≤ v p ^ 2) :
    (∑ p ∈ S, f p)^2 + (∑ p ∈ S, g p)^2 ≤ (∑ p ∈ S, v p)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    have hd := phase_dot_le (h a).1 (sum_nonneg fun i _ => (h i).1) (h a).2 ih
    nlinarith only [ih, (h a).2, hd]

private theorem phase_chord (A B : ℝ) :
    (cos A-cos B)^2 + (sin A-sin B)^2 ≤ (min 2 |A-B|)^2 := by
  let t := (A-B)/2
  have hc : cos (A-B) = 1 - 2 * sin t ^ 2 := by
    calc
      _ = cos (t+t) := by unfold t; congr 1; ring
      _ = _ := by rw [Real.cos_add]; linarith [Real.sin_sq_add_cos_sq t]
  have he : (cos A-cos B)^2 + (sin A-sin B)^2 = (2*|sin t|)^2 := by
    rw [Real.cos_sub] at hc
    rw [mul_pow,sq_abs]
    linarith only [hc,Real.sin_sq_add_cos_sq A,Real.sin_sq_add_cos_sq B]
  rw [he]
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) _ 2
  refine le_min (by linarith [Real.abs_sin_le_one t]) ?_
  have h : |sin t| ≤ |t| := Real.abs_sin_le_abs
  unfold t at h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

/-- No regularity of the mask or separation of frequencies is needed. -/
theorem Reading.phaseGap_le {d : Reading} {x : ℝ} {S : Finset ℕ}
    (hd : d.sites ⊆ window x) (hi : ∀ p ∈ S, p + 2 ∉ S) :
    d.phaseGap S (shiftedColumns x S) ≤ (∑ p ∈ S, d.shiftLoss p)^2 := by
  unfold Reading.phaseGap Reading.phaseC Reading.phaseS
  rw [shifted_phase_sum hd hi (fun s => cos (0+d.gamma*log s)),
      shifted_phase_sum hd hi (fun s => sin (0+d.gamma*log s)),
      ← sum_sub_distrib, ← sum_sub_distrib]
  apply phase_sum_sq
  intro p
  by_cases hp : p ∈ d.sites
  · by_cases hq : p + 2 ∈ d.sites
    · simp only [Reading.shiftLoss, if_pos hp, if_pos hq, zero_add]
      exact ⟨le_min (by norm_num) (abs_nonneg _), phase_chord _ _⟩
    · simp [Reading.shiftLoss,hp,hq,Real.cos_sq_add_sin_sq]
  · by_cases hq : p + 2 ∈ d.sites <;>
      simp [Reading.shiftLoss,hp,hq,Real.cos_sq_add_sin_sq]

/-- Lower bound the energy removed from the leakage estimate using
masked powers and the pointwise phase losses at shift two. -/
theorem rawColumn_energy_of_shiftLoss {x : ℝ} {S : Finset ℕ}
    (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (hi : ∀ p ∈ S, p + 2 ∉ S) (z t : ℝ) (ht : 0 ≤ t) :
    let H := shiftedColumns x S
    t * (∑ i ∈ labels x, (b x i).weight * ((b x i).phasePower S (b x i).angle +
      (b x i).phasePower H 0 - (∑ p ∈ S, (b x i).shiftLoss p)^2)) -
      (H.card : ℝ) * (2*t*z + t^2) ≤
      ∑ s ∈ H, (rawColumn b labels x S s-z)^2 := by
  intro H
  refine le_trans ?_ (rawColumn_energy_floor b labels x S H z t)
  refine sub_le_sub (mul_le_mul_of_nonneg_left (sum_le_sum ?_) ht) le_rfl
  intro i h
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (Reading.phaseGap_le (hw i h) hi)) (b x i).nonneg

#print axioms Reading.phaseGap_le
#print axioms rawColumn_energy_of_shiftLoss

/-- The quadratic estimate keeps an exact sum of squares. No division
by the column count is needed, so empty designs are allowed. -/
theorem cutSum_centered_exact (D : Finset ℕ) (k : ℕ) (v : ℕ → ℝ)
    (c q r : ℝ) (hq : (D.card : ℝ) * q = k)
    (hc : (∑ s ∈ D, (v s - c)) = 0) :
    4*r * (cutSum D k v (c + (1-2*q)*r) - k*c) +
      (∑ s ∈ D, (|v s - (c + (1-2*q)*r)| - r)^2) =
      (∑ s ∈ D, (v s-c)^2) + 4*(k:ℝ)*(1-q)*r^2 := by
  have ht (s : ℕ) :
      4*r * max (v s - (c + (1-2*q)*r)) 0 +
        (|v s - (c + (1-2*q)*r)| - r)^2 =
      (v s-c)^2 + 4*q*r*(v s-c) + 4*q^2*r^2 := by
    rcases le_total (v s - (c + (1-2*q)*r)) 0 with h|h
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
  have h := Finset.sum_congr (show D = D from rfl) (fun s _ => ht s)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib,
    ← mul_sum, hc, mul_zero, add_zero, sum_const, nsmul_eq_mul] at h
  have hq' : (D.card : ℝ) * (4*q^2*r^2) = 4*(k:ℝ)*q*r^2 := by
    rw [← hq]
    ring
  rw [hq'] at h
  unfold cutSum
  linarith only [h]
/-- Dropping the nonnegative remainder from the centered identity
gives the one-sided variance bound at every positive scale. Keeping
the scale free avoids dividing by the number of candidate columns. -/
theorem cutSum_centered_upper (D : Finset ℕ) (k : ℕ) (v : ℕ → ℝ)
    (c q r : ℝ) (hr : 0 < r) (hq : (D.card : ℝ) * q = k)
    (hc : (∑ s ∈ D, (v s - c)) = 0) :
    cutSum D k v (c + (1-2*q)*r) ≤
      k*c + (∑ s ∈ D, (v s-c)^2) / (4*r) + (k:ℝ)*(1-q)*r := by
  have h := cutSum_centered_exact D k v c q r hq hc
  have hrem : 0 ≤ ∑ s ∈ D, (|v s - (c + (1-2*q)*r)| - r)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmain :
      4*r * (cutSum D k v (c + (1-2*q)*r) - k*c) ≤
        (∑ s ∈ D, (v s-c)^2) + 4*(k:ℝ)*(1-q)*r^2 := by
    linarith
  have hfour : 0 < 4*r := mul_pos (by norm_num) hr
  have hdiv :
      cutSum D k v (c + (1-2*q)*r) - k*c ≤
        ((∑ s ∈ D, (v s-c)^2) + 4*(k:ℝ)*(1-q)*r^2) / (4*r) := by
    apply (le_div_iff₀ hfour).2
    nlinarith [hmain]
  calc
    cutSum D k v (c + (1-2*q)*r) =
        k*c + (cutSum D k v (c + (1-2*q)*r) - k*c) := by ring
    _ ≤ k*c + ((∑ s ∈ D, (v s-c)^2) + 4*(k:ℝ)*(1-q)*r^2) / (4*r) := by
      simpa [add_comm] using add_le_add_left hdiv ((k:ℝ)*c)
    _ = k*c + (∑ s ∈ D, (v s-c)^2) / (4*r) + (k:ℝ)*(1-q)*r := by
      field_simp
      ring


/-- One subset works simultaneously for every positive scale. The
remainder is retained even when the signed column totals are uneven. -/
theorem screened_cost_centered {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (f : ℕ → ℕ → ℝ) (a : ℝ) :
    ∃ S ⊆ primeRows x,
      (∀ p ∈ S, p+2 ∉ S ∧ a < towerReading f (p+2) ∧ 0 < readRow b labels x p) ∧
      (primeRows x).card - S.card ≤ (freeColumns x S).card ∧
      let D := freeColumns x S
      let k := (primeRows x).card - S.card
      let v := fun s => ∑ p ∈ S, lagKernel b labels x p s
      ∀ c q r : ℝ, 0 < r → (D.card : ℝ) * q = k → (∑ s ∈ D, (v s - c)) = 0 →
        4*r * (cost x (screened (readRow b labels x) f a) - (∑ s ∈ S, v s) - k*c) +
          (∑ s ∈ D, (|v s - (c + (1-2*q)*r)| - r)^2) ≤
          (∑ s ∈ D, (v s-c)^2) + 4*(k:ℝ)*(1-q)*r^2 := by
  obtain ⟨S,hs,hi,hk,h⟩ := screened_cost_le_joint b labels hw f a
  refine ⟨S,hs,hi,hk,?_⟩
  intro D k v c q r hr hq hc
  rw [← cutSum_centered_exact D k v c q r hq hc]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hr.le)
  refine sub_le_sub ?_ le_rfl
  exact sub_le_iff_le_add'.mpr ((h (c + (1-2*q)*r)).trans (min_le_right _ _))

/-- The screened false-positive cost is controlled by its signed
retained term, the fitted mean, and an explicit variance penalty. -/
theorem screened_cost_centered_upper {x : ℝ}
    (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (f : ℕ → ℕ → ℝ) (a : ℝ) :
    ∃ S ⊆ primeRows x,
      (∀ p ∈ S, p+2 ∉ S ∧ a < towerReading f (p+2) ∧ 0 < readRow b labels x p) ∧
      (primeRows x).card - S.card ≤ (freeColumns x S).card ∧
      let D := freeColumns x S
      let k := (primeRows x).card - S.card
      let v := fun s => ∑ p ∈ S, lagKernel b labels x p s
      ∀ c q r : ℝ, 0 < r → (D.card : ℝ) * q = k → (∑ s ∈ D, (v s - c)) = 0 →
        cost x (screened (readRow b labels x) f a) ≤
          (∑ s ∈ S, v s) + k*c + (∑ s ∈ D, (v s-c)^2) / (4*r) +
            (k:ℝ)*(1-q)*r := by
  obtain ⟨S,hs,hi,hk,h⟩ := screened_cost_centered b labels hw f a
  refine ⟨S,hs,hi,hk,?_⟩
  intro D k v c q r hr hq hc
  have hfull := h c q r hr hq hc
  have hrem : 0 ≤ ∑ s ∈ D, (|v s - (c + (1-2*q)*r)| - r)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmain :
      4*r * (cost x (screened (readRow b labels x) f a) -
        (∑ s ∈ S, v s) - k*c) ≤
        (∑ s ∈ D, (v s-c)^2) + 4*(k:ℝ)*(1-q)*r^2 := by
    linarith
  have hfour : 0 < 4*r := mul_pos (by norm_num) hr
  have hdiv :
      cost x (screened (readRow b labels x) f a) -
        (∑ s ∈ S, v s) - k*c ≤
        ((∑ s ∈ D, (v s-c)^2) + 4*(k:ℝ)*(1-q)*r^2) / (4*r) := by
    apply (le_div_iff₀ hfour).2
    nlinarith [hmain]
  calc
    cost x (screened (readRow b labels x) f a) =
        (∑ s ∈ S, v s) + k*c +
          (cost x (screened (readRow b labels x) f a) -
            (∑ s ∈ S, v s) - k*c) := by ring
    _ ≤ (∑ s ∈ S, v s) + k*c +
        ((∑ s ∈ D, (v s-c)^2) + 4*(k:ℝ)*(1-q)*r^2) / (4*r) := by
      simpa [add_comm] using
        add_le_add_left hdiv ((∑ s ∈ S, v s) + (k:ℝ)*c)
    _ = (∑ s ∈ S, v s) + k*c + (∑ s ∈ D, (v s-c)^2) / (4*r) +
          (k:ℝ)*(1-q)*r := by
      field_simp
      ring

#print axioms cutSum_centered_upper
#print axioms screened_cost_centered_upper

#print axioms cutSum_centered_exact
#print axioms screened_cost_centered

#print axioms screened_cost_le_joint
#print axioms cost_le_jointCap
#print axioms jointCap_le_kernelBudget
#print axioms twins_of_jointCap

#print axioms lagKernel_exact
#print axioms cutSum_slack
#print axioms cost_le_kernelBudget
#print axioms screened_kernel_cost
#print axioms twins_of_kernelBudget

end RiemannResearch.Analysis.OneOrdinate
