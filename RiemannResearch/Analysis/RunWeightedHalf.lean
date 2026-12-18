/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunAdaptiveHalf
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Joint savings below half for weighted outgoing prime jumps

Positive drops of finite probability weights control the cost of translating
a test. One joint signed saving survives arbitrary changes of window shape.
Only the progression choices are fixed as the translation cost goes to zero.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

structure JumpWindow where
  start : ℕ
  len : ℕ
  w : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i ∈ Finset.range len, w i = 1
  edge : w len = 0

namespace JumpWindow

def avg (W : JumpWindow) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range W.len, W.w i * g (W.start+i)

def loss (W : JumpWindow) : ℝ :=
  ∑ i ∈ Finset.range W.len, max (W.w i - W.w (i+1)) 0

/-- Exact summation by parts, including the left endpoint. -/
theorem translate_identity (W : JumpWindow) (g : ℕ → ℝ) :
    W.avg (fun r => g (r+1)) - W.avg g =
      (∑ i ∈ Finset.range W.len, (W.w i - W.w (i+1)) * g (W.start+i+1)) -
        W.w 0 * g W.start := by
  have ht := Finset.sum_range_sub (fun i => W.w i * g (W.start+i)) W.len
  simp only [W.edge,zero_mul,Nat.add_zero,Finset.sum_sub_distrib] at ht
  unfold avg
  simp only [sub_mul,Finset.sum_sub_distrib,Nat.add_assoc]
  linarith only [ht]

theorem translate_le (W : JumpWindow) {g : ℕ → ℝ} (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) (n : ℕ) :
    W.avg (fun r => g (r+n)) ≤ W.avg g + n*W.loss := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f := fun r : ℕ => g (r+n)
    have h := W.translate_identity f
    have hu : (∑ i ∈ Finset.range W.len, (W.w i - W.w (i+1)) * f (W.start+i+1)) ≤
        W.loss := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_right (le_max_left _ (0:ℝ)) (hg _).1).trans
        (mul_le_of_le_one_right (le_max_right _ _) (hg _).2)
    have hn : 0 ≤ W.w 0 * f W.start := mul_nonneg (W.nonneg _) (hg _).1
    have he : (fun r : ℕ => g (r+n.succ)) = fun r => f (r+1) := by
      funext r
      unfold f
      rw [show r+n.succ = r+1+n by omega]
    change W.avg f ≤ _ at ih
    rw [he,Nat.cast_succ]
    linarith only [h,hu,hn,ih]

/-- A uniform interval lower bound transfers to any finite probability window. -/
theorem transfer (W : JumpWindow) {g : ℕ → ℝ} (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    {N : ℕ} (hn : 0 < N) {p : ℝ}
    (h : ∀ a : ℕ, p*N ≤ ∑ i ∈ Finset.range N, g (a+i)) :
    p ≤ W.avg g + N*W.loss := by
  have hl : 0 ≤ W.loss := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ hp
  calc
    p*N = ∑ r ∈ Finset.range W.len, W.w r * (p*N) := by
      rw [← Finset.sum_mul,W.mass,one_mul]
    _ ≤ ∑ r ∈ Finset.range W.len, W.w r * ∑ i ∈ Finset.range N, g (W.start+r+i) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h _) (W.nonneg r)
    _ = ∑ i ∈ Finset.range N, W.avg (fun r => g (r+i)) := by
      simp only [Finset.mul_sum,avg]
      rw [Finset.sum_comm]
    _ ≤ ∑ _i ∈ Finset.range N, (W.avg g + N*W.loss) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (W.translate_le hg i).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) hl) _)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

theorem vanishing {g : ℕ → ℝ} (h : ∀ᶠ r in atTop, g r = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ W : JumpWindow, W.loss ≤ ε ∧ W.avg g = 0 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hn' : 0 < n := by exact_mod_cast hp
  let w := fun i : ℕ => if i < n then 1/(n:ℝ) else 0
  have hm : ∑ i ∈ Finset.range n, w i = 1 := by
    calc
      _ = ∑ _i ∈ Finset.range n, 1/(n:ℝ) := Finset.sum_congr rfl fun i hi =>
        if_pos (Finset.mem_range.mp hi)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,one_div,mul_inv_cancel₀ hp.ne']
  let W : JumpWindow := ⟨a,n,w,by intro i; unfold w; split <;> positivity,
    hm,by simp [w]⟩
  refine ⟨W,?_,?_⟩
  · have ht := Finset.sum_range_sub w n
    rw [show w n = 0 by simp [w],show w 0 = 1/(n:ℝ) from if_pos hn'] at ht
    have heq : W.loss = ∑ i ∈ Finset.range n, (w i - w (i+1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply max_eq_left
      apply sub_nonneg.mpr
      change w (i+1) ≤ w i
      unfold w
      rw [if_pos (Finset.mem_range.mp hi)]
      split <;> first | exact le_rfl | positivity
    rw [heq,Finset.sum_sub_distrib]
    rw [Finset.sum_sub_distrib] at ht
    have hs : 1/(n:ℝ) < ε := by
      rw [div_lt_iff₀ hp,mul_comm]
      exact (div_lt_iff₀ he).mp hn
    linarith only [ht,hs]
  · apply Finset.sum_eq_zero
    intro i _
    change w i * g (a+i) = 0
    rw [ha (a+i) (by omega),mul_zero]

end JumpWindow

def weightedJump (j k : ℕ) (b : ℝ) (W : JumpWindow) : ℝ :=
  W.avg (jumpFlag (testValuation j k) b)

/-- The sum is signed. Excesses above half on some slopes are allowed. -/
def JointSaving (M : ℕ) (d : ℕ → ℝ) (G : ℝ) : Prop :=
  ∃ F : Finset ℕ, F ⊆ Finset.Icc M (M ^ 2) ∧ ∃ k : ℕ → ℕ,
    ∀ ε : ℝ, 0 < ε → ∃ W : ℕ → JumpWindow, (∀ j ∈ F, (W j).loss ≤ ε) ∧
      G ≤ ∑ j ∈ F, (1/2 - weightedJump j (k j) (d j) (W j))

private theorem jump_range (v : ℕ) (b : ℝ) (r : ℕ) :
    0 ≤ jumpFlag v b r ∧ jumpFlag v b r ≤ 1 := by
  unfold jumpFlag
  split <;> norm_num

open scoped Classical in
private theorem cost_bound (j k : ℕ) (b : ℝ) (hb : 0 ≤ b) (hd : b < slopeRate j)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ W : JumpWindow,
      1/2 - weightedJump j k b W ≤ (if adaptiveMiss j then (1:ℝ)/2 else 0) +
        δ + N*W.loss := by
  by_cases hm : adaptiveMiss j
  · refine ⟨0,fun W => ?_⟩
    have h : 0 ≤ weightedJump j k b W := by
      unfold weightedJump JumpWindow.avg
      apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (W.nonneg i) (jump_range (testValuation j k) b (W.start+i)).1
    rw [if_pos hm,Nat.cast_zero,zero_mul]
    linarith
  have hh : ¬ belowHalf (testValuation j k) b := fun h => hm ⟨k,b,hb,hd,h⟩
  unfold belowHalf at hh
  push Not at hh
  obtain ⟨K,hK⟩ := hh (1/2-δ) (by linarith)
  refine ⟨K+1,fun W => ?_⟩
  have h := W.transfer (jump_range (testValuation j k) b) (show 0 < K+1 by omega)
    (p := 1/2-δ) (fun a => (hK a (K+1) (by omega)).le)
  rw [if_neg hm]
  unfold weightedJump
  linarith only [h]

/-- Every half unit of persistent saving requires an exceptional slope. -/
theorem jointSaving_charge {M : ℕ} {d : ℕ → ℝ} {G : ℝ}
    (hd : ∀ j ∈ Finset.Icc M (M ^ 2), 0 ≤ d j ∧ d j < slopeRate j)
    (h : JointSaving M d G) :
    2*G ≤ ((adaptiveMissBand M).card : ℝ) := by
  classical
  obtain ⟨F,hF,k,hk⟩ := h
  by_contra! hc
  let gap := G - ((adaptiveMissBand M).card : ℝ)/2
  have hg : 0 < gap := by unfold gap; linarith
  let δ := gap / (2*((F.card:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (F.card:ℝ)*δ < gap/2 := by
    have he := (div_mul_cancel₀ gap (by positivity : 2*((F.card:ℝ)+1) ≠ 0))
    change δ * (2*((F.card:ℝ)+1)) = gap at he
    linarith only [he,hδ]
  choose! N hN using fun (j : ℕ) (hj : j ∈ F) => cost_bound j (k j) (d j)
    (hd j (hF hj)).1 (hd j (hF hj)).2 hδ
  let T := ∑ j ∈ F, (N j:ℝ)
  have ht : 0 ≤ T := by unfold T; positivity
  let ε := gap / (2*(T+1))
  have he : 0 < ε := by unfold ε; positivity
  have he' : T*ε < gap/2 := by
    have hx := div_mul_cancel₀ gap (by positivity : 2*(T+1) ≠ 0)
    change ε * (2*(T+1)) = gap at hx
    linarith only [hx,he]
  obtain ⟨W,hw,hs⟩ := hk ε he
  have hsum := hs.trans (Finset.sum_le_sum (s := F) (g := fun j =>
    (if adaptiveMiss j then (1:ℝ)/2 else 0) + δ + (N j:ℝ)*ε) (fun j hj =>
      (hN j hj (W j)).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hw j hj) (Nat.cast_nonneg _)) _)))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,← Finset.sum_mul] at hsum
  have hsub : F.filter adaptiveMiss ⊆ adaptiveMissBand M := by
    intro i hi
    obtain ⟨hi',hm⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hF hi',hm⟩
  have hl : ((F.filter adaptiveMiss).card:ℝ) ≤ (adaptiveMissBand M).card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  unfold gap at hδ' he'
  unfold T at he'
  linarith only [hsum,hδ',he',hl]

theorem jointSaving_strip {b s : ℝ} (hb : 0 ≤ b) (hu : b < 1 / 2)
    (hs : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s)
    {d : ℕ → ℝ} (hl : ∀ᶠ j in atTop, 0 ≤ d j ∧ d j ≤ b)
    (h : ∃ᶠ M : ℕ in atTop, JointSaving M d ((2 * (M : ℝ)) ^ s)) :
    maximalDisplacement ≤ b := by
  by_contra! hd
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (hl.and (slopeRate_tendsto.eventually_const_lt hd))
  have ht := adaptiveMissBand_power_zero hb hd hu hs
  obtain ⟨M,hm,ha,hp,hc⟩ := (h.and_eventually
    ((eventually_ge_atTop A).and ((eventually_gt_atTop 0).and
      (ht.eventually_lt_const zero_lt_one)))).exists
  have hx := jointSaving_charge (fun j hj => by
    obtain ⟨⟨hl',hu'⟩,hr⟩ := hA j (ha.trans (Finset.mem_Icc.mp hj).1)
    exact ⟨hl',hu'.trans_lt hr⟩) hm
  have hpos : 0 < (2 * (M : ℝ)) ^ s := by positivity
  have hsmall := (div_lt_iff₀ hpos).mp hc
  linarith only [hx,hpos,hsmall]

private theorem full_saving {u : ℝ} (hd : maximalDisplacement ≤ u)
    {M : ℕ} (hM : 6 ≤ M) {d : ℕ → ℝ}
    (hl : ∀ j ∈ Finset.Icc M (M ^ 2), max 0 (u - (1012174 / 10000) / (j : ℝ)) ≤ d j)
    {s : ℝ} (hs : s ≤ 1) : JointSaving M d ((2 * (M : ℝ)) ^ s) := by
  refine ⟨Finset.Icc M (M ^ 2),Finset.Subset.refl _,fun _ => 0,?_⟩
  intro ε he
  have spec (j : ℕ) (hj : j ∈ Finset.Icc M (M ^ 2)) :
      ∃ W : JumpWindow, W.loss ≤ ε ∧ weightedJump j 0 (d j) W = 0 := by
    refine JumpWindow.vanishing ?_ he
    have hj' : 4 ≤ j := le_trans (by omega : 4 ≤ M) (Finset.mem_Icc.mp hj).1
    obtain ⟨hv,hs'⟩ := testValuation_spec hj' 0
    have hm : ∀ z ∈ modes j, rate j z < d j := by
      intro z hz
      exact (rate_lt_clipped hj' hz).trans_le
        ((max_le_max le_rfl (by linarith only [hd])).trans (hl j hj))
    filter_upwards [(rise_small_of_rates hv hs' ((le_max_left _ _).trans (hl j hj))
      hm).eventually_lt_const zero_lt_one] with r hh
    rw [Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _),one_mul] at hh
    rw [jumpFlag,if_neg (not_lt.mpr hh.le)]
  have : Nonempty JumpWindow := by
    obtain ⟨W,_⟩ := spec M (Finset.mem_Icc.mpr ⟨le_rfl,by nlinarith⟩)
    exact ⟨W⟩
  choose! W hw hz using spec
  refine ⟨W,hw,?_⟩
  have hp : (6:ℝ) ≤ M := by exact_mod_cast hM
  have hcard : 4*M ≤ (Finset.Icc M (M ^ 2)).card := by
    rw [Nat.card_Icc]
    have : 5*M ≤ M ^ 2 := by nlinarith
    omega
  have hr : 4*(M:ℝ) ≤ ((Finset.Icc M (M ^ 2)).card:ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ (2*(M:ℝ))^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs
    _ ≤ ∑ _j ∈ Finset.Icc M (M ^ 2), (1:ℝ)/2 := by
      rw [Real.rpow_one,Finset.sum_const,nsmul_eq_mul]
      linarith
    _ = _ := Finset.sum_congr rfl fun j hj => by simp only [hz j hj,sub_zero]

/-- A single aggregate per quadratic band, with a potentially vanishing
average saving. The choice of slopes may change with the exponent. -/
theorem jointSaving_iff_strip {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1 / 2)
    {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 u))
    (hl : ∀ᶠ j : ℕ in atTop, max 0 (u - (1012174 / 10000) / (j : ℝ)) ≤ d j) :
    (∀ s : ℝ, s < 3*(1/2-u)/(3/2-u) →
      ∃ᶠ M : ℕ in atTop, JointSaving M d ((2 * (M : ℝ)) ^ s)) ↔ maximalDisplacement ≤ u := by
  constructor
  · intro h
    by_contra! hd
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd hu)
    obtain ⟨hd',hu'⟩ := lt_min_iff.mp hb'
    have hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < 3*(1/2-u)/(3/2-u) := by
      rw [div_lt_div_iff₀ (by linarith : 0 < 2 - (1/2 + b)) (by linarith : 0 < 3/2-u)]
      linarith only [hb]
    obtain ⟨s,hs,hs'⟩ := exists_between hq
    refine hd'.not_ge (jointSaving_strip (h₀.trans hb.le) hu' hs ?_ (h s hs'))
    filter_upwards [hl,ht.eventually_lt_const hb] with j hj h'
    exact ⟨(le_max_left _ _).trans hj,h'.le⟩
  · intro hd s hs
    have hq : 3*(1/2-u)/(3/2-u) ≤ 1 := by
      rw [div_le_iff₀ (by linarith : 0 < 3/2-u)]
      linarith
    obtain ⟨A,hA⟩ := eventually_atTop.mp hl
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (6:ℕ)] with M ha hm
    exact full_saving hd hm (fun j hj => hA j (ha.trans (Finset.mem_Icc.mp hj).1))
      (hs.le.trans hq)

theorem jointSaving_iff_RH :
    (∀ s : ℝ, s < 1 → ∃ᶠ M : ℕ in atTop,
      JointSaving M (fun _ => 0) ((2 * (M : ℝ)) ^ s)) ↔ RiemannHypothesis := by
  have h := jointSaving_iff_strip (u := 0) le_rfl (by norm_num)
    (d := fun _ => 0) tendsto_const_nhds (Eventually.of_forall fun j => by
      refine max_le le_rfl ?_
      have : 0 ≤ (1012174/10000) / (j:ℝ) := by positivity
      linarith)
  norm_num at h
  exact h.trans ⟨fun h' => maximalDisplacement_eq_zero_iff_RH.mp
    (le_antisymm h' maximalDisplacement_nonneg),
    fun h' => (maximalDisplacement_eq_zero_iff_RH.mpr h').le⟩

#print axioms JumpWindow.translate_identity
#print axioms JumpWindow.transfer
#print axioms jointSaving_charge
#print axioms jointSaving_iff_strip
#print axioms jointSaving_iff_RH

end RiemannResearch.Analysis.PrimeRuns
