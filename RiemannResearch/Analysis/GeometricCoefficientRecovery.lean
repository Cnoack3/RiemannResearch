/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Coefficient recovery from finite geometric tests

Source: the signed first-gap question. This extraction permits cancellation
among arbitrarily many harmonics, and neither the degree nor the sample
parameters must be fixed across heights.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
/-- A polynomial evaluated by starting at its constant coefficient. The
successor starts at the next coefficient. -/
def geomTest (A : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => A j + t * geomTest A t (j+1) n

theorem geomTest_sum (A : ℕ → ℝ) (t : ℝ) (j n : ℕ) :
    geomTest A t j n = ∑ i ∈ Finset.range n, t^i * A (j+i) := by
  induction n generalizing j with
  | zero => simp [geomTest]
  | succ n ih =>
    rw [geomTest,ih,Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,one_mul,add_zero,show ∀ i, j+1+i = j+(i+1) by omega,
      pow_succ',mul_assoc]
    exact add_comm _ _

theorem geomTest_bound {A : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ j, |A j| ≤ C) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (j n : ℕ) :
    |geomTest A t j n| ≤ 2*C := by
  induction n generalizing j with
  | zero => simp [geomTest,hc.le]
  | succ n ih =>
    rw [geomTest]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg ht]
    have le := mul_le_mul hu (ih (j+1)) (abs_nonneg _) (by norm_num)
    linarith only [le,h j]

/-- For any sufficiently small interval one may sample on both sides
of zero up to a vanishing tolerance. Parameters may depend on height,
provided they stay away from zero for each fixed interval. -/
def Straddle (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T in atTop, ∃ x ∈ Set.Icc r δ, ∃ y ∈ Set.Icc r δ, F T x ≤ ε ∧ -ε ≤ F T y

/-- Split off the constant coefficient. No sign is assumed for any later
coefficient. -/
theorem straddle_head {F G : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    (hs : Straddle F) {C : ℝ} (hc : 0 < C)
    (hb : ∀ᶠ T in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → |G T t| ≤ C)
    (heq : ∀ᶠ T in atTop, ∀ t : ℝ, F T t = a T + t * G T t) :
    Tendsto a atTop (𝓝 0) ∧ Straddle G := by
  have ha : Tendsto a atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨r,hr,h⟩ := hs (min (1/2) (ε/4/C)) (by positivity)
    filter_upwards [hb,heq,h (ε/4) (by positivity)] with T hT eq hx
    obtain ⟨x,hx,y,hy,h1,h2⟩ := hx
    have hh (t : ℝ) (ht : t ∈ Set.Icc r (min (1/2) (ε/4/C))) :
        |t * G T t| ≤ ε/4 := by
      have ht' := hr.trans_le ht.1
      rw [abs_mul,abs_of_pos ht']
      apply (mul_le_mul_of_nonneg_left (hT t ht' (le_min_iff.mp ht.2).1) ht'.le).trans
      exact (le_div_iff₀ hc).mp (le_min_iff.mp ht.2).2
    rw [eq] at h1 h2
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor
    · linarith only [he,h2,(abs_le.mp (hh y hy)).2]
    · linarith only [he,h1,(abs_le.mp (hh x hx)).1]
  refine ⟨ha,?_⟩
  intro δ hδ
  obtain ⟨r,hr,h⟩ := hs δ hδ
  refine ⟨r,hr,?_⟩
  intro ε he
  have hp : 0 < r*ε/2 := by positivity
  filter_upwards [heq,h _ hp,ha.eventually_const_lt (neg_lt_zero.mpr hp),
    ha.eventually_lt_const hp] with T eq hx ha1 ha2
  obtain ⟨x,hx,y,hy,h1,h2⟩ := hx
  rw [eq] at h1 h2
  refine ⟨x,hx,y,hy,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (hr.trans_le hx.1)
    linarith only [h1,ha1,mul_le_mul_of_nonneg_right hx.1 he.le]
  · apply le_of_mul_le_mul_left _ (hr.trans_le hy.1)
    linarith only [h2,ha2,mul_le_mul_of_nonneg_right hy.1 he.le]

theorem coefficient_recovery {A : ℝ → ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (ha : ∀ᶠ T in atTop, ∀ j, |A T j| ≤ C)
    {N : ℝ → ℕ} (hn : Tendsto N atTop atTop)
    (hs : Straddle (fun T t => geomTest (A T) t 0 (N T))) :
    ∀ j, Tendsto (fun T => A T j) atTop (𝓝 0) := by
  let F (j : ℕ) (T t : ℝ) := geomTest (A T) t j (N T - j)
  have step (j : ℕ) (h : Straddle (F j)) :
      Tendsto (fun T => A T j) atTop (𝓝 0) ∧ Straddle (F (j+1)) := by
    apply straddle_head h (show 0 < 2*C by positivity)
    · filter_upwards [ha] with T hT t ht hu
      exact geomTest_bound hc hT ht.le hu _ _
    · filter_upwards [hn.eventually_gt_atTop j] with T ht t
      unfold F
      rw [show N T - j = N T - (j+1) + 1 by omega,geomTest]
  have hall (j : ℕ) : Straddle (F j) := by
    induction j with
    | zero => simpa only [F,Nat.sub_zero] using hs
    | succ j ih => exact (step j ih).2
  exact fun j => (step j (hall j)).1

theorem geomTest_split (A : ℕ → ℝ) (t : ℝ) (j m n : ℕ) :
    geomTest A t j (m+n) =
      geomTest A t j m + t^m * geomTest A t (j+m) n := by
  induction m generalizing j with
  | zero => simp [geomTest]
  | succ m ih =>
    rw [Nat.succ_add,geomTest,geomTest,ih,show j+m.succ = j+1+m by omega,
      pow_succ]
    ring

theorem geomTest_tendsto {A : ℝ → ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (ha : ∀ᶠ T in atTop, ∀ j, |A T j| ≤ C)
    (hz : ∀ j, Tendsto (fun T => A T j) atTop (𝓝 0))
    {N : ℝ → ℕ} (hn : Tendsto N atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    Tendsto (fun T => geomTest (A T) t 0 (N T)) atTop (𝓝 0) := by
  have hp (j m : ℕ) : Tendsto (fun T => geomTest (A T) t j m) atTop (𝓝 0) := by
    induction m generalizing j with
    | zero => exact tendsto_const_nhds
    | succ m ih =>
      simpa only [geomTest,mul_zero,add_zero] using (hz j).add ((ih (j+1)).const_mul t)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one ht
    (hu.trans_lt (by norm_num : (1:ℝ)/2 < 1))).mul_const (2*C)
  rw [zero_mul] at hl
  obtain ⟨m,hm⟩ := (hl.eventually_lt_const (half_pos he)).exists
  filter_upwards [ha,hn.eventually_ge_atTop m,
    Metric.tendsto_nhds.mp (hp 0 m) _ (half_pos he)] with T hT hmT h
  rw [Real.dist_eq,sub_zero] at h ⊢
  rw [← Nat.add_sub_of_le hmT,geomTest_split]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_of_nonneg (pow_nonneg ht m)]
  have ht' := (mul_le_mul_of_nonneg_left (geomTest_bound hc hT ht hu (0+m) (N T-m))
    (pow_nonneg ht m)).trans_lt hm
  exact (add_lt_add h ht').trans_eq (add_halves ε)

/-- One-sided product bound permitting height-dependent pairs of weights. -/
def ProductUpper (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T in atTop, ∃ x ∈ Set.Icc r δ, ∃ y ∈ Set.Icc r δ, F T x * F T y ≤ ε

theorem ProductUpper.straddle {F : ℝ → ℝ → ℝ} (h : ProductUpper F) : Straddle F := by
  intro δ hd
  obtain ⟨r,hr,hh⟩ := h δ hd
  refine ⟨r,hr,?_⟩
  intro ε he
  filter_upwards [hh (ε*ε) (by positivity)] with T ht
  obtain ⟨x,hx,y,hy,hxy⟩ := ht
  have hu : ∃ u ∈ Set.Icc r δ, F T u ≤ ε := by
    by_contra! ht
    have h1 := ht x hx
    have h2 := ht y hy
    nlinarith only [hxy,mul_lt_mul_of_pos_left h1 he,
      mul_lt_mul_of_pos_right h2 (he.trans h1)]
  have hl : ∃ v ∈ Set.Icc r δ, -ε ≤ F T v := by
    by_contra! ht
    have h1 : ε < -F T x := lt_neg.mpr (ht x hx)
    have h2 : ε < -F T y := lt_neg.mpr (ht y hy)
    nlinarith only [hxy,mul_lt_mul_of_pos_left h1 he,
      mul_lt_mul_of_pos_right h2 (he.trans h1)]
  obtain ⟨u,hu,hs⟩ := hu
  obtain ⟨v,hv,hs'⟩ := hl
  exact ⟨u,hu,v,hv,hs,hs'⟩

theorem geomTest_iff {A : ℝ → ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (ha : ∀ᶠ T in atTop, ∀ j, |A T j| ≤ C)
    {N : ℝ → ℕ} (hn : Tendsto N atTop atTop) :
    ProductUpper (fun T t => geomTest (A T) t 0 (N T)) ↔
      ∀ j, Tendsto (fun T => A T j) atTop (𝓝 0) := by
  refine ⟨fun h => coefficient_recovery hc ha hn h.straddle,?_⟩
  intro hz δ hd
  let t := min δ (1/2)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t/2,half_pos ht,?_⟩
  intro ε he
  have h1 := geomTest_tendsto hc ha hz hn ht.le (min_le_right δ (1/2))
  have h2 := geomTest_tendsto hc ha hz hn (half_pos ht).le
    ((half_le_self ht.le).trans (min_le_right δ (1/2)))
  have hh := h1.mul h2
  rw [zero_mul] at hh
  filter_upwards [hh.eventually_lt_const he] with T hT
  exact ⟨t,⟨half_le_self ht.le,min_le_left _ _⟩,t/2,
    ⟨le_rfl,(half_le_self ht.le).trans (min_le_left _ _)⟩,hT.le⟩

theorem geomTest_sub (A B : ℕ → ℝ) (t : ℝ) (j n : ℕ) :
    geomTest (fun i => A i - B i) t j n = geomTest A t j n - geomTest B t j n := by
  simp only [geomTest_sum,mul_sub,Finset.sum_sub_distrib]

theorem geomTest_comparison {A B : ℝ → ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (hb : ∀ᶠ T in atTop, ∀ j, |A T j - B T j| ≤ C)
    (hh : ∀ j, Tendsto (fun T => A T j - B T j) atTop (𝓝 0))
    {N : ℝ → ℕ} (hn : Tendsto N atTop atTop) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    Tendsto (fun T => geomTest (A T) t 0 (N T) - geomTest (B T) t 0 (N T)) atTop (𝓝 0) := by
  simpa only [geomTest_sub] using
    geomTest_tendsto (A := fun T j => A T j - B T j) hc hb hh hn ht hu

/-- Uniform comparison, including weights depending on height and arbitrary
finite degrees. Only convergence for each fixed coefficient is required. -/
theorem geomTest_uniform {A B : ℝ → ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (hb : ∀ᶠ T in atTop, ∀ j, |A T j - B T j| ≤ C)
    (hh : ∀ j, Tendsto (fun T => A T j - B T j) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t ∈ Set.Icc (0:ℝ) (1/2), ∀ n : ℕ,
      |geomTest (A T) t 0 n - geomTest (B T) t 0 n| ≤ ε := by
  let D T j := |A T j - B T j|
  have ha : ∀ᶠ T in atTop, ∀ j, |D T j| ≤ C := by
    simpa only [D,abs_abs] using hb
  have hz (j : ℕ) : Tendsto (fun T => D T j) atTop (𝓝 0) := by
    simpa only [D,abs_zero] using (hh j).abs
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_const (2*C)
  rw [zero_mul] at hp
  obtain ⟨m,h₂⟩ := (hp.eventually_lt_const (half_pos he)).exists
  have hv (j k : ℕ) :
      Tendsto (fun T => geomTest (D T) (1/2) j k) atTop (𝓝 0) := by
    induction k generalizing j with
    | zero => exact tendsto_const_nhds
    | succ k ih =>
      simpa only [geomTest,mul_zero,add_zero] using
        (hz j).add ((ih (j+1)).const_mul ((1:ℝ)/2))
  filter_upwards [ha,(hv 0 m).eventually_lt_const (half_pos he)] with T h h₁ t ht n
  let r := m+n
  rw [← geomTest_sub,geomTest_sum]
  have hsum : |∑ i ∈ Finset.range n, t^i * (A T (0+i) - B T (0+i))| ≤
      geomTest (D T) (1/2) 0 r := by
    rw [geomTest_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans (b := ∑ i ∈ Finset.range n, (1/2:ℝ)^i * D T (0+i)) ?_ ?_
    · apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1 _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 i) (abs_nonneg _)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show n ≤ r from Nat.le_add_left n m))
      intro i _ _
      exact mul_nonneg (by positivity) (abs_nonneg _)
  apply hsum.trans
  unfold r
  rw [geomTest_split]
  have hu := (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (geomTest_bound hc h (by norm_num : (0:ℝ) ≤ 1/2) le_rfl
      (0+m) n)) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m)).trans h₂.le
  exact (add_le_add h₁.le hu).trans_eq (add_halves ε)

/--
info: 'RiemannResearch.Analysis.HarmonicGap.geomTest_uniform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geomTest_uniform

/--
info: 'RiemannResearch.Analysis.HarmonicGap.geomTest_comparison'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geomTest_comparison

/--
info: 'RiemannResearch.Analysis.HarmonicGap.geomTest_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geomTest_tendsto

/--
info: 'RiemannResearch.Analysis.HarmonicGap.geomTest_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geomTest_iff

/--
info: 'RiemannResearch.Analysis.HarmonicGap.geomTest_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geomTest_sum

/--
info: 'RiemannResearch.Analysis.HarmonicGap.straddle_head'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms straddle_head

/--
info: 'RiemannResearch.Analysis.HarmonicGap.coefficient_recovery'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coefficient_recovery

end RiemannResearch.Analysis.HarmonicGap
