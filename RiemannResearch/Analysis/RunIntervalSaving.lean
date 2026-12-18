/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunWeightedHalf
import RiemannResearch.Analysis.RunBanachDensity
import RiemannResearch.Analysis.RunJumpBand
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunAdaptiveHalf
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact interval tests and choice of progressions

Source: user-provided question on RunWeightedHalf. A fixed length has a
minimizing start. A supremum over progressions need not be attained by a
general family, so strict inequalities are used when extracting witnesses.

For a fixed band define S as the sum, over all slopes, of the supremum
over k of the positive part of 1/2 minus the lower density. Every G < S
is achieved by fixed progression choices, and every achieved G is ≤ S.
Equality is characterized separately. For a power threshold, passing to
a slightly larger exponent below the same critical exponent absorbs the
strict inequality. This is why the optimized criteria have a closed
inequality even in the absence of a general attainment theorem.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate JumpWindow

def jumpTest (j k : ℕ) (b : ℝ) := jumpFlag (testValuation j k) b

theorem jumpTest_range (j k : ℕ) (b : ℝ) (r : ℕ) :
    0 ≤ jumpTest j k b r ∧ jumpTest j k b r ≤ 1 := by
  unfold jumpTest jumpFlag
  split <;> norm_num

theorem jump_min_attained (j k : ℕ) (b : ℝ) (n : ℕ) :
    ∃ a : ℕ, jumpCount j k b a n = blockMin (jumpTest j k b) n := by
  let c (a : ℕ) := ((Finset.range n).filter fun i =>
    Real.exp (runCenter (runIndex (testValuation j k) (a+i)) * b) <
      riseAt (testValuation j k) (a+i)).card
  have hc (a : ℕ) : jumpCount j k b a n = (c a : ℝ) := by
    unfold jumpCount jumpFlag c
    rw [Finset.sum_boole]
  obtain ⟨a,ha⟩ := Nat.sInf_mem (Set.range_nonempty c)
  refine ⟨a,le_antisymm ?_ (blockMin_le (jumpTest_range j k b) a n)⟩
  apply le_ciInf
  intro t
  change jumpCount j k b a n ≤ jumpCount j k b t n
  rw [hc,hc,ha]
  exact Nat.cast_le.mpr (Nat.sInf_le (Set.mem_range_self t))

def jumpDensity (j k : ℕ) (b : ℝ) := lowerDensity (jumpTest j k b)

theorem interval_saving_limit (F : Finset ℕ) (d : ℕ → ℝ) (k : ℕ → ℕ) :
    Tendsto (fun n => ∑ j ∈ F, (1/2 - minFreq (jumpTest j (k j) (d j)) n))
      atTop (𝓝 (∑ j ∈ F, (1/2 - jumpDensity j (k j) (d j)))) :=
  tendsto_finsetSum F fun j _ =>
    tendsto_const_nhds.sub (minFreq_tendsto (jumpTest_range j (k j) (d j)))

/-- One common length, exact minima, no slack even at equality. -/
theorem fixed_saving_iff (F : Finset ℕ) (d : ℕ → ℝ) (k : ℕ → ℕ) (G : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ W : ℕ → JumpWindow, (∀ j ∈ F, (W j).loss ≤ ε) ∧
      G ≤ ∑ j ∈ F, (1/2 - weightedJump j (k j) (d j) (W j))) ↔
    G ≤ ∑ j ∈ F, (1/2 - jumpDensity j (k j) (d j)) := by
  constructor
  · intro h
    have ht : Tendsto (fun ε => ∑ j ∈ F,
        (1/2 - budgetMin (jumpTest j (k j) (d j)) ε)) (𝓝[>] (0:ℝ))
        (𝓝 (∑ j ∈ F, (1/2 - jumpDensity j (k j) (d j)))) :=
      tendsto_finsetSum F fun j _ =>
        tendsto_const_nhds.sub (budget_tendsto (jumpTest_range j (k j) (d j)))
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε he
    obtain ⟨W,hw,hs⟩ := h ε he
    exact hs.trans (Finset.sum_le_sum fun j hj => sub_le_sub_left
      (budget_le_avg (jumpTest_range j (k j) (d j)) (hw j hj)) _)
  · intro h ε he
    obtain ⟨n,hn,hle⟩ := feasible_length he
    choose a ha using fun j => jump_min_attained j (k j) (d j) n
    refine ⟨fun j => uniform (a j) n hn, fun j _ => (uniform_loss _ _ _).trans_le hle,
      h.trans (Finset.sum_le_sum ?_)⟩
    intro j _
    apply sub_le_sub_left
    unfold weightedJump
    rw [uniform_avg]
    change jumpCount j (k j) (d j) (a j) n / n ≤ _
    rw [ha]
    exact minFreq_le_density (jumpTest_range _ _ _) n

theorem jointSaving_iff_intervals (M : ℕ) (d : ℕ → ℝ) (G : ℝ) :
    JointSaving M d G ↔ ∃ F : Finset ℕ, F ⊆ Finset.Icc M (M^2) ∧ ∃ k : ℕ → ℕ,
      G ≤ ∑ j ∈ F, (1/2 - jumpDensity j (k j) (d j)) := by
  unfold JointSaving
  simp_rw [fixed_saving_iff]

/-- The slope subset is optimized exactly by keeping positive savings. -/
def rowSaving (j k : ℕ) (b : ℝ) : ℝ := max (1/2 - jumpDensity j k b) 0

def bestSaving (j : ℕ) (b : ℝ) : ℝ := ⨆ k, rowSaving j k b

def bandSaving (M : ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc M (M^2), bestSaving j (d j)

theorem rowSaving_le_half (j k : ℕ) (b : ℝ) : rowSaving j k b ≤ 1/2 :=
  max_le (sub_le_self _ (density_nonneg (jumpTest_range j k b))) (by norm_num)

theorem rowSaving_le_best (j k : ℕ) (b : ℝ) : rowSaving j k b ≤ bestSaving j b :=
  le_ciSup ⟨1/2,Set.forall_mem_range.mpr fun k => rowSaving_le_half j k b⟩ k

theorem bestSaving_bounds (j : ℕ) (b : ℝ) : 0 ≤ bestSaving j b ∧ bestSaving j b ≤ 1/2 :=
  ⟨(le_max_right _ _).trans (rowSaving_le_best j 0 b),ciSup_le fun k => rowSaving_le_half j k b⟩

theorem jointSaving_iff_rows (M : ℕ) (d : ℕ → ℝ) (G : ℝ) :
    JointSaving M d G ↔ ∃ k : ℕ → ℕ, G ≤
      ∑ j ∈ Finset.Icc M (M^2), rowSaving j (k j) (d j) := by
  rw [jointSaving_iff_intervals]
  constructor
  · rintro ⟨F,hF,k,h⟩
    refine ⟨k,h.trans ?_⟩
    exact (Finset.sum_le_sum (s := F) fun j _ =>
      le_max_left (1/2 - jumpDensity j (k j) (d j)) 0).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => le_max_right _ _)
  · rintro ⟨k,h⟩
    let f (j : ℕ) := 1/2 - jumpDensity j (k j) (d j)
    refine ⟨(Finset.Icc M (M^2)).filter (fun j => 0 < f j),Finset.filter_subset _ _,k,?_⟩
    rw [Finset.sum_filter]
    apply h.trans
    apply Finset.sum_le_sum
    intro j _
    change max (f j) 0 ≤ if 0 < f j then f j else 0
    split
    · exact (max_eq_left (by linarith)).le
    · exact (max_eq_right (by linarith)).le

theorem joint_le_band {M : ℕ} {d : ℕ → ℝ} {G : ℝ} (h : JointSaving M d G) :
    G ≤ bandSaving M d := by
  obtain ⟨k,hk⟩ := (jointSaving_iff_rows M d G).mp h
  exact hk.trans (Finset.sum_le_sum fun j _ => rowSaving_le_best j (k j) (d j))

theorem joint_of_lt_band {M : ℕ} {d : ℕ → ℝ} {G : ℝ} (h : G < bandSaving M d) :
    JointSaving M d G := by
  let F := Finset.Icc M (M^2)
  let δ := (bandSaving M d - G) / ((F.card : ℝ) + 1)
  have hp : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  have hδ : δ * ((F.card : ℝ) + 1) = bandSaving M d - G :=
    div_mul_cancel₀ _ (by positivity)
  choose k hk using fun j => exists_lt_of_lt_ciSup
    (show bestSaving j (d j) - δ < bestSaving j (d j) from sub_lt_self _ hp)
  apply (jointSaving_iff_rows M d G).mpr
  refine ⟨k,?_⟩
  have hs := Finset.sum_le_sum (s := F) fun j _ => (hk j).le
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hs
  change bandSaving M d - F.card * δ ≤ _ at hs
  change G ≤ ∑ j ∈ F, rowSaving j (k j) (d j)
  linarith only [hs,hδ,hp]

/-- No interchange of an infinite progression search with the length
limit. One fixed choice must work for all positive lengths. -/
theorem jointSaving_iff_every_length (M : ℕ) (d : ℕ → ℝ) (G : ℝ) :
    JointSaving M d G ↔ ∃ F : Finset ℕ, F ⊆ Finset.Icc M (M^2) ∧ ∃ k : ℕ → ℕ,
      ∀ n : ℕ, 0 < n → ∃ a : ℕ → ℕ,
        G ≤ ∑ j ∈ F, (1/2 - jumpCount j (k j) (d j) (a j) n / n) := by
  rw [jointSaving_iff_intervals]
  constructor
  · rintro ⟨F,hF,k,h⟩
    refine ⟨F,hF,k,fun n _ => ?_⟩
    choose a ha using fun j => jump_min_attained j (k j) (d j) n
    refine ⟨a,h.trans (Finset.sum_le_sum ?_)⟩
    intro j _
    rw [ha]
    exact sub_le_sub_left (minFreq_le_density (jumpTest_range _ _ _) n) _
  · rintro ⟨F,hF,k,h⟩
    refine ⟨F,hF,k,ge_of_tendsto (interval_saving_limit F d k) ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨a,ha⟩ := h n hn
    exact ha.trans (Finset.sum_le_sum fun j _ => sub_le_sub_left
      (div_le_div_of_nonneg_right (blockMin_le (jumpTest_range j (k j) (d j)) (a j) n)
        (Nat.cast_nonneg n)) _)

/-- Equality at a single band is precisely the attainment issue. -/
theorem jointSaving_at_best (M : ℕ) (d : ℕ → ℝ) :
    JointSaving M d (bandSaving M d) ↔
      ∀ j ∈ Finset.Icc M (M^2), ∃ k, rowSaving j k (d j) = bestSaving j (d j) := by
  rw [jointSaving_iff_rows]
  constructor
  · rintro ⟨k,h⟩ j hj
    refine ⟨k j,le_antisymm (rowSaving_le_best _ _ _) ?_⟩
    by_contra! hlt
    exact (Finset.sum_lt_sum (s := Finset.Icc M (M^2))
      (fun i _ => rowSaving_le_best i (k i) (d i)) ⟨j,hj,hlt⟩).not_ge h
  · intro h
    choose! k hk using h
    exact ⟨k,(Finset.sum_congr rfl fun j hj => (hk j hj).symm).le⟩

/-- Optimize over the first K+1 progressions, with a common cutoff.
The cutoff can depend on the band and approximation tolerance. -/
def cappedBand (M : ℕ) (d : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc M (M^2), (Finset.range (K+1)).sup'
    ⟨0,Finset.mem_range.mpr (by omega)⟩ (fun k => rowSaving j k (d j))

theorem cappedBand_tendsto (M : ℕ) (d : ℕ → ℝ) :
    Tendsto (cappedBand M d) atTop (𝓝 (bandSaving M d)) := by
  unfold cappedBand bandSaving
  apply tendsto_finsetSum
  intro j _
  apply tendsto_order.mpr
  constructor
  · intro p hp
    obtain ⟨k,hk⟩ := exists_lt_of_lt_ciSup hp
    filter_upwards [eventually_ge_atTop k] with K hK
    exact hk.trans_le (Finset.le_sup' (fun k => rowSaving j k (d j))
      (Finset.mem_range.mpr (by omega : k < K+1)))
  · intro p hp
    exact Eventually.of_forall fun K => lt_of_le_of_lt
      (Finset.sup'_le _ _ fun k _ => rowSaving_le_best j k (d j)) hp

private theorem band_equiv (d : ℕ → ℝ) (q : ℝ) :
    (∀ s : ℝ, s < q → ∃ᶠ M : ℕ in atTop, (2*(M:ℝ))^s ≤ bandSaving M d) ↔
    (∀ s : ℝ, s < q → ∃ᶠ M : ℕ in atTop, JointSaving M d ((2*(M:ℝ))^s)) := by
  constructor
  · intro h s hs
    obtain ⟨t,hst,ht⟩ := exists_between hs
    apply ((h t ht).and_eventually (eventually_ge_atTop 1)).mono
    rintro M ⟨hm,hp⟩
    have hp' : (1:ℝ) ≤ M := by exact_mod_cast hp
    exact joint_of_lt_band ((Real.rpow_lt_rpow_of_exponent_lt (by linarith) hst).trans_le hm)
  · intro h s hs
    exact (h s hs).mono fun _ hm => joint_le_band hm

theorem bandSaving_iff_strip {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1 / 2)
    {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 u))
    (hl : ∀ᶠ j : ℕ in atTop, max 0 (u - (1012174 / 10000) / (j : ℝ)) ≤ d j) :
    (∀ s : ℝ, s < 3*(1/2-u)/(3/2-u) →
      ∃ᶠ M : ℕ in atTop, (2*(M:ℝ))^s ≤ bandSaving M d) ↔ maximalDisplacement ≤ u :=
  (band_equiv _ _).trans (jointSaving_iff_strip h₀ hu ht hl)

theorem bandSaving_iff_RH :
    (∀ s : ℝ, s < 1 → ∃ᶠ M : ℕ in atTop,
      (2*(M:ℝ))^s ≤ bandSaving M (fun _ => 0)) ↔ RiemannHypothesis :=
  (band_equiv _ _).trans jointSaving_iff_RH

#print axioms jointSaving_iff_intervals
#print axioms jointSaving_iff_rows
#print axioms joint_of_lt_band
#print axioms jointSaving_iff_every_length
#print axioms jointSaving_at_best
#print axioms cappedBand_tendsto
#print axioms bandSaving_iff_strip
#print axioms bandSaving_iff_RH

end RiemannResearch.Analysis.PrimeRuns
