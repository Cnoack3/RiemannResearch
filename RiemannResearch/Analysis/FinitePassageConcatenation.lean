import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Finite directed passage through two successive blocks

The path decomposition follows the Brownian last-passage convention of
Dauvergne, Ortmann and Virág, *The directed landscape*, arXiv:1812.00309,
Section 3. We use the repository's continuous simplex and keep the full
attained maximum. Adjacent blocks have disjoint row labels. No probabilistic
or scaling hypothesis enters the path identities.
-/
noncomputable section
open Set
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.FiniteStack

variable {n m : ℕ} {a b c : ℝ}

/-- The physical time after each of the first n rows. Values past n are unused. -/
def Schedule (n : ℕ) (a b : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = a ∧ u n = b ∧ ∀ i j, i ≤ j → j ≤ n → u i ≤ u j

def reward (w : ℕ → ℝ → ℝ) (n : ℕ) (u : ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, (w i (u (i+1)) - w i (u i))

def segment (w : ℕ → ℝ → ℝ) (n : ℕ) (a b : ℝ) :=
  passage (fun i : Fin n => w i.val) a b

def afterRows (w : ℕ → ℝ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ := fun i => w (n+i)

private theorem reward_score (w : ℕ → ℝ → ℝ) (u : ℕ → ℝ)
    (s : Fin (n+1) → unitInterval)
    (he : ∀ i : Fin (n+1), cutTime a b (s i) = u i.val) :
    reward w n u = score (fun i : Fin n => w i.val) a b s := by
  unfold reward score
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [he, Fin.val_succ, Fin.val_castSucc]

theorem optimal_schedule (w : ℕ → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (hn : 0 < n) (hab : a ≤ b) :
    ∃ u, Schedule n a b u ∧ segment w n a b = reward w n u := by
  obtain ⟨s,hs,he,_⟩ := exists_max_score hn (fun i : Fin n => w i.val)
    (fun i => hw i.val) a b
  let u := fun i : ℕ => if h : i ≤ n then cutTime a b (s ⟨i,Nat.lt_succ_of_le h⟩) else b
  have hu (i : Fin (n+1)) : cutTime a b (s i) = u i.val := by
    simp only [u, dif_pos (Nat.le_of_lt_succ i.isLt)]
  refine ⟨u, ⟨?_,?_,?_⟩, he.trans (reward_score w u s hu).symm⟩
  · have h := hu 0
    simpa [cutTime,hs.1] using h.symm
  · have h := hu (Fin.last n)
    simpa [cutTime,hs.2.1] using h.symm
  · intro i j hij hj
    let ii : Fin (n+1) := ⟨i,by omega⟩
    let jj : Fin (n+1) := ⟨j,by omega⟩
    change u ii.val ≤ u jj.val
    rw [← hu ii, ← hu jj]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (show (s ii : ℝ) ≤ s jj from hs.2.2 (show ii ≤ jj from hij)) (sub_nonneg.mpr hab))

theorem schedule_le (w : ℕ → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (hn : 0 < n) {u : ℕ → ℝ} (hu : Schedule n a b u) :
    reward w n u ≤ segment w n a b := by
  obtain ⟨t,ht,he,hm⟩ := exists_max_score hn (fun i : Fin n => w i.val)
    (fun i => hw i.val) a b
  have bounds (i : Fin (n+1)) : a ≤ u i.val ∧ u i.val ≤ b := by
    have h := Nat.le_of_lt_succ i.isLt
    exact ⟨hu.1 ▸ hu.2.2 0 i.val (Nat.zero_le _) h, hu.2.1 ▸ hu.2.2 i.val n h le_rfl⟩
  change _ ≤ passage _ _ _
  rw [he]
  by_cases hab : a < b
  · have hd := sub_pos.mpr hab
    let s : Fin (n+1) → unitInterval := fun i =>
      ⟨(u i.val - a) / (b-a), div_nonneg (sub_nonneg.mpr (bounds i).1) hd.le,
        (div_le_one hd).mpr (sub_le_sub (bounds i).2 (le_refl a))⟩
    have hs : s ∈ cuts n := by
      refine ⟨Subtype.ext ?_, Subtype.ext ?_, ?_⟩
      · simp [s,hu.1]
      · simp [s,hu.2.1,hd.ne']
      · intro i j hij
        exact div_le_div_of_nonneg_right
          (sub_le_sub (hu.2.2 _ _ hij (Nat.le_of_lt_succ j.isLt)) (le_refl a)) hd.le
    have he' (i : Fin (n+1)) : cutTime a b (s i) = u i.val := by
      change a + (b-a) * ((u i.val - a)/(b-a)) = _
      field_simp
      <;> ring
    exact (reward_score w u s he').le.trans (hm s hs)
  · have he' (i : Fin (n+1)) : cutTime a b (t i) = u i.val := by
      have hba := le_of_not_gt hab
      have eq := le_antisymm ((bounds i).1.trans (bounds i).2) hba
      unfold cutTime
      rw [← eq, sub_self, zero_mul, add_zero]
      exact le_antisymm (bounds i).1 ((bounds i).2.trans hba)
    exact (reward_score w u t he').le

/-- The cut shared by the two consecutive blocks is counted exactly once. -/
theorem reward_split (w : ℕ → ℝ → ℝ) (n m : ℕ) (u : ℕ → ℝ) :
    reward w (n+m) u = reward w n u + reward (afterRows w n) m (fun i => u (n+i)) := by
  simp only [reward, Finset.sum_range_add, afterRows, Nat.add_assoc]

theorem segment_concat (w : ℕ → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (hn : 0 < n) (hm : 0 < m) (hab : a ≤ b) (hbc : b ≤ c) :
    segment w n a b + segment (afterRows w n) m b c ≤ segment w (n+m) a c := by
  obtain ⟨u,hu,eu⟩ := optimal_schedule w hw hn hab
  obtain ⟨v,hv,ev⟩ := optimal_schedule (afterRows w n) (fun i => hw (n+i)) hm hbc
  let z := fun i => if i ≤ n then u i else v (i-n)
  have left (i) (hi : i ≤ n) : z i = u i := if_pos hi
  have right (i) : z (n+i) = v i := by
    by_cases hi : i = 0
    · subst i
      simp [z, hu.2.1, hv.1]
    · simp [z, show ¬n+i ≤ n by omega]
  have hz : Schedule (n+m) a c z := by
    refine ⟨(left 0 (Nat.zero_le _)).trans hu.1, (right m).trans hv.2.1, ?_⟩
    intro i j hij hj
    by_cases hjn : j ≤ n
    · rw [left i (by omega), left j hjn]
      exact hu.2.2 i j hij hjn
    have ej : z j = v (j-n) := by simpa [Nat.add_sub_of_le (show n ≤ j by omega)] using right (j-n)
    rw [ej]
    by_cases hin : i ≤ n
    · rw [left i hin]
      exact (hu.2.2 i n hin le_rfl).trans
        ((hu.2.1.trans hv.1.symm).le.trans (hv.2.2 0 _ (Nat.zero_le _) (by omega)))
    · have ei : z i = v (i-n) := by simpa [Nat.add_sub_of_le (show n ≤ i by omega)] using right (i-n)
      rw [ei]
      exact hv.2.2 _ _ (by omega) (by omega)
  have hleft : reward w n z = reward w n u := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [left (i+1) h, left i h.le]
  rw [eu,ev]
  apply le_trans _ (schedule_le w hw (by omega) hz)
  rw [reward_split, hleft, show (fun i => z (n+i)) = v from funext right]

/-- Exact attained two-block composition for every continuous stack. -/
theorem segment_composition (w : ℕ → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (hn : 0 < n) (hm : 0 < m) (hac : a ≤ c) :
    IsGreatest ((fun b => segment w n a b + segment (afterRows w n) m b c) '' Icc a c)
      (segment w (n+m) a c) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u,hu,he⟩ := optimal_schedule w hw (show 0 < n+m by omega) hac
    have h₁ : Schedule n a (u n) u :=
      ⟨hu.1,rfl,fun i j hij hj => hu.2.2 i j hij (by omega)⟩
    have h₂ : Schedule m (u n) c (fun i => u (n+i)) :=
      ⟨by simp,hu.2.1,fun i j hij hj => hu.2.2 (n+i) (n+j) (by omega) (by omega)⟩
    have hab : a ≤ u n := hu.1 ▸ hu.2.2 0 n (Nat.zero_le _) (by omega)
    have hbc : u n ≤ c := hu.2.1 ▸ hu.2.2 n _ (by omega) le_rfl
    refine ⟨u n, ⟨hab,hbc⟩, le_antisymm (segment_concat w hw hn hm hab hbc) ?_⟩
    rw [he,reward_split]
    exact add_le_add (schedule_le w hw hn h₁)
      (schedule_le (afterRows w n) (fun i => hw (n+i)) hm h₂)
  · rintro _ ⟨b, hb, rfl⟩
    exact segment_concat w hw hn hm hb.1 hb.2

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.optimal_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimal_schedule
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.schedule_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schedule_le
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.reward_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reward_split
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.segment_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segment_concat
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.FiniteStack.segment_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segment_composition
end RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
