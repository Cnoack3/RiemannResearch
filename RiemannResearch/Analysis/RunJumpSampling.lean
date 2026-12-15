import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Uniform mean absolute convergence for single prime jumps

The fixed-gap result rules out two large errors in any sufficiently
late block of fixed length. Removing the largest error in each block
bounds the sum without equidistribution or a quantitative phase gap.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

private theorem block_estimate {f : ℕ → ℝ} {A K : ℕ} {b C : ℝ}
    (hk : 0 < K) (hb : 0 < b) (hc : 0 ≤ C) (hf : ∀ r, f r ≤ C)
    (hC : C ≤ K * b)
    (hs : ∀ r ≥ A, ∀ h : ℕ, 0 < h → h ≤ K → f r ≤ b ∨ f (r+h) ≤ b)
    (a L : ℕ) :
    ∑ r ∈ Finset.range L, f (a+r) ≤
      ((A+K : ℕ) : ℝ) * C + L * (2*b) := by
  have block (m : ℕ) (hm : A ≤ m) :
      ∑ i ∈ Finset.range K, f (m+i) ≤ K * (2*b) := by
    let S := Finset.range K
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S (fun i => f (m+i))
      ⟨0,Finset.mem_range.mpr hk⟩
    have hi' := Finset.mem_range.mp hi
    have he : ∑ j ∈ S.erase i, f (m+j) ≤ ∑ _j ∈ S, b := by
      refine le_trans (Finset.sum_le_sum (s := S.erase i)
        (g := fun _ => b) ?_) (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) (by intros; exact hb.le))
      intro j hj
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      have hj'' := Finset.mem_range.mp hj'
      have hle : f (m+j) ≤ f (m+i) := hmax j hj'
      rcases lt_or_gt_of_ne hne with h | h
      · have hp := hs (m+j) (by omega) (i-j) (by omega) (by omega)
        rw [show m+j+(i-j) = m+i by omega] at hp
        exact hp.elim id (hle.trans ·)
      · have hp := hs (m+i) (by omega) (j-i) (by omega) (by omega)
        rw [show m+i+(j-i) = m+j by omega] at hp
        exact hp.elim (hle.trans ·) id
    rw [Finset.sum_const, nsmul_eq_mul, show S.card = K from Finset.card_range _] at he
    change ∑ i ∈ S, f (m+i) ≤ _
    rw [← Finset.add_sum_erase _ _ hi]
    linarith only [hf (m+i),he,hC]
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases hl : L < A+K
    · have h : ∑ r ∈ Finset.range L, f (a+r) ≤ ∑ _r ∈ Finset.range L, C :=
        Finset.sum_le_sum fun r _ => hf _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl.le) hc).trans
        (le_add_of_nonneg_right (by positivity)))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ L by omega)
    have h := ih n (by omega)
    rw [Nat.add_comm K n, Finset.sum_range_add, Nat.cast_add n K]
    simp only [← Nat.add_assoc]
    linarith only [h,block (a+n) (by omega)]

def logJumpError (j k r : ℕ) : ℝ :=
  |jumpLog (runIndex (testValuation j k) r) - slopeRate j|

/-- A nonlinear subsequence may be used if every fixed positive lag
recovers the rate from at least one of its two observations. -/
theorem logJumpError_uniform_along {j : ℕ} (hj : 4 ≤ j) (k : ℕ)
    {F : ℕ → ℕ} (hF : Tendsto F atTop atTop)
    (hpairs : ∀ h : ℕ, 0 < h → Tendsto (fun r =>
      max (jumpLog (runIndex (testValuation j k) (F r)))
        (jumpLog (runIndex (testValuation j k) (F (r+h))))) atTop (nhds (slopeRate j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ a : ℕ,
      ∑ r ∈ Finset.range L, logJumpError j k (F (a+r)) < L * ε := by
  let f := fun r => logJumpError j k (F r)
  let v := testValuation j k
  obtain ⟨hv,hs⟩ := testValuation_spec hj k
  let b := ε / 3
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hF.eventually (jumpLog_upper hv hs (lt_add_of_pos_right (slopeRate j) hb)))
  let C := (∑ r ∈ Finset.range M, f r) + (slopeRate j + b)
  have hf₀ (r) : 0 ≤ f r := abs_nonneg _
  have hz : 0 ≤ ∑ r ∈ Finset.range M, f r := Finset.sum_nonneg fun r _ => hf₀ r
  have hR := slopeRate_nonneg j
  have hc : 0 ≤ C := by unfold C; positivity
  have hf (r) : f r ≤ C := by
    rcases lt_or_ge r M with h | h
    · exact (Finset.single_le_sum (f := f) (fun r _ => hf₀ r)
        (Finset.mem_range.mpr h)).trans (le_add_of_nonneg_right (by positivity))
    change |jumpLog (runIndex v (F r)) - slopeRate j| ≤ _
    unfold C
    have hu : jumpLog (runIndex v (F r)) < slopeRate j + b := hM r h
    exact abs_le.mpr ⟨by linarith [jumpLog_nonneg (runIndex v (F r))],by linarith⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (C / b)
  have hk : 0 < K := by
    exact_mod_cast (lt_of_le_of_lt (div_nonneg hc hb.le) hK)
  have hpair : ∀ᶠ r : ℕ in atTop, ∀ h : ↥(Finset.Icc 1 K),
      slopeRate j - b < max (jumpLog (runIndex v (F r))) (jumpLog (runIndex v (F (r+h.val)))) :=
    Filter.eventually_all.mpr fun h => (hpairs h.val
      (show 0 < h.val from (Finset.mem_Icc.mp h.property).1)).eventually_const_lt
        (sub_lt_self _ hb)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hpair.and (eventually_ge_atTop M))
  have hsep (r : ℕ) (hr : A ≤ r) (h : ℕ) (hp : 0 < h) (hq : h ≤ K) :
      f r ≤ b ∨ f (r+h) ≤ b := by
    have good (i : ℕ) (hi : r ≤ i) (hl : slopeRate j - b < jumpLog (runIndex v (F i))) :
        f i ≤ b := by
      have hu : jumpLog (runIndex v (F i)) < slopeRate j + b :=
        hM i ((hA r hr).2.trans hi)
      change |jumpLog (runIndex v (F i)) - slopeRate j| ≤ b
      exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
    exact (lt_max_iff.mp ((hA r hr).1 ⟨h,Finset.mem_Icc.mpr ⟨hp,hq⟩⟩)).imp
      (good r le_rfl) (good (r+h) (by omega))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((((A+K : ℕ) : ℝ) * C) / b))] with L hL
  intro a
  refine (block_estimate hk hb hc hf ((div_lt_iff₀ hb).mp hK).le hsep a L).trans_lt ?_
  have h := (div_lt_iff₀ hb).mp hL
  unfold b at h ⊢
  linarith only [h]

/-- All starts are allowed, including the initial prefix. -/
theorem logJumpError_uniform {j : ℕ} (hj : 4 ≤ j) (hm : ¬ gapMiss j)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ a : ℕ,
      ∑ r ∈ Finset.range L, logJumpError j k (a+r) < L * ε :=
  logJumpError_uniform_along hj k (F := fun r => r) tendsto_id
    (fun _ hh => gapLog_tendsto hj hm k hh) hε

/-- Uniform recovery survives arbitrary deletion at any fixed retained
fraction. Even the retained subset can depend on the observations. -/
theorem selected_logJumpError {j : ℕ} (hj : 4 ≤ j) (hm : ¬ gapMiss j)
    (k : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ a : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range L →
      L * δ ≤ (S.card : ℝ) →
      ∑ r ∈ S, logJumpError j k (a+r) < S.card * ε := by
  filter_upwards [logJumpError_uniform hj hm k (mul_pos hd he)] with L h
  intro a S hs hc
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => show 0 ≤ logJumpError j k (a+i) from abs_nonneg _)) ?_
  exact (h a).trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc he.le)

#print axioms logJumpError_uniform
#print axioms selected_logJumpError
end RiemannResearch.Analysis.PrimeRuns
