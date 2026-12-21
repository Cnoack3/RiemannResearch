import RiemannResearch.Analysis.FZWordProfile
import RiemannResearch.Analysis.TentFourierIntegral
import Mathlib.Tactic

/-!
# Central and first translated bands of the comparison profile

The spectral atoms are indexed by ordered nodes. For c ≥ 2 each
row contributes at most one positive unit tent at a given point.
The first side band has exactly N-1 occurrences.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs.WordProfile
open TentFourierIntegral PairProfile FejerFrequencyGrid MarkedFourierTail


private theorem far {c x : ℝ} (hc : 2 ≤ c) (hx : |x| ≤ 1) {i j : ℕ} (hne : i ≠ j) :
    1 ≤ |x+((i : ℝ)-j)*c| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rcases lt_or_gt_of_ne hne with h|h
  · have he : (i : ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    apply le_trans _ (neg_le_abs _)
    linarith only [hu,hc,mul_le_mul_of_nonneg_right he (show 0 ≤ c by linarith)]
  have he : (j : ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
  apply le_trans _ (le_abs_self _)
  linarith only [hl,hc,mul_le_mul_of_nonneg_right he (show 0 ≤ c by linarith)]

theorem notch_le_one {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 2 ≤ c) (x : ℝ) :
    notch N c x ≤ 1 := by
  have h (i : Fin N) : (∑ j : Fin N, tent 1 (x-node c i j)) ≤ 1 := by
    by_cases h : ∃ j : Fin N, |x-node c i j| < 1
    · obtain ⟨j,hj⟩ := h
      rw [Finset.sum_eq_single j]
      · exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
      · intro k _ hk
        apply tent_eq_zero_of_le_abs
        rw [show x-node c i k = (x-node c i j)+(((k : ℕ):ℝ)-(j : ℕ))*c by unfold node; ring]
        exact far hc hj.le (fun he => hk (Fin.ext he))
      simp
    push Not at h
    rw [Finset.sum_eq_zero fun j _ => tent_eq_zero_of_le_abs (h j)]
    exact zero_le_one
  unfold notch average
  rw [div_le_iff₀ (by positivity)]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

theorem low_band {N : ℕ} (hN : 0 < N) {c x : ℝ} (hc : 2 ≤ c) (hx : |x| ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ z, 1 ≤ |z| → f z = 0) :
    average N c (fun a => f (x-a)) = f x := by
  have h (i : Fin N) : (∑ j : Fin N, f (x-node c i j)) = f x := by
    rw [Finset.sum_eq_single i]
    · simp [node]
    · intro j _ hji
      rw [show x-node c i j = x+(((j : ℕ) : ℝ)-(i : ℕ))*c by unfold node; ring]
      exact hf _ (far hc hx (fun he => hji (Fin.ext he)))
    simp
  unfold average
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem side_band (n : ℕ) {c x : ℝ} (hc : 2 ≤ c) (hx : |x| ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ z, 1 ≤ |z| → f z = 0) :
    average (n+1) c (fun a => f (c+x-a)) = (n:ℝ)/(n+1)*f x := by
  have h (i j : Fin (n+1)) (hne : j.val + 1 ≠ i.val) : f (c+x-node c i j) = 0 := by
    rw [show c+x-node c i j = x+(((j.val+1 : ℕ):ℝ)-i.val)*c by unfold node; push_cast; ring]
    exact hf _ (far hc hx hne)
  have hz : (∑ j, f (c+x-node c (0 : Fin (n+1)) j)) = 0 :=
    Finset.sum_eq_zero fun j _ => h 0 j (by simp)
  have hi (i : Fin n) : (∑ j, f (c+x-node c i.succ j)) = f x := by
    rw [Finset.sum_eq_single i.castSucc]
    · rw [show c+x-node c i.succ i.castSucc = x by simp [node]]
    · intro j _ hji
      apply h
      intro he
      exact hji (Fin.ext (Nat.succ.inj he))
    simp
  unfold average
  rw [Fin.sum_univ_succ]
  simp only [hz,hi,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_succ]
  ring

/-- info: 'RiemannResearch.Analysis.AnnularPairs.WordProfile.notch_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms notch_le_one

/-- info: 'RiemannResearch.Analysis.AnnularPairs.WordProfile.low_band' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_band

/-- info: 'RiemannResearch.Analysis.AnnularPairs.WordProfile.side_band' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms side_band

end RiemannResearch.Analysis.AnnularPairs.WordProfile
