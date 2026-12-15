import RiemannResearch.Analysis.ParetoGapObstruction
import RiemannResearch.Analysis.ParetoGapPairing
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full singleton pairing needs only the same cubic gap input

Source: §§2 and 4 of Christian Noack's reflected Landau rows note,
15 December 2026. A positive internal spacing is charged once to the
global prefix, independently of how ties were sorted. The elementary
inequality u² ≤ u + u³ avoids a second analytic assumption.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.ParetoComparison
open ActualZeroOrdinate ParetoGap

theorem rank_exists {U : ℝ} {z : ℂ} (hz : z ∈ cutoff U) :
    ∃ k : ℕ, k < Ncount 0 U ∧ cutoffOrdinate U k = z.im := by
  have hm : z.im ∈ chronologicalList U := mem_chronologicalList.mpr
    ⟨⟨⟨z,hz⟩,⟨0,multiplicity_pos hz⟩⟩,rfl⟩
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hm
  exact ⟨k.val, by rw [← chronologicalList_length]; exact k.isLt,
    (cutoffOrdinate_eq_get k.isLt).trans hk⟩

/-- Start at any index at or below the first height. When two positive
spacings meet at a tie, the cut between them may use any intervening copy. -/
theorem squares_suffix {U : ℝ} (x : ℂ) (l : List ℂ) (p : ℕ)
    (hp : cutoffOrdinate U p ≤ x.im) (ho : ordered (x :: l))
    (ha : ∀ z ∈ l, z ∈ cutoff U)
    (hm : ∀ z ∈ cutoff U, x.im < z.im → z ∈ l) :
    squares (x :: l) ≤ ∑ i ∈ Finset.Ico p (Ncount 0 U), cutoffGap U i ^ 2 := by
  classical
  induction l generalizing x p with
  | nil =>
    rw [squares]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  | cons y l ih =>
    obtain ⟨hxy,hy⟩ := List.pairwise_cons.mp ho
    have hle := hxy y (by simp)
    change x.im ≤ y.im at hle
    have ha' : ∀ z ∈ l, z ∈ cutoff U := fun z hz => ha z (List.mem_cons_of_mem _ hz)
    have hm' : ∀ z ∈ cutoff U, y.im < z.im → z ∈ l := by
      intro z hz hz'
      exact (List.mem_cons.mp (hm z hz (hle.trans_lt hz'))).resolve_left
        (fun he => (ne_of_gt hz') (congrArg Complex.im he))
    rcases hle.eq_or_lt with h | h
    · rw [squares, h, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
      exact ih y p (hp.trans h.le) hy ha' hm'
    obtain ⟨j,hj,he⟩ := rank_exists (ha y (by simp))
    have hex : ∃ i, x.im < cutoffOrdinate U i := ⟨j, by rwa [he]⟩
    let k := Nat.find hex
    have hk : x.im < cutoffOrdinate U k := Nat.find_spec hex
    have hkj : k ≤ j := Nat.find_min' hex (by rwa [he])
    have hpk : p < k :=
      lt_of_not_ge fun e => (not_lt.mpr ((cutoffOrdinate_monotone U e).trans hp)) hk
    have hprev : cutoffOrdinate U (k - 1) ≤ x.im :=
      le_of_not_gt (Nat.find_min hex (show k - 1 < k by omega))
    have hk' : cutoffOrdinate U k ≤ y.im := (cutoffOrdinate_monotone U hkj).trans_eq he
    have hnext : y.im ≤ cutoffOrdinate U k := by
      obtain ⟨c,hc⟩ := mem_chronologicalList.mp (cutoffOrdinate_mem (hkj.trans_lt hj))
      change c.1.1.im = cutoffOrdinate U k at hc
      have hmz := hm c.1.1 c.1.2 (hk.trans_eq hc.symm)
      rw [← hc]
      rcases List.mem_cons.mp hmz with heq | hz
      · rw [heq]
      · exact (List.pairwise_cons.mp hy).1 _ hz
    have he' : (y.im - x.im) ^ 2 ≤ cutoffGap U (k - 1) ^ 2 := by
      unfold cutoffGap
      rw [show k - 1 + 1 = k by omega]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hle) (sub_le_sub hnext hprev) _
    rw [squares]
    apply (add_le_add he' (ih y k hk' hy ha' hm')).trans
    rw [← Finset.sum_insert (f := fun i => cutoffGap U i ^ 2)
      (show k - 1 ∉ Finset.Ico k (Ncount 0 U) by simp only [Finset.mem_Ico]; omega)]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => sq_nonneg _)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_Ico] at hi ⊢
    omega

theorem sample_squares (T : ℝ) :
    squares (sample T) ≤ ∑ i ∈ Finset.range (Ncount 0 (2 * T)), cutoffGap (2 * T) i ^ 2 := by
  have ho := sample_ordered T
  have hm := sample_mem T
  cases hs : sample T with
  | nil => rw [squares]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  | cons x l =>
    rw [hs] at hm ho
    obtain ⟨hx,ht⟩ := (hm x).mp (by simp)
    obtain ⟨j,_,he⟩ := rank_exists hx
    rw [← Nat.Ico_zero_eq_range]
    apply squares_suffix x l _ ((cutoffOrdinate_monotone _ (Nat.zero_le j)).trans_eq he) ho
    · exact fun z hz => ((hm z).mp (List.mem_cons_of_mem _ hz)).1
    intro z hz hz'
    exact (List.mem_cons.mp ((hm z).mpr ⟨hz,ht.trans hz'⟩)).resolve_left
      (fun heq => (ne_of_gt hz') (congrArg Complex.im heq))

theorem square_prefix {U : ℝ} (hu : 0 ≤ U) :
    Real.log U * (∑ i ∈ Finset.range (Ncount 0 U), cutoffGap U i ^ 2) ≤
      U + Real.log U ^ 2 * (∑ i ∈ Finset.range (Ncount 0 U), cutoffGap U i ^ 3) := by
  have h0 : 0 ≤ cutoffOrdinate U 0 := by
    rcases lt_or_ge 0 (Ncount 0 U) with h | h
    · exact (cutoffOrdinate_bounds h).1.le
    rwa [cutoffOrdinate_of_count_le h]
  have hsum : (∑ i ∈ Finset.range (Ncount 0 U), cutoffGap U i) ≤ U := by
    rw [sum_cutoffGap]; exact sub_le_self _ h0
  apply le_trans _ (add_le_add hsum le_rfl)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := cutoffGap_nonneg U i
  nlinarith only [h, mul_nonneg h (sq_nonneg (Real.log U * cutoffGap U i - 1 / 2))]

theorem sample_second_of_third (hf : FujiiThird) :
    ∃ K : ℝ, ∀ᶠ T : ℝ in atTop, squares (raw (levels T)) ≤ K * T / Real.log T := by
  obtain ⟨C,_,hc⟩ := hf
  have h₂ : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b / 2)).mono fun T h => by linarith
  refine ⟨2 * (1 + C), ?_⟩
  filter_upwards [h₂.eventually hc, eventually_gt_atTop (1 : ℝ)] with T h ht
  have ht' : 0 < T := by linarith
  rw [raw_levels, le_div_iff₀ (Real.log_pos ht), mul_comm]
  apply le_trans _ ((square_prefix (U := 2 * T) (by positivity)).trans
    ((add_le_add (le_refl (2 * T)) h).trans_eq (by ring)))
  exact mul_le_mul (Real.log_le_log ht' (by linarith)) (sample_squares T)
    (by
      have hp := cost_nonneg (levels T)
      rw [← raw_levels]
      exact hp.trans (cost_le _))
    (Real.log_nonneg (by linarith))

theorem uncut_bounds (hf : FujiiThird) :
    ∃ K : ℝ, ∀ᶠ T : ℝ in atTop,
      Real.sqrt (∑' n, rowTerm (levels T) n) / T ≤ Real.sqrt fourth / 4 * K / Real.log T ∧
      ∀ (f g h : ℝ → ℝ), (∀ t, HasDerivAt f (g t) t) → (∀ t, HasDerivAt g (h t) t) →
        ∀ M, (∀ t, |h t| ≤ M) → ∀ center : ℝ,
        |(total (fun z => f z.im) (paired (levels T)) - (paired (levels T)).length * center) / T -
          (total (fun z => f z.im) (sample T) - (sample T).length * center) / T| ≤
            M / 4 * K / Real.log T := by
  obtain ⟨K,hK⟩ := sample_second_of_third hf
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_gt_atTop (1 : ℝ)] with T h ht
  refine ⟨signed_bound ht h, ?_⟩
  intro f g k hf hg M hM c
  simpa only [raw_levels] using smooth_signed_bound f g k hf hg hM ht h c

end RiemannResearch.Analysis.ParetoComparison
