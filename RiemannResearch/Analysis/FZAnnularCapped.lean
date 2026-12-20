import RiemannResearch.Analysis.FZAnnularHistogram
import RiemannResearch.Analysis.MicroscopicExponentialRanks
import RiemannResearch.Analysis.MicroscopicRankCover
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.MontgomeryOrdinateIntervalUpper
import RiemannResearch.Analysis.ZeroDPPCollisionLoss
import Mathlib.Tactic

/-!
# Bounded partner counts in the local histogram test

Cap the number of candidate partners for each source occurrence at
2J+1. For mesh at most one, the entire loss is bounded by twice the
collision-inclusive tail at width b+2. MicroscopicExponentialRanks
makes this error exponentially small in J, uniformly over all cuts
and all grid origins and meshes in the stated range.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open MicroscopicRankCover ZeroDPPCollisionLoss

def partnerCount (α T δ s a b : ℝ) (Z : Finset ℝ) (i : ℕ) : ℝ :=
  let k := fun j => cellKey α T δ s Z (cutoffOrdinate T j)
  ∑ j ∈ Finset.range (Ncount 0 T), binHit (Z := Z) δ a b (k i) (k j)

def cappedHistogram (α T δ s a b : ℝ) (Z : Finset ℝ) (J : ℕ) :=
  (∑ i ∈ Finset.range (Ncount 0 T),
    min (2*(J:ℝ)+1) (partnerCount α T δ s a b Z i)) / (T * unfoldingScale T)

theorem histogram_rows (α T δ s a b : ℝ) (Z : Finset ℝ) :
    histogram α T δ s a b Z =
      (∑ i ∈ Finset.range (Ncount 0 T), partnerCount α T δ s a b Z i) /
        (T * unfoldingScale T) := by
  rw [histogram_exact,pairMean_sorted]
  rfl

theorem clipping_exact (α T δ s a b : ℝ) (Z : Finset ℝ) (J : ℕ) :
    histogram α T δ s a b Z - cappedHistogram α T δ s a b Z J =
      (∑ i ∈ Finset.range (Ncount 0 T),
        max 0 (partnerCount α T δ s a b Z i - (2*(J:ℝ)+1))) / (T * unfoldingScale T) := by
  rw [histogram_rows,cappedHistogram,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (2*(J:ℝ)+1) (partnerCount α T δ s a b Z i) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
  · rw [min_eq_right h,sub_self,max_eq_left (sub_nonpos.mpr h)]

private theorem partner_span {T δ a b : ℝ} (ht : 1 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hd₁ : δ ≤ 1) (α s x y : ℝ) (Z : Finset ℝ)
    (h : binHit (Z := Z) δ a b (cellKey α T δ s Z x) (cellKey α T δ s Z y) ≠ 0) :
    y-x ≤ (b+2) / unfoldingScale T ∧ x-y ≤ (b+2) / unfoldingScale T := by
  obtain ⟨hu,hv⟩ := quantized_gap hd α T s x y Z
  unfold binHit at h
  dsimp only at h
  split at h
  · rename_i hx
    obtain ⟨_,hl,hr⟩ := hx
    constructor <;> rw [le_div_iff₀ (scale_pos ht)] <;> linarith
  · exact (h rfl).elim

private theorem row_bound {T δ a b : ℝ} (ht : 1 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hd₁ : δ ≤ 1) (α s : ℝ) (Z : Finset ℝ) (J i : ℕ) :
    let r := Finset.range (Ncount 0 T)
    let x := cutoffOrdinate T
    let f := fun i j : ℕ => if i+J < j ∧ x j - x i ≤ (b+2) / unfoldingScale T then (1:ℝ) else 0
    max 0 (partnerCount α T δ s a b Z i - (2*(J:ℝ)+1)) ≤
      ∑ j ∈ r, (f i j + f j i) := by
  intro r x f
  let p := fun j : ℕ => i-J ≤ j ∧ j ≤ i+J
  let k := fun j => cellKey α T δ s Z (x j)
  let w := fun j => binHit (Z := Z) δ a b (k i) (k j)
  have hf (u v : ℕ) : 0 ≤ f u v := by unfold f; split <;> norm_num
  have hw (j : ℕ) : w j ≤ 1 := by
    unfold w binHit
    dsimp only
    split <;> norm_num
  have hp (j : ℕ) : w j ≤ (if p j then (1:ℝ) else 0) + (f i j + f j i) := by
    split
    · exact (hw j).trans (le_add_of_nonneg_right (add_nonneg (hf _ _) (hf _ _)))
    · rename_i h
      rw [zero_add]
      by_cases hz : w j = 0
      · rw [hz]
        exact add_nonneg (hf _ _) (hf _ _)
      obtain ⟨h₁,h₂⟩ := partner_span ht ha hb hd hd₁ α s (x i) (x j) Z hz
      have hj : i+J < j ∨ j+J < i := by unfold p at h; omega
      rcases hj with hj|hj
      · have he : f i j = 1 := if_pos ⟨hj,h₁⟩
        exact (hw j).trans (he.symm.le.trans (le_add_of_nonneg_right (hf _ _)))
      · have he : f j i = 1 := if_pos ⟨hj,h₂⟩
        exact (hw j).trans (he.symm.le.trans (le_add_of_nonneg_left (hf _ _)))
  have hcard : (r.filter p).card ≤ 2 * J + 1 := by
    have hs : r.filter p ⊆ Finset.Icc (i-J) (i+J) :=
      fun _ hj => Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
    have h := Finset.card_le_card hs
    rw [Nat.card_Icc] at h
    omega
  have hnear : (∑ j ∈ r, if p j then (1:ℝ) else 0) ≤ 2*(J:ℝ)+1 := by
    rw [← Finset.sum_filter]
    simpa using (show ((r.filter p).card : ℝ) ≤ 2*(J:ℝ)+1 from by exact_mod_cast hcard)
  refine max_le (Finset.sum_nonneg fun _ _ => add_nonneg (hf _ _) (hf _ _)) ?_
  have h := Finset.sum_le_sum (s := r) fun j _ => hp j
  rw [Finset.sum_add_distrib] at h
  change (∑ j ∈ r, w j) - _ ≤ _
  linarith only [h,hnear]

theorem clipping_le_rank {T δ a b : ℝ} (ht : 1 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hd₁ : δ ≤ 1) (α s : ℝ) (Z : Finset ℝ) (J : ℕ) :
    0 ≤ histogram α T δ s a b Z - cappedHistogram α T δ s a b Z J ∧
    histogram α T δ s a b Z - cappedHistogram α T δ s a b Z J ≤
      2 * actualRankTail T (b+2) J := by
  rw [clipping_exact]
  have hden := (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) hden, ?_⟩
  let r := Finset.range (Ncount 0 T)
  let x := cutoffOrdinate T
  let f := fun i j : ℕ => if i+J < j ∧ x j - x i ≤ (b+2) / unfoldingScale T then (1:ℝ) else 0
  have hswap : (∑ i ∈ r, ∑ j ∈ r, f j i) = ∑ i ∈ r, ∑ j ∈ r, f i j := Finset.sum_comm
  have h : (∑ i ∈ r, ∑ j ∈ r, (f i j + f j i)) =
      2 * rankTailCount (Ncount 0 T) J x ((b+2) / unfoldingScale T) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hswap,← two_mul]
    rfl
  rw [actualRankTail,show normalizer T = T * unfoldingScale T from mul_div_assoc _ _ _,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hden
  exact (Finset.sum_le_sum fun i _ => row_bound ht ha hb hd hd₁ α s Z J i).trans_eq h

theorem clipping_exponential :
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 0 ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ a : ℝ, 0 ≤ a → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (α s : ℝ) (Z : Finset ℝ) (J : ℕ),
      0 ≤ histogram α T δ s a b Z - cappedHistogram α T δ s a b Z J ∧
      histogram α T δ s a b Z - cappedHistogram α T δ s a b Z J ≤
        C * Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := uniform_rank_exponent
  refine ⟨c,hc,?_⟩
  intro b hb
  obtain ⟨C,hC,hr⟩ := h (b+2) (by linarith)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hr,eventually_gt_atTop (1:ℝ)] with T hT ht
  intro a ha δ hd hd₁ α s Z J
  obtain ⟨hl,hu⟩ := clipping_le_rank ht ha hb hd hd₁ α s Z J
  rw [mul_assoc]
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_left (hT J) (by norm_num))⟩

/-- Only bounded partner counts have to be tested, one fixed cap at
a time. The cuts, origin and mesh may depend on the height and cap. -/
def CappedUpper (α : ℝ) (d : ℝ → ℕ) : Prop :=
  ∀ a b : ℚ, 0 ≤ a → a < b → ∀ J : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, ∃ (Z : Finset ℝ) (δ s : ℝ),
      Z.Nonempty ∧ (↑Z : Set ℝ) ⊆ Icc 0 1 ∧ Z.card ≤ d T ∧ 0 < δ ∧ δ ≤ 1 ∧
      cappedHistogram α T δ s a b Z J ≤ modelBand a b + ε

theorem histogram_of_capped {α : ℝ} {d : ℝ → ℕ} (h : CappedUpper α d) :
    HistogramUpper α d := by
  intro a b h₀ hab ε he
  have ha : (0:ℝ) ≤ a := by exact_mod_cast h₀
  have hb : (0:ℝ) ≤ b := ha.trans (by exact_mod_cast hab.le)
  obtain ⟨c,hc,hf⟩ := clipping_exponential
  obtain ⟨C,_,hu⟩ := hf b hb
  obtain ⟨J,hJ⟩ := ((exp_rank_tendsto hc C).eventually_lt_const (half_pos he)).exists
  filter_upwards [hu,h a b h₀ hab J _ (half_pos he)] with T ht hT
  obtain ⟨Z,δ,s,hn,hz,hcard,hδ,hδ₁,hcap⟩ := hT
  refine ⟨Z,δ,s,hn,hz,hcard,hδ,?_⟩
  have herr := (ht a ha δ hδ hδ₁ α s Z J).2
  linarith only [herr,hJ,hcap]

theorem positiveGapPCC_of_capped (hRH : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {d : ℝ → ℕ} (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    (h : CappedUpper α d) : PositiveGapPCC :=
  positiveGapPCC_of_histogram hRH ha hd (histogram_of_capped h)

theorem capped_iff_histogram (hRH : RiemannHypothesis) {α : ℝ} (hα : 0 < α)
    {d : ℝ → ℕ} (hd : Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0))
    (hd₁ : ∀ᶠ T in atTop, 1 ≤ d T) :
    CappedUpper α d ↔ HistogramUpper α d := by
  refine ⟨histogram_of_capped,?_⟩
  intro h a b h₀ hab J ε he
  have ha : (0:ℝ) ≤ a := by exact_mod_cast h₀
  have hb : (a:ℝ) < b := by exact_mod_cast hab
  obtain ⟨δ,hδ,hδ',hu⟩ := histogram_uniform (full_upper_of_histogram hRH hα hd h)
    ha hb (show 0 < min ε 1 by positivity)
  have hδ₁ : δ ≤ 1 := by linarith [min_le_right ε (1:ℝ)]
  filter_upwards [hu,hd₁,eventually_gt_atTop (1:ℝ)] with T hT ht ht'
  refine ⟨{0},δ,0,Finset.singleton_nonempty _,by simp,by simpa using ht,hδ,hδ₁,?_⟩
  have hlo := (clipping_le_rank ht' ha (ha.trans hb.le) hδ hδ₁ α 0 {0} J).1
  exact (sub_nonneg.mp hlo).trans ((hT α 0 {0}).trans (add_le_add le_rfl (min_le_left _ _)))

/-- info: 'RiemannResearch.Analysis.AnnularPairs.clipping_exponential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clipping_exponential

/-- info: 'RiemannResearch.Analysis.AnnularPairs.positiveGapPCC_of_capped' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_of_capped

/-- info: 'RiemannResearch.Analysis.AnnularPairs.capped_iff_histogram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capped_iff_histogram

end RiemannResearch.Analysis.AnnularPairs
