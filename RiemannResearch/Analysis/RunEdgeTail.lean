import RiemannResearch.Analysis.RunEdgeSum
import RiemannResearch.Analysis.RunEdgeOrbitDensity
import RiemannResearch.Analysis.RunRiseOrbit
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.RunTrough
import RiemannResearch.Analysis.RunCubeTest
import RiemannResearch.Analysis.RunCubeSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A strict geometric threshold for the full stream of prime rises

With m possible exceptional valuations, discard the m largest weights.
A single observable valuation from a different slope covers a sufficiently
late remainder of the geometric series. This keeps the endpoint strict
using only finite sums and no interchange of limits.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

private def probeVal (j i : ℕ) := runIndex (j - 4) i - 1

private theorem probe_succ (j i : ℕ) :
    probeVal j i + 1 = runIndex (j - 4) i := Nat.sub_add_cancel (runIndex_pos _ _)

private theorem probe_mono (j : ℕ) : StrictMono (probeVal j) := by
  intro i k hik
  have h : runIndex (j - 4) i < runIndex (j - 4) k :=
    Nat.mul_lt_mul_of_pos_left (by omega : 2 * i + 1 < 2 * k + 1) (by positivity)
  rw [← probe_succ,← probe_succ] at h
  omega

private theorem probe_spec {j : ℕ} (hj : 5 ≤ j) (i : ℕ) :
    0 < probeVal j i ∧ 4 + (probeVal j i + 1).factorization 2 = j := by
  have hs : 4 + (probeVal j i + 1).factorization 2 = j := by
    rw [probe_succ,runIndex_factorization]
    omega
  refine ⟨?_,hs⟩
  by_contra! h
  rw [show probeVal j i = 0 by omega] at hs
  norm_num at hs
  omega

/-- For q = 2^(2^(j−4)), the sum of the weights from position m onward
is q^(-(2m + 1))/(1 - q^(-2)). The index m counts discarded valuations. -/
def edgeTail (j m : ℕ) : ℝ :=
  edgeProbe j (m + 1) / (1 - 1 / (2:ℝ)^(2^(j - 4) * 2 : ℕ))

private theorem tail_den (j : ℕ) :
    (1:ℝ)/2 ≤ 1 - 1 / (2:ℝ)^(2^(j - 4) * 2 : ℕ) := by
  have hn : 1 ≤ (2:ℕ)^(j - 4) * 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hp : (2:ℝ) ≤ 2^(2^(j - 4) * 2 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hp]

theorem edgeTail_pos (j m : ℕ) : 0 < edgeTail j m := by
  unfold edgeTail edgeProbe
  exact div_pos (by positivity) (lt_of_lt_of_le (by norm_num) (tail_den j))

theorem edgeTail_step (j m : ℕ) :
    edgeTail j m = edgeWeight (runIndex (j - 4) m - 1) + edgeTail j (m + 1) := by
  let D := (2:ℝ)^(2^(j - 4) * 2 : ℕ)
  have hd : 0 < 1 - 1 / D := lt_of_lt_of_le (by norm_num) (tail_den j)
  have hr : runIndex (j - 4) (m + 1) = runIndex (j - 4) m + 2^(j - 4) * 2 := by
    unfold runIndex
    ring
  have hw : edgeWeight (runIndex (j - 4) m - 1) = 1 / (2:ℝ)^runIndex (j - 4) m := by
    rw [edgeWeight,Nat.sub_add_cancel (runIndex_pos _ _)]
  rw [hw]
  simp only [edgeTail,edgeProbe,Nat.add_sub_cancel,hr,pow_add]
  change (1 / (2:ℝ)^runIndex (j - 4) m) / (1 - 1/D) =
    1 / (2:ℝ)^runIndex (j - 4) m +
    (1 / ((2:ℝ)^runIndex (j - 4) m * D)) / (1 - 1/D)
  have hD : 0 < D := by unfold D; positivity
  rw [div_eq_iff hd.ne',add_mul,div_mul_cancel₀ _ hd.ne']
  field_simp
  ring

private theorem tail_le_weight {j m v : ℕ} (hv : v + 2 ≤ runIndex (j - 4) m) :
    edgeTail j m ≤ edgeWeight v := by
  have hd := tail_den j
  rw [edgeTail,edgeProbe,Nat.add_sub_cancel,edgeWeight,div_le_iff₀
    (lt_of_lt_of_le (by norm_num) hd)]
  calc
    _ ≤ 1 / (2:ℝ)^(v + 2) := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hv)
    _ = 1 / (2:ℝ)^(v + 1) * (1/2) := by
      rw [pow_succ (2:ℝ) (v + 1)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

private theorem tail_sum (j m N : ℕ) :
    (∑ i ∈ Finset.range N, edgeWeight (probeVal j (m + i))) + edgeTail j (m + N) =
      edgeTail j m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,add_assoc]
    change (∑ i ∈ Finset.range N, edgeWeight (probeVal j (m + i))) +
      (edgeWeight (runIndex (j - 4) (m + N) - 1) + edgeTail j (m + N + 1)) = _
    rw [← edgeTail_step,ih]

private theorem extra_slope_weight {j : ℕ} (hj : 4 ≤ j) {b : ℝ}
    (hb : 0 ≤ b) (hp : b < slopeRate j) :
    ∃ v : ℕ, 4 + (v + 1).factorization 2 ≠ j ∧ 0 < v ∧
      ∃ c : ℝ, b < c ∧ SparseMisses v c := by
  have hd := hp.trans_le (slopeRate_le_displacement hj)
  obtain ⟨k,hk,hp'⟩ := ((eventually_gt_atTop j).and
    (slopeRate_tendsto.eventually_const_lt hd)).exists
  have hk' : 4 ≤ k := by omega
  obtain ⟨B,_,hu⟩ := subcritical_uniform_all_slopes hk' (hb.trans_lt hp')
  obtain ⟨v,hs,hv,hn⟩ := ((frequent_slope k hk').and_eventually
    ((eventually_gt_atTop 0).and (eventually_gt_atTop (B.sup id)))).exists
  obtain ⟨c,hc,ht⟩ := exists_between hp'
  exact ⟨v,by omega,hv,c,hc,sparseMisses_of_uniform
    (hu v (fun h => hn.not_ge (Finset.le_sup (f := id) h)) hv hs c (hb.trans hc.le) ht)⟩

/-- A ceiling along arbitrarily long intervals must strictly exceed
the geometric tail after discarding m exceptional valuations. -/
theorem EdgeUpper.tail_lt {C b ρ : ℝ} (h : EdgeUpper C b ρ) (hb : 0 ≤ b)
    {j m : ℕ} (hj : 5 ≤ j) (hp : b < slopeRate j)
    {B : Finset ℕ} (hB : B.card ≤ m)
    (hu : ∀ v ∉ B, 0 < v → 4 + (v + 1).factorization 2 = j →
      ∃ c : ℝ, b < c ∧ SparseMisses v c) :
    edgeTail j m < ρ := by
  classical
  have hj' : 4 ≤ j := by omega
  by_contra! hlo
  have hsub : (Finset.range m).image (probeVal j) ⊆ B := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have him := (probe_mono j) (Finset.mem_range.mp hi)
    have he : probeVal j i + 2 ≤ runIndex (j - 4) m := by
      rw [← probe_succ]
      omega
    obtain ⟨hpos,hs⟩ := probe_spec hj i
    by_contra hn
    obtain ⟨c,hc,hm⟩ := hu _ hn hpos hs
    exact h.excludes hb hpos (hlo.trans (tail_le_weight he)) hc hm
  have heq : (Finset.range m).image (probeVal j) = B := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ (probe_mono j).injective,Finset.card_range]
    exact hB
  obtain ⟨v,hout,hv,hobs⟩ := extra_slope_weight hj' hb hp
  let N := v + 2
  let f := fun i => probeVal j (m + i)
  have hf : Function.Injective f := fun _ _ he =>
    Nat.add_left_cancel ((probe_mono j).injective he)
  let S := (Finset.range N).image f
  have hvS : v ∉ S := by
    intro hh
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
    apply hout
    rw [← hi]
    exact (probe_spec hj (m + i)).2
  have ht := h.sum_lt hb hj' hp (S := insert v S) (by
    intro u hh
    rcases Finset.mem_insert.mp hh with rfl|hs
    · exact ⟨hv,hobs⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hpos,hslope⟩ := probe_spec hj (m + i)
    refine ⟨hpos,hu _ ?_ hpos hslope⟩
    rw [← heq]
    intro hi
    obtain ⟨k,hk,hki⟩ := Finset.mem_image.mp hi
    have hk' : k = m + i := (probe_mono j).injective hki
    have := Finset.mem_range.mp hk
    omega)
  rw [Finset.sum_insert hvS] at ht
  unfold S at ht
  rw [Finset.sum_image hf.injOn] at ht
  have hrem : edgeTail j (m + N) ≤ edgeWeight v := by
    apply tail_le_weight
    exact le_trans (by unfold N; omega) (runIndex_lower (j - 4) (m + N))
  unfold f at ht
  apply ht.not_ge
  refine hlo.trans ?_
  rw [← tail_sum j m N,add_comm]
  exact add_le_add hrem le_rfl

/-- M bounds the signed leader count. The geometric ceiling includes
all periods from q^(2M−1) onward and may be attained with equality. -/
theorem EdgeUpper.tail_rate_le {j M : ℕ} (hj : 5 ≤ j)
    {C b : ℝ} (hb : 0 ≤ b) (h : EdgeUpper C b (edgeTail j (M - 1)))
    (hm : (signedLeaders j).card ≤ M) : slopeRate j ≤ b := by
  by_contra! hp
  obtain ⟨B,hB,hu⟩ := subcritical_uniform_all_slopes (by omega : 4 ≤ j) (hb.trans_lt hp)
  obtain ⟨c,hc,ht⟩ := exists_between hp
  apply (lt_irrefl (edgeTail j (M - 1)))
  refine h.tail_lt hb hj hp (B := B) (by omega) ?_
  intro v hn hv hs
  exact ⟨c,hc,sparseMisses_of_uniform (hu v hn hv hs c (hb.trans hc.le) ht)⟩

/-- In the unequal pair case only one valuation can be exceptional. -/
theorem EdgeUpper.unequal_tail_rate_le {j : ℕ} (hj : 5 ≤ j)
    {C b : ℝ} (hb : 0 ≤ b) (h : EdgeUpper C b (edgeTail j 1))
    {z w : ℂ} (hne : z ≠ w) (hl : leaders j (slopeRate j) = {z,w})
    (hm : zeroMult z ≠ zeroMult w) : slopeRate j ≤ b := by
  by_contra! hp
  obtain ⟨e,he⟩ := unequal_except_one (by omega : 4 ≤ j)
    (fun _ hz => rate_le_slopeRate hz) hne hl hm
  obtain ⟨c,hc,ht⟩ := exists_between hp
  apply (lt_irrefl (edgeTail j 1))
  refine h.tail_lt hb hj hp (B := {e}) (by simp) ?_
  intro v hn hv hs
  exact ⟨c,hc,(he v (fun heq => hn (Finset.mem_singleton.mpr heq)) hv hs c
    (hb.trans hc.le) ht).1⟩

theorem edge_tail_cofinal_iff_RH {C : ℝ} (hC : 0 < C) :
    (∃ᶠ j : ℕ in atTop, EdgeUpper C 0 (edgeTail j (cubeBudget j - 1))) ↔
      RiemannHypothesis := by
  constructor
  · intro hs
    apply maximalDisplacement_eq_zero_iff_RH.mp
    refine le_antisymm (le_of_not_gt fun hd => ?_) maximalDisplacement_nonneg
    obtain ⟨j,h,hj,hp⟩ := (hs.and_eventually ((eventually_ge_atTop 5).and
      (slopeRate_tendsto.eventually_const_lt hd))).exists
    apply hp.not_ge
    refine h.tail_rate_le (M := cubeBudget j) hj le_rfl ?_
    have ht := leading_test_budget (by omega : 4 ≤ j) (slopeRate_nonneg j)
    rw [signedLeaders_card,cubeBudget]
    omega
  · intro hr
    apply Eventually.frequently
    filter_upwards with j
    intro N
    obtain ⟨a,L,_,hn,hh⟩ := (edgeRise_sparse_iff_RH hC).mpr hr
      _ (edgeTail_pos j (cubeBudget j - 1)) 0 N
    exact ⟨a,L,hn.le,hh.le⟩

#print axioms edgeTail_pos
#print axioms edgeTail_step
#print axioms EdgeUpper.tail_lt
#print axioms EdgeUpper.tail_rate_le
#print axioms EdgeUpper.unequal_tail_rate_le
#print axioms edge_tail_cofinal_iff_RH
end RiemannResearch.Analysis.PrimeRuns
