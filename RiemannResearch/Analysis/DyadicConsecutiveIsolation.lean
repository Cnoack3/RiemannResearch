import RiemannResearch.Analysis.DyadicNeighborIsolation

/-! # Short consecutive gaps and the signed horizontal estimate

An occurrence is nonisolated inside a closed unfolded box precisely when
it is an endpoint of an internal short consecutive gap. Both labels must
belong to the same dyadic block. Repeated ordinates give zero gaps.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate DyadicPrimeGapZeroMode

/-- Left endpoints of internal consecutive gaps of unfolded length at most r. -/
def shortEdges (T r : ℝ) : Finset ℕ :=
  (ranks T).filter fun i => i+1 ∈ ranks T ∧
    scale T * (cutoffOrdinate (2*T) (i+1) - cutoffOrdinate (2*T) i) ≤ r

def shortGapFraction (T r : ℝ) : ℝ :=
  ((shortEdges T r).card : ℝ) / ((ranks T).card : ℝ)

/-- Occurrence ranks with a second label in their closed box. -/
def nonisolatedRanks (T r : ℝ) := (ranks T).filter fun i => boxRow T r i ≠ 0

private theorem hit_card (T r : ℝ) :
    nonisolatedFraction T r = ((nonisolatedRanks T r).card : ℝ) / ((ranks T).card : ℝ) := by
  unfold nonisolatedFraction boxRowHit nonisolatedRanks
  have e (i : ℕ) : (if boxRow T r i = 0 then (0:ℝ) else 1) =
      (if boxRow T r i ≠ 0 then 1 else 0) := by by_cases h : boxRow T r i = 0 <;> simp [h]
  simp_rw [e]
  rw [← Finset.sum_filter]
  simp

private theorem hit_iff {T r : ℝ} {i : ℕ} (hi : i ∈ ranks T) :
    i ∈ nonisolatedRanks T r ↔ ∃ j ∈ (ranks T).erase i,
      -r ≤ scale T * (cutoffOrdinate (2*T) j - cutoffOrdinate (2*T) i) ∧
      scale T * (cutoffOrdinate (2*T) j - cutoffOrdinate (2*T) i) ≤ r := by
  classical
  simp only [nonisolatedRanks,Finset.mem_filter,hi,true_and]
  constructor
  · intro h
    by_contra hf
    apply h
    apply Finset.sum_eq_zero
    intro j hj
    unfold weight
    rw [if_neg]
    exact fun hc => hf ⟨j,hj,hc⟩
  · rintro ⟨j,hj,hw⟩
    have hh := Finset.single_le_sum (f := fun k => weight T (-r) r i k)
      (fun k _ => show 0 ≤ weight T (-r) r i k by unfold weight; split <;> norm_num) hj
    rw [show weight T (-r) r i j = 1 by simp [weight, hw]] at hh
    change boxRow T r i ≠ 0
    change 1 ≤ boxRow T r i at hh
    linarith

private theorem rank_between {T : ℝ} {i j k : ℕ} (hi : i ∈ ranks T) (hk : k ∈ ranks T)
    (hij : i ≤ j) (hjk : j ≤ k) : j ∈ ranks T :=
  Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1.trans hij, hjk.trans_lt (Finset.mem_Ico.mp hk).2⟩

/-- Exact endpoint cover, with equal heights retained and no gap crossing the
dyadic cutoff included. -/
theorem shortEdges_endpoints {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r) :
    nonisolatedRanks T r = shortEdges T r ∪ (shortEdges T r).image Nat.succ := by
  classical
  let x := fun i => scale T * cutoffOrdinate (2*T) i
  have hm : Monotone x := fun _ _ h =>
    mul_le_mul_of_nonneg_left (cutoffOrdinate_monotone _ h) (scale_pos ht).le
  have gap (i j : ℕ) : scale T * (cutoffOrdinate (2*T) j - cutoffOrdinate (2*T) i) =
      x j - x i := mul_sub _ _ _
  have edge (i : ℕ) : i ∈ shortEdges T r ↔
      i ∈ ranks T ∧ i+1 ∈ ranks T ∧ x (i+1) - x i ≤ r := by simp [shortEdges,gap]
  ext i
  rw [Finset.mem_union]
  constructor
  · intro hh
    have hi := (Finset.mem_filter.mp hh).1
    obtain ⟨j,hj,hg⟩ := (hit_iff hi).mp hh
    obtain ⟨hji,hjr⟩ := Finset.mem_erase.mp hj
    rw [gap] at hg
    rcases lt_or_gt_of_ne hji with h | h
    · right
      let k := i-1
      have hki : k+1 = i := by dsimp [k]; omega
      have hjk : j ≤ k := by dsimp [k]; omega
      apply Finset.mem_image.mpr
      refine ⟨k,(edge k).mpr ⟨rank_between hjr hi hjk (by omega),?_,?_⟩,hki⟩
      · rwa [hki]
      · rw [hki]
        linarith [hm hjk,hg.1]
    · left
      have hij : i+1 ≤ j := h
      exact (edge i).mpr ⟨hi,rank_between hi hjr (by omega) hij,by linarith [hm hij,hg.2]⟩
  · rintro (he | he)
    · obtain ⟨hi,hj,hb⟩ := (edge i).mp he
      apply (hit_iff hi).mpr
      refine ⟨i+1,Finset.mem_erase.mpr ⟨by omega,hj⟩,?_⟩
      rw [gap]
      exact ⟨by linarith [hm (Nat.le_succ i)],hb⟩
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hk,hi,hb⟩ := (edge k).mp hk
      apply (hit_iff hi).mpr
      refine ⟨k,Finset.mem_erase.mpr ⟨by omega,hk⟩,?_⟩
      rw [gap]
      constructor <;> linarith [hm (Nat.le_succ k)]

/-- The two finite fractions differ by at most a factor of two. -/
theorem shortGapFraction_bounds {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r) :
    shortGapFraction T r ≤ nonisolatedFraction T r ∧
      nonisolatedFraction T r ≤ 2 * shortGapFraction T r := by
  rw [hit_card,shortEdges_endpoints ht hr]
  let s := shortEdges T r
  have h₁ : s.card ≤ (s ∪ s.image Nat.succ).card := Finset.card_le_card Finset.subset_union_left
  have h₂ := (Finset.card_union_le s (s.image Nat.succ)).trans
    (Nat.add_le_add_left (Finset.card_image_le : (s.image Nat.succ).card ≤ s.card) _)
  unfold shortGapFraction
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h₁) (Nat.cast_nonneg _)
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have H : ((s ∪ s.image Nat.succ).card : ℝ) ≤ (s.card : ℝ) + s.card := by exact_mod_cast h₂
    simpa only [two_mul] using H

/-- Finite bounds on the signed horizontal and smooth increments in terms of
the fraction of short consecutive gaps. The same bound applies to the raw
cutoff-two interval after subtracting the signed Euler correction. -/
theorem signed_increments_shortGap_bounds {T r : ℝ} (ht : 2 * Real.pi < T)
    (hn : (signedRanks T).Nonempty) (hr : 0 ≤ r) (hR : r ≤ 1) :
    let z := horizontalMean T (-r) r + smoothEdgeMean T (-r) r - 1
    z = truncatedIntervalMean 2 T (-r) r - cutoffTwoTail T (-r) r ∧
    shortGapFraction T r ≤ z ∧ z ^ 2 ≤ 2 * shortGapFraction T r * boxRowSecond T 1 := by
  dsimp only
  have hl : -r ≤ r := by linarith
  have ha := actual_zeroMode_edge_split ht hl hn
  simp only [selfWeight,if_pos (show -r ≤ 0 ∧ 0 ≤ r from ⟨neg_nonpos.mpr hr,hr⟩)] at ha
  rw [← ha]
  have htau := cutoffTwo_edge_split ht hl hn
  simp only [selfWeight,if_pos (show -r ≤ 0 ∧ 0 ≤ r from ⟨neg_nonpos.mpr hr,hr⟩), ← ha] at htau
  have hg := shortGapFraction_bounds ht hr
  have hm : 0 ≤ boxRowSecond T 1 := div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨by linarith only [htau],hg.1.trans (nonisolatedFraction_le_closedBox T r),?_⟩
  exact (closedBox_sq_le_fraction_mul_second T r).trans
    ((mul_le_mul_of_nonneg_left (boxRowSecond_mono T hR) (nonisolatedFraction_nonneg T r)).trans
      (mul_le_mul_of_nonneg_right hg.2 hm))

/-- Under a bounded second row moment, the horizontal estimate is equivalent
to a statement only about consecutive occurrences, tested at fixed radii. -/
theorem horizontal_upper_iff_shortGapFraction {C : ℝ} (hC : 0 < C)
    (hm : ∀ᶠ T : ℝ in atTop, boxRowSecond T 1 ≤ C) :
    (∀ η : ℝ, 0 < η → ∀ J : ℕ, ∃ j ≥ J, ∀ᶠ T : ℝ in atTop,
      horizontalMean T (-((1/2:ℝ)^j)) ((1/2:ℝ)^j) ≤ 1 + η) ↔
    ∀ c : ℝ, 0 < c → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ᶠ T : ℝ in atTop, shortGapFraction T r ≤ c := by
  rw [← sparseVarianceUpper_iff_horizontal,
    sparseVarianceUpper_iff_nonisolatedFraction (R := 1) zero_lt_one hC hm]
  constructor
  · intro H c hc
    obtain ⟨r,hr,hR,he⟩ := H c hc
    refine ⟨r,hr,hR,?_⟩
    filter_upwards [he,eventually_gt_atTop (2*Real.pi)] with T h ht
    exact (shortGapFraction_bounds ht hr.le).1.trans h
  · intro H c hc
    obtain ⟨r,hr,hR,he⟩ := H (c/2) (half_pos hc)
    refine ⟨r,hr,hR,?_⟩
    filter_upwards [he,eventually_gt_atTop (2*Real.pi)] with T h ht
    linarith only [(shortGapFraction_bounds ht hr.le).2,h]

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.shortEdges_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shortEdges_endpoints

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.signed_increments_shortGap_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_increments_shortGap_bounds

end RiemannResearch.Analysis.DyadicGapVarianceDuality
