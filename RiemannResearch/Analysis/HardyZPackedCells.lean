import RiemannResearch.Analysis.HardyZPairPacking
import RiemannResearch.Analysis.HardyZTraceTransfer
import RiemannResearch.Analysis.HardyZClusterTrace
import RiemannResearch.RH.WeilExplicitFormula.ZeroSide.RankTraceMult

/-!
# From disjoint pairs of singleton clusters to third-derivative hits

The quantitative mesh application is conditional on the indicated cluster
data and disk tests. The arithmetic count and the iterated resolution result
in HardyZPackedScore and HardyZPackedDetector do not use these hypotheses.
-/
noncomputable section
open Matrix Finset RHLinalg Zeta23.ZeroSide.RankTraceMult
namespace RiemannResearch.Analysis.CriticalSignDetector

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  {J : ι → Type*} [∀ i, Fintype (J i)]

/-- Conditional research reduction. Open for the uniform application in Lean
are the assignment of zeta rows to clusters, the scatter and index budgets,
the disk tests outside the exceptional set and the assembly of these data. -/
theorem packed_cells (x : ℕ → ℝ) (m : ℕ) (hx : ∀ i < m, x i < x (i + 1))
    (μ : ι → n → ℂ) (e : Sigma J → n → ℂ)
    (he : ∀ i a, ∑ j : J i, e ⟨i, j⟩ a = 0)
    (hm : ∀ i, 1 ≤ Fintype.card (J i))
    (hs : ∀ i, Fintype.card (J i) = 1 → xsq μ i ≤ 1)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) {b : ℕ} (hb : posIndex hQ ≤ b)
    {N : ℝ} (hN : (∑ i, (Fintype.card (J i) : ℝ)) + 2 * b ≤ N)
    (s : Finset ℕ) (hg : s ⊆ Finset.range m)
    (hc : ∀ i ∈ s, diskCell (x i) (x (i + 1))) {U : ℝ}
    (hu : (∑ i, if Fintype.card (J i) = 1 then (1 : ℝ) else 0) ≤ (s.card : ℝ) + U)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ^2 ≤ 1) {M : ℕ}
    (hp : ∀ a : Finset ι, (∀ i ∈ a, Fintype.card (J i) = 1) → M < a.card →
      ∃ i ∈ a, ∃ j ∈ a, i ≠ j ∧ rotationBound δ (μ i) (μ j)) :
    4 * rtrace (Pmat (fun _ => 1) (clusterRows μ e) + Q) -
      frobSq (Pmat (fun _ => 1) (clusterRows μ e) + Q) - 2 * N -
      4 * (∑ j, xsq e j) - δ^2 * M ≤ (1 - δ^2) * ((rawHits x m : ℝ) + U) := by
  classical
  let S := (univ : Finset ι).filter (fun i => Fintype.card (J i) = 1)
  let f : ι ↪ ι ⊕ Sigma J := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let C := fun i => 2 * (Fintype.card (J i) : ℝ) +
    (if Fintype.card (J i) = 1 then 1 else 0)
  let B := Sum.elim C (fun j => 4 * xsq e j)
  have hB (k : ι ⊕ Sigma J) : kc 2 (clusterWeight J k * xsq (Sum.elim μ e) k) ≤ B k := by
    cases k with
    | inl i => exact center_charge _ (hm i) (xsq μ i) (hs i)
    | inr j =>
      change kc 2 (1 * xsq e j) ≤ 4 * xsq e j
      rw [one_mul]
      exact residual_charge _
  have hS : ∀ k ∈ S.map f, clusterWeight J k = 1 ∧ B k = 3 := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    have hi' := (mem_filter.mp hi).2
    change (Fintype.card (J i) : ℝ) = 1 ∧ C i = 3
    norm_num [C,hi']
  have hpair : ∀ a ⊆ S.map f, M < a.card →
      ∃ i ∈ a, ∃ j ∈ a, i ≠ j ∧ rotationBound δ (Sum.elim μ e i) (Sum.elim μ e j) := by
    intro a ha hM
    let t := S.filter (fun i => f i ∈ a)
    have hh : t.map f = a := by
      ext k
      constructor
      · intro hk
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
        exact (mem_filter.mp hi).2
      · intro hk
        obtain ⟨i,hi,rfl⟩ := mem_map.mp (ha hk)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hk⟩,rfl⟩
    rw [← hh,card_map] at hM
    obtain ⟨i,hi,j,hj,hij,hr⟩ :=
      hp t (fun k hk => (mem_filter.mp (mem_filter.mp hk).1).2) hM
    exact ⟨f i,(mem_filter.mp hi).2,f j,(mem_filter.mp hj).2,
      fun h => hij (f.injective h),hr⟩
  have H := packed_frame hd (S.map f) (clusterWeight J) (Sum.elim μ e) B
    clusterWeight_nonneg hB hS hpair hQ hb
  rw [card_map,Fintype.sum_sum_type] at H
  have hSC : (S.card : ℝ) =
      ∑ i, if Fintype.card (J i) = 1 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [S]
  rw [hSC] at H
  simp only [B,C,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,← Finset.mul_sum] at H
  rw [cluster_Pmat μ e he]
  have hk := hu.trans (add_le_add (disk_count x m hx s hg hc) (le_refl U))
  linarith only [H,hN,mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hd')]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_cells

end RiemannResearch.Analysis.CriticalSignDetector
