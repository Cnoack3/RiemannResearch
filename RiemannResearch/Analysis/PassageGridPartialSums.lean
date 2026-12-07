/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BrownianNormalMeshLaw

/-! # Partial sums, Brownian interpolation, and centering of the grid field -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.Cells
open BrownianFiniteCrossing

def extendRow {q : ℕ} (x : Fin q → ℝ) (r : ℕ) : ℝ := if h : r<q then x ⟨r,h⟩ else 0

def «prefix» {q : ℕ} (x : Fin q → ℝ) (k : ℕ) : ℝ := ∑ r ∈ Finset.range k, extendRow x r

theorem row_at_mesh {n m : ℕ} (hm : 0<m) (a : ScalarMesh n m) (i : Fin n) {k : ℕ} (hk : k≤3*m) :
    scalarWalk a i (meshTime m k) = «prefix» (fun r => a (i,r)) k / Real.sqrt m := by
  change (∑ r ∈ Finset.range (3*m), readMesh a i r * overlap m r (meshTime m k))/Real.sqrt m = _
  congr 1
  have hz (r : ℕ) : readMesh a i r * overlap m r (meshTime m k) =
      if r<k then extendRow (fun j => a (i,j)) r else 0 := by
    rw [← meshPoint_zero m k,overlap_meshPoint hm r k ⟨le_rfl,zero_le_one⟩]
    by_cases h : r<k <;> simp [h,readMesh,extendRow]
  simp_rw [hz]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range (3*m)).filter (fun r => r<k) = Finset.range k := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp (fun h => h.trans_le hk)
  rw [hfilter,«prefix»]

/-- The normal grid read from a physical Brownian row interpolates its
centered values exactly at every mesh endpoint. -/
theorem normalizedCell_prefix {Ω : Type*} {m : ℕ} (v : Ω → C(ℝ,ℝ)) (ω : Ω)
    {k : ℕ} (hk : k≤3*m) :
    «prefix» (fun r => normalizedCell (m:=m) v r ω) k =
      Real.sqrt m*(v ω (meshTime m k)-v ω (meshTime m 0)) := by
  induction k with
  | zero => simp [«prefix»]
  | succ k ih =>
    have hk' : k<3*m := Nat.lt_of_succ_le hk
    rw [«prefix»,Finset.sum_range_succ]
    change «prefix» _ k+extendRow _ k = _
    rw [ih hk'.le]
    simp only [extendRow,dif_pos hk',normalizedCell]
    ring

def centerRows {n : ℕ} (v : RowCoupling.Rows n) : RowCoupling.Rows n :=
  fun i => ⟨fun t => v i t-v i (-1),(v i).continuous.sub continuous_const⟩

theorem field_centerRows (K : Set (ℝ × ℝ)) {n : ℕ} (v : RowCoupling.Rows n) :
    RowCoupling.field K (centerRows v) = RowCoupling.field K v := by
  have he (a b : ℝ) : score (fun i t => centerRows v i t) a b = score (fun i t => v i t) a b := by
    funext s
    unfold score
    simp only [centerRows,ContinuousMap.coe_mk,sub_sub_sub_cancel_right]
  ext z
  unfold RowCoupling.field passage
  simp only [ContinuousMap.coe_mk,he]
  rfl

/-- A pair of polygonal rows carries its partial-sum error from the mesh
endpoints through every intermediate time. -/
theorem scalar_pair_clock_error {n m : ℕ} (hm : 0<m) (a b : ScalarMesh n m) (i : Fin n) {E : ℝ}
    (hp : ∀ k : ℕ, k≤3*m →
      |«prefix» (fun r => a (i,r)) k - «prefix» (fun r => b (i,r)) k| ≤ E)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 2) :
    |scalarWalk a i t-scalarWalk b i t| ≤ E/Real.sqrt m := by
  have hh := interpolated_row_error hm (readMesh a) i (scalarWalk b i) (A:=E/Real.sqrt m) (B:=0)
  simp only [add_zero] at hh
  apply hh _ _ ht
  · intro k hk
    change |scalarWalk a i (meshTime m k)-scalarWalk b i (meshTime m k)| ≤ _
    rw [row_at_mesh hm _ _ hk,row_at_mesh hm _ _ hk,← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (hp k hk) (Real.sqrt_nonneg _)
  · intro r u hu
    change |blend u (row m (readMesh b) i (meshTime m r)) (row m (readMesh b) i (meshTime m ((r:ℕ)+1))) -
      row m (readMesh b) i (meshPoint m r u)| ≤ 0
    rw [row_meshPoint hm _ i r hu,sub_self,abs_zero]

/-- The remaining interpolation error for the Gaussian grid read from the
Brownian rows is their physical bridge error. Rowwise starting constants cancel. -/
theorem normal_grid_clock_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (hm : 0<m) (v : Ω → RowCoupling.Rows n)
    (hv : ∀ i : Fin n, IsBrownianReal (fun (t : ℝ≥0) ω => v ω i ((t:ℝ)-1)-v ω i (-1)) μ) :
    ∀ᵐ ω ∂μ, ∀ i t, t ∈ Icc (-1:ℝ) 2 →
      |scalarWalk (fun c : Fin n × Fin (3*m) => normalizedCell (fun z => v z c.1) c.2 ω) i t -
        centerRows (v ω) i t| ≤ physicalBridgeError m (fun z => v z i) ω := by
  have hb := ae_all_iff.mpr (fun i => physicalBridgeError_dominates hm (fun z => v z i) (hv i))
  have hs : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  filter_upwards [hb] with ω hbridge i t ht
  let a : ScalarMesh n m := fun c => normalizedCell (fun z => v z c.1) c.2 ω
  have he (k : ℕ) (hk : k≤3*m) : scalarWalk a i (meshTime m k) = centerRows (v ω) i (meshTime m k) := by
    rw [row_at_mesh hm a i hk]
    change «prefix» (fun r => normalizedCell (fun z => v z i) r ω) k/Real.sqrt m = _
    rw [normalizedCell_prefix _ ω hk]
    simp [centerRows,meshTime,hs.ne']
  apply (interpolated_row_error hm (readMesh a) i (centerRows (v ω) i) (A:=0) (B:=physicalBridgeError m _ ω)
    (fun k hk => by change |scalarWalk a i (meshTime m k)-_|≤0; rw [he k hk,sub_self,abs_zero]) ?_ ht).trans_eq (zero_add _)
  intro r u hu
  have hd : blend u (centerRows (v ω) i (meshTime m r)) (centerRows (v ω) i (meshTime m ((r:ℕ)+1))) -
      centerRows (v ω) i (meshPoint m r u) =
      blend u (v ω i (meshTime m r)) (v ω i (meshTime m ((r:ℕ)+1))) - v ω i (meshPoint m r u) := by
    dsimp [centerRows,blend]
    ring
  rw [hd]
  exact hbridge i r u hu

end RiemannResearch.Analysis.PrimePhasePassage.Cells
