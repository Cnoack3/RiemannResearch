/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimePassageCellSensitivity
import RiemannResearch.Analysis.PrimeCubicRowTransfer

/-! # From KMT at the mesh points to an interpolated row

The physical clock is [-1,2]. The mesh error and the error between a Brownian
row and its linear interpolant are recorded separately. The finite walk row
is affine on each cell, including both endpoints.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.Cells

def meshTime (m r : ℕ) : ℝ := -1 + (r:ℝ)/(m:ℝ)
def meshPoint (m r : ℕ) (u : ℝ) : ℝ := -1 + ((r:ℝ)+u)/(m:ℝ)
def blend (u a b : ℝ) : ℝ := (1-u)*a + u*b

theorem meshPoint_zero (m r : ℕ) : meshPoint m r 0 = meshTime m r := by
  simp only [meshPoint,meshTime,add_zero]
theorem meshPoint_one (m r : ℕ) : meshPoint m r 1 = meshTime m (r+1) := by
  simp only [meshPoint,meshTime,Nat.cast_add,Nat.cast_one]

/-- Every physical time belongs to a closed mesh cell. The rightmost endpoint
uses the last cell with interpolation coefficient one. -/
theorem exists_meshPoint {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 2) :
    ∃ r : Fin (3*m), ∃ u ∈ Icc (0:ℝ) 1, t = meshPoint m r u := by
  let x := (m:ℝ)*(t+1)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hx : 0 ≤ x := mul_nonneg hm0.le (by linarith [ht.1])
  have hx3 : x ≤ (3*m : ℕ) := by
    push_cast
    dsimp [x]
    nlinarith only [mul_nonneg hm0.le (sub_nonneg.mpr ht.2)]
  by_cases he : x = (3*m : ℕ)
  · have hr : 3*m-1 < 3*m := by omega
    let r : Fin (3*m) := ⟨3*m-1,hr⟩
    refine ⟨r,1,⟨zero_le_one,le_rfl⟩,?_⟩
    have hnext : (r:ℕ)+1 = 3*m := by dsimp [r]; omega
    rw [meshPoint_one,meshTime,hnext,← he]
    dsimp [x]
    field_simp [hm0.ne'] <;> ring
  · have hlt := lt_of_le_of_ne hx3 he
    let r : Fin (3*m) := ⟨⌊x⌋₊,Nat.floor_lt hx |>.mpr hlt⟩
    have hlo : (r:ℝ) ≤ x := Nat.floor_le hx
    have hhi : x < (r:ℝ)+1 := Nat.lt_floor_add_one x
    refine ⟨r,x-r,⟨sub_nonneg.mpr hlo,by linarith⟩,?_⟩
    change t = -1+((r:ℝ)+(x-r))/(m:ℝ)
    rw [show (r:ℝ)+(x-r)=x by ring]
    dsimp [x]
    field_simp [hm0.ne'] <;> ring

theorem overlap_meshPoint {m : ℕ} (hm : 0 < m) (k r : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    overlap m k (meshPoint m r u) = if k < r then 1 else if k = r then u else 0 := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : (m:ℝ)*(meshPoint m r u + 1) = (r:ℝ)+u := by
    dsimp [meshPoint]
    field_simp [hm0] <;> ring
  rw [overlap,h]
  by_cases hkr : k < r
  · have hk : (k:ℝ)+1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hkr)
    simp [hkr,min_eq_left (show 1 ≤ (r:ℝ)+u-k by linarith [hu.1]),max_eq_right zero_le_one]
  · by_cases he : k=r
    · subst k
      rw [if_neg (lt_irrefl _),if_pos rfl,show (r:ℝ)+u-r=u by ring,
        min_eq_right hu.2,max_eq_right hu.1]
    · have hk : (r:ℝ)+1 ≤ k := by
        exact_mod_cast (show r+1 ≤ k by omega)
      have hv : (r:ℝ)+u-k ≤ 0 := by linarith [hu.2]
      simp [hkr,he,min_eq_right (hv.trans zero_le_one),max_eq_left hv]

/-- Exact affine formula for any finite collection of rewards. -/
theorem row_meshPoint {n m : ℕ} (hm : 0 < m) (X : Fin n → ℕ → ℝ) (i : Fin n)
    (r : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    row m X i (meshPoint m r u) = blend u (row m X i (meshTime m r)) (row m X i (meshTime m (r+1))) := by
  have ha (k : ℕ) : overlap m k (meshPoint m r u) =
      blend u (overlap m k (meshTime m r)) (overlap m k (meshTime m (r+1))) := by
    rw [← meshPoint_zero m r,← meshPoint_one m r,overlap_meshPoint hm k r hu,
      overlap_meshPoint hm k r ⟨le_rfl,zero_le_one⟩,overlap_meshPoint hm k r ⟨zero_le_one,le_rfl⟩]
    split_ifs <;> simp [blend] <;> ring
  unfold row blend
  simp_rw [ha,blend,mul_add]
  rw [Finset.sum_add_distrib]
  have hsum (c : ℝ) (time : ℝ) :
      (∑ k ∈ Finset.range (3*m), X i k * (c*overlap m k time)) =
      c*(∑ k ∈ Finset.range (3*m), X i k*overlap m k time) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum,hsum]
  ring

/-- The exact error separates the two endpoint discrepancies and the bridge.
The sign is retained before taking its absolute value. -/
theorem blend_error_identity (u x₀ x₁ y₀ y₁ y : ℝ) :
    blend u x₀ x₁ - y =
      (1-u)*(x₀-y₀) + u*(x₁-y₁) + (blend u y₀ y₁-y) := by unfold blend; ring

theorem blend_error_le {u x₀ x₁ y₀ y₁ y A B : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (h₀ : |x₀-y₀| ≤ A) (h₁ : |x₁-y₁| ≤ A) (hB : |blend u y₀ y₁-y| ≤ B) :
    |blend u x₀ x₁-y| ≤ A+B := by
  rw [blend_error_identity]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hB
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2),abs_of_nonneg hu.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left h₁ hu.1)).trans_eq (by ring)

/-- Uniform error on the physical clock, from a mesh-point comparison and
the displacement of the reference row from each linear bridge. -/
theorem interpolated_row_error {n m : ℕ} (hm : 0 < m) (X : Fin n → ℕ → ℝ) (i : Fin n)
    (v : ℝ → ℝ) {A B : ℝ}
    (hmesh : ∀ k : ℕ, k ≤ 3*m → |row m X i (meshTime m k)-v (meshTime m k)| ≤ A)
    (hbridge : ∀ r : Fin (3*m), ∀ u ∈ Icc (0:ℝ) 1,
      |blend u (v (meshTime m r)) (v (meshTime m (r+1 : ℕ)))-v (meshPoint m r u)| ≤ B)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 2) : |row m X i t-v t| ≤ A+B := by
  obtain ⟨r,u,hu,rfl⟩ := exists_meshPoint hm ht
  rw [row_meshPoint hm X i r hu]
  exact blend_error_le hu (hmesh r r.isLt.le) (hmesh (r+1) (Nat.succ_le_of_lt r.isLt))
    (hbridge r u hu)

end RiemannResearch.Analysis.PrimePhasePassage.Cells
