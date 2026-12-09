import RiemannResearch.Analysis.PrimePassageMeshInterpolation
import Mathlib.Tactic.FinCases

/-! # Two-row passage is the maximum over the m+1 actual mesh ticks

The statement holds for every reward array and every positive mesh. The
cubic two-row prime array therefore has exactly nine candidate switches.
-/
noncomputable section
open Set
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.Cells

def twoScore (w : Fin 2 → ℝ → ℝ) (t : ℝ) : ℝ :=
  w 0 t - w 0 0 + (w 1 1 - w 1 t)

private theorem score_at_switch (w : Fin 2 → ℝ → ℝ) {s : Fin 3 → unitInterval}
    (hs : s ∈ cuts 2) : score w 0 1 s = twoScore w (s 1) := by
  rw [score, Fin.sum_univ_two]
  change w 0 (cutTime 0 1 (s 1)) - w 0 (cutTime 0 1 (s 0)) +
    (w 1 (cutTime 0 1 (s (Fin.last 2))) - w 1 (cutTime 0 1 (s 1))) = _
  rw [hs.1,hs.2.1]
  simp [twoScore,cutTime]

private def singleSwitch (u : unitInterval) (i : Fin 3) : unitInterval :=
  if i = 0 then 0 else if i = 1 then u else 1

private theorem switch_mem (u : unitInterval) : singleSwitch u ∈ cuts 2 := by
  refine ⟨by simp [singleSwitch],by norm_num [singleSwitch,Fin.last],?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [singleSwitch] <;>
    first | exact u.property.1 | exact u.property.2 | exact bot_le | exact le_top | omega

private theorem unit_cell {m : ℕ} (hm : 0 < m) (t : unitInterval) :
    ∃ k : Fin m, ∃ u ∈ Icc (0:ℝ) 1, (t:ℝ) = meshPoint m (m+k.val) u := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  by_cases he : (t:ℝ) = 1
  · let k : Fin m := ⟨m-1,by omega⟩
    refine ⟨k,1,⟨zero_le_one,le_rfl⟩,?_⟩
    have hk : k.val+1 = m := by dsimp [k]; omega
    rw [he,meshPoint_one,meshTime,show m+k.val+1=m+m by omega,Nat.cast_add]
    field_simp [mp.ne']
    ring
  · let x : ℝ := m*(t:ℝ)
    have hx : 0 ≤ x := mul_nonneg mp.le t.property.1
    have hx' : x < m := by
      simpa [x] using (mul_lt_mul_of_pos_left (lt_of_le_of_ne t.property.2 he) mp)
    let k : Fin m := ⟨⌊x⌋₊,(Nat.floor_lt hx).mpr hx'⟩
    have lo : (k:ℝ) ≤ x := Nat.floor_le hx
    have hi : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
    refine ⟨k,x-k,⟨sub_nonneg.mpr lo,by linarith⟩,?_⟩
    unfold meshPoint
    push_cast
    dsimp [x]
    field_simp [mp.ne']
    ring

/-- Every legal switch is dominated by a legal grid switch. -/
theorem two_row_mesh_max {m : ℕ} (hm : 0 < m) (X : Fin 2 → ℕ → ℝ) :
    IsGreatest (Set.range (fun k : Fin (m+1) => twoScore (row m X) ((k:ℝ)/m)))
      (passage (row m X) 0 1) := by
  let w := row m X
  let G (j : ℕ) := twoScore w ((j:ℝ)/m)
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨s,hs,hp,hmx⟩ := exists_max_score (n:=2) (by decide) w (continuous_row m X) 0 1
  have upper (j : Fin (m+1)) : G j ≤ passage w 0 1 := by
    have hj : (j:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    let u : unitInterval := ⟨(j:ℝ)/m,div_nonneg (Nat.cast_nonneg _) mp.le,
      (div_le_one mp).2 hj⟩
    have h := hmx (singleSwitch u) (switch_mem u)
    rw [score_at_switch w (switch_mem u), ← hp] at h
    have h1 : singleSwitch u 1 = u := by norm_num [singleSwitch]
    rwa [h1] at h
  refine ⟨?_,?_⟩
  · obtain ⟨k,u,hu,ht⟩ := unit_cell hm (s 1)
    have tick (j : ℕ) : meshTime m (m+j) = (j:ℝ)/m := by
      rw [meshTime,Nat.cast_add]
      field_simp [mp.ne']
      ring
    have ha (i : Fin 2) : w i (s 1) = blend u (w i ((k:ℝ)/m)) (w i (((k.val+1:ℕ):ℝ)/m)) := by
      rw [ht]
      change row m X i (meshPoint m (m+k.val) u) = _
      rw [row_meshPoint hm X i _ hu, Nat.add_assoc, tick, tick]
    have hb : passage w 0 1 = blend u (G k.val) (G (k.val+1)) := by
      rw [hp,score_at_switch w hs]
      dsimp only [twoScore,G]
      rw [ha,ha]
      unfold blend; ring
    let i : Fin (m+1) := ⟨k.val,by omega⟩
    let j : Fin (m+1) := ⟨k.val+1,by omega⟩
    rcases le_total (G k.val) (G (k.val+1)) with h|h
    · refine ⟨j,le_antisymm (upper j) ?_⟩
      rw [hb]; change (1-u)*G k.val+u*G (k.val+1) ≤ G (k.val+1)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr h)]
    · refine ⟨i,le_antisymm (upper i) ?_⟩
      rw [hb]; change (1-u)*G k.val+u*G (k.val+1) ≤ G k.val
      nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr h)]
  · rintro x ⟨j,rfl⟩
    exact upper j

/-- Nine candidates for the concrete decreasing-order, 48-prime construction. -/
theorem prime_two_nine_switches (γ : ℝ) :
    let w := fun j : Fin 2 => primeRow 8 γ (RowOrder.decreasing.index j)
    IsGreatest (Set.range (fun k : Fin 9 => twoScore w ((k:ℝ)/8))) (passage w 0 1) :=
  two_row_mesh_max (m:=8) (by decide) (fun j r => primeStep 8 (RowOrder.decreasing.index j) r γ)

end RiemannResearch.Analysis.PrimePhasePassage.Cells
