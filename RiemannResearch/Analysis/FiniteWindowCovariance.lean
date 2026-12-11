import RiemannResearch.Analysis.FiniteWindowEnergy
import RiemannResearch.Analysis.ShortIntervalVariance
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact zero-extended covariance expansion

The fiber definition of windowSum is identified with the ordinary discrete
convolution. Expanding the square and counting overlaps gives the triangular
lag formula with the full N-d endpoint. No relation H <= N is required.
-/

open scoped BigOperators
namespace RiemannResearch.Analysis.FiniteWindowEnergy

noncomputable def zeroExtend {N : ℕ} (a : Fin N → ℝ) (z : ℤ) : ℝ :=
  ∑ i : Fin N, if (i.val : ℤ) = z then a i else 0

theorem pairIndex_eq_iff {N H : ℕ}
    (i : Fin N) (j : Fin H) (k : Fin (N + H - 1)) :
    pairIndex (i,j) = k ↔
      (i.val : ℤ) = (k.val : ℤ) - (j.val : ℤ) := by
  rw [Fin.ext_iff]
  change i.val + j.val = k.val ↔ _
  omega

theorem windowSum_eq_zeroExtend {N : ℕ} (a : Fin N → ℝ)
    (H : ℕ) (k : Fin (N + H - 1)) :
    windowSum a H k =
      ∑ j : Fin H, zeroExtend a ((k.val : ℤ) - (j.val : ℤ)) := by
  classical
  unfold windowSum
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [pairIndex_eq_iff, zeroExtend]

theorem zeroExtend_at_fin {N : ℕ} (a : Fin N → ℝ) (i : Fin N) :
    zeroExtend a (i.val : ℤ) = a i := by
  classical
  have heq (j : Fin N) :
      (j.val : ℤ) = (i.val : ℤ) ↔ j = i := by
    constructor
    · intro h
      apply Fin.ext
      omega
    · rintro rfl
      rfl
  simp [zeroExtend, heq]

theorem zeroExtend_outside {N : ℕ} (a : Fin N → ℝ) (z : ℤ)
    (hz : z < 0 ∨ (N : ℤ) ≤ z) : zeroExtend a z = 0 := by
  classical
  unfold zeroExtend
  apply Finset.sum_eq_zero
  intro i hi
  have hne : (i.val : ℤ) ≠ z := by
    have hil := i.isLt
    rcases hz with hz | hz <;> omega
  simp only [hne, if_false]

theorem windowSum_eq_range {N : ℕ} (a : Fin N → ℝ)
    (H : ℕ) (k : Fin (N + H - 1)) :
    windowSum a H k =
      ∑ j ∈ Finset.range H, zeroExtend a ((k.val : ℤ) - (j : ℤ)) := by
  rw [windowSum_eq_zeroExtend]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => zeroExtend a ((k.val : ℤ) - (j : ℤ))) H

theorem windowEnergy_eq_range {N : ℕ} (a : Fin N → ℝ) (H : ℕ) :
    windowEnergy a H =
      ∑ k ∈ Finset.range (N + H - 1),
        (∑ j ∈ Finset.range H, zeroExtend a ((k : ℤ) - (j : ℤ)))^2 := by
  unfold windowEnergy
  simp_rw [windowSum_eq_range]
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ =>
      (∑ j ∈ Finset.range H, zeroExtend a ((k : ℤ) - (j : ℤ)))^2)
    (N + H - 1)

theorem sum_zeroExtend_mul {N H : ℕ} (a : Fin N → ℝ) (j l : Fin H) :
    (∑ k : Fin (N + H - 1),
      zeroExtend a ((k.val : ℤ) - (j.val : ℤ)) *
      zeroExtend a ((k.val : ℤ) - (l.val : ℤ))) =
    ∑ i : Fin N,
      zeroExtend a ((i.val : ℤ) + (l.val : ℤ) - (j.val : ℤ)) * a i := by
  classical
  have he (k : Fin (N + H - 1)) :
      zeroExtend a ((k.val : ℤ) - (l.val : ℤ)) =
        ∑ i : Fin N, if pairIndex (i,l) = k then a i else 0 := by
    simp only [zeroExtend, pairIndex_eq_iff]
  calc
    _ = ∑ k : Fin (N + H - 1), ∑ i : Fin N,
        if pairIndex (i,l) = k then
          zeroExtend a ((k.val : ℤ) - (j.val : ℤ)) * a i else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [he k, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp
    _ = ∑ i : Fin N, ∑ k : Fin (N + H - 1),
        if pairIndex (i,l) = k then
          zeroExtend a ((k.val : ℤ) - (j.val : ℤ)) * a i else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single (pairIndex (i, l))]
      · rw [if_pos rfl]
        change zeroExtend a (((i.val + l.val : ℕ) : ℤ) - (j.val : ℤ)) * a i = _
        rw [Nat.cast_add]
      · intro k hk hkne
        rw [if_neg (Ne.symm hkne)]
      · simp

theorem windowEnergy_triangle {N : ℕ} (a : Fin N → ℝ) (H : ℕ) :
    windowEnergy a H =
      (H : ℝ) * (∑ i : Fin N, (a i)^2) +
      2 * ∑ h ∈ Finset.range H,
        ((H - (h+1) : ℕ) : ℝ) *
          (∑ i : Fin N, zeroExtend a ((i.val : ℤ) + (h : ℤ) + 1) * a i) := by
  classical
  have hdiag (j : Fin H) :
      (∑ k : Fin (N + H - 1),
        (zeroExtend a ((k.val : ℤ) - (j.val : ℤ)))^2) =
      ∑ i : Fin N, (a i)^2 := by
    simpa only [pow_two, add_sub_cancel_right, zeroExtend_at_fin] using
      (sum_zeroExtend_mul a j j)
  have hcross (h j : ℕ) (hj : j < H - (h+1)) :
      (∑ k : Fin (N + H - 1),
        zeroExtend a ((k.val : ℤ) - (j : ℤ)) *
        zeroExtend a ((k.val : ℤ) - ((j+h+1 : ℕ) : ℤ))) =
      ∑ i : Fin N,
        zeroExtend a ((i.val : ℤ) + (h : ℤ) + 1) * a i := by
    have hjH : j < H := by omega
    have hlH : j+h+1 < H := by omega
    have hc := sum_zeroExtend_mul a
      (⟨j,hjH⟩ : Fin H) (⟨j+h+1,hlH⟩ : Fin H)
    have harg (i : Fin N) :
        (i.val : ℤ) + ((j+h+1 : ℕ) : ℤ) - (j : ℤ) =
          (i.val : ℤ) + (h : ℤ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    dsimp only at hc
    simpa only [harg] using hc
  unfold windowEnergy
  simp_rw [windowSum_eq_range,
    RiemannResearch.Analysis.ShortIntervalVariance.square_sum_range,
    RiemannResearch.Analysis.ShortIntervalVariance.triangle_by_gap]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    calc
      _ = ∑ j ∈ Finset.range H, ∑ i : Fin N, (a i)^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hdiag (⟨j, Finset.mem_range.mp hj⟩ : Fin H)
      _ = _ := by simp [nsmul_eq_mul]
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.sum_comm]
    calc
      _ = ∑ j ∈ Finset.range (H-(h+1)), ∑ i : Fin N,
          zeroExtend a ((i.val : ℤ) + (h : ℤ) + 1) * a i := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hcross h j (Finset.mem_range.mp hj)
      _ = _ := by simp [nsmul_eq_mul]

end RiemannResearch.Analysis.FiniteWindowEnergy
