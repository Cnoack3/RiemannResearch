import RiemannResearch.Analysis.FZTwistBlocks
import Mathlib.Tactic

/-!
# Compressing the prescribed frequencies by positivity

Use a rectangle of M rows and (2r+1)M columns. Each row contains
all retained modes. Each square block is bounded above by the central
block, and the discarded harmonics cost O(1) per row in total.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem split_twist_rectangle (α S : ℝ) (X : ℕ) (v : ℝ) (M K : ℕ) (d : ℤ) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (K*M),
      (twistTerm α S X v (d + j - i)).re) =
    ∑ k ∈ Finset.range K, twistBlock α S X v M (d + (k:ℤ)*M) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_succ]
    simp_rw [Finset.sum_range_add]
    rw [Finset.sum_add_distrib, ih]
    rw [add_right_inj, twistBlock]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    rw [← add_assoc]

theorem trace_le_superset {α S B : ℝ} {X : ℕ}
    (hsum : Summable (fun n => ‖criticalTwist α S X n‖))
    (hB : ∑' n, ‖criticalTwist α S X n‖ ≤ retainedCost α S X + B)
    (v : ℝ) (E : Finset ℤ) (he : lowModes (twistRate α) S ⊆ E) :
    (twistTrace α S X v).re - B ≤ ∑ n ∈ E, (twistTerm α S X v n).re := by
  let L := lowModes (twistRate α) S
  have h := (hsum.sum_le_tsum E (fun n _ => norm_nonneg _)).trans hB
  rw [← Finset.sum_sdiff he] at h
  unfold retainedCost at h
  have hl : -(∑ n ∈ E \ L, ‖criticalTwist α S X n‖) ≤
      ∑ n ∈ E \ L, (twistTerm α S X v n).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← twistTerm_norm _ _ _ v]
    exact (abs_le.mp (Complex.abs_re_le_norm _)).1
  rw [← Finset.sum_sdiff he, twistTrace, Complex.re_sum]
  unfold L at hl
  linarith

theorem trace_rectangle_row {α S B : ℝ} {X : ℕ}
    (hsum : Summable (fun n => ‖criticalTwist α S X n‖))
    (hB : ∑' n, ‖criticalTwist α S X n‖ ≤ retainedCost α S X + B)
    (v : ℝ) (r M : ℕ) (h : ⌈10 * Real.log S / twistRate α⌉ ≤ (r : ℤ) * M)
    (i : ℕ) (hi : i ∈ Finset.range M) :
    (twistTrace α S X v).re - B ≤ ∑ j ∈ Finset.range ((2*r+1)*M),
      (twistTerm α S X v (-((r:ℤ)*M) + j - i)).re := by
  let g : ℕ → ℤ := fun j => -((r:ℤ)*M) + j - i
  let E := Finset.range ((2*r+1)*M)
  have hinj : Set.InjOn g E := by
    intro a _ b _ he
    unfold g at he
    omega
  have hsub : lowModes (twistRate α) S ⊆ E.image g := by
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
    have hi' := Finset.mem_range.mp hi
    have hj : 0 ≤ n+(r:ℤ)*M+i := by omega
    refine Finset.mem_image.mpr ⟨(n+(r:ℤ)*M+i).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      rw [show (2*r+1)*M = 2*(r*M)+M by ring]
      rw [← Nat.cast_mul] at h hj ⊢
      omega
    · unfold g
      rw [Int.toNat_of_nonneg hj]
      ring
  have hu := trace_le_superset hsum hB v _ hsub
  rw [Finset.sum_image hinj] at hu
  exact hu


/-- The additive constant is independent of both M and r. -/
theorem trace_compression {α : ℝ} (ha : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S : ℝ} {X : ℕ}, 2 ≤ S → 1 < X → (X : ℝ)^2 ≤ S →
      ∀ (v : ℝ) (r M : ℕ), ⌈10 * Real.log S / twistRate α⌉ ≤ (r : ℤ) * M →
        (M : ℝ) * ((twistTrace α S X v).re - B) ≤ (2*(r:ℝ)+1) * twistBlock α S X v M 0 := by
  obtain ⟨B,hb,hB⟩ := criticalTwist_cut ha
  obtain ⟨_,_,hd⟩ := gaussian_taper_mean
  refine ⟨B,hb,?_⟩
  intro S X hs hx hX v r M hh
  have hx' : (1 : ℝ) < X := by exact_mod_cast hx
  obtain ⟨hsum,ht⟩ := hB (show 1 ≤ S by linarith) hx (by nlinarith : (X : ℝ) ≤ S)
  have hi := (hd ha hs hx hX).1
  have h := Finset.sum_le_sum (trace_rectangle_row hsum ht v r M hh)
  rw [split_twist_rectangle, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  refine h.trans ?_
  have hu := Finset.sum_le_sum (s := Finset.range (2*r+1)) (fun k _ =>
    twistBlock_le hi v M (-((r:ℤ)*M) + (k : ℤ)*M))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] using hu

#print axioms trace_compression


end RiemannResearch.Analysis.FZInterval
