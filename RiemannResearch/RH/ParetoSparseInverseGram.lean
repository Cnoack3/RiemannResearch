import RiemannResearch.RH.ParetoSparseGramPositivity
import RiemannResearch.RH.ParetoCompositeTowerRank
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Instances.Matrix

/-! # Block limit and inverse bound for one sparse enlargement
The constant and the threshold depend on the old period. The matrix norm is
the operator norm on Euclidean space. No uniformity in the old period is used.
-/
noncomputable section
open Filter Set Matrix
open scoped Topology BigOperators Matrix.Norms.L2Operator
namespace RiemannResearch.RH.Pareto.SparseComposite
open RiemannResearch.Analysis.FiniteHilbertGram

abbrev OldIdx (H : ℕ) := QCRTScreenedCoordinates.Old H
abbrev NewIdx (H : ℕ) := ↥H.divisors
abbrev Idx (H : ℕ) := OldIdx H ⊕ NewIdx H

def conductor (H p : ℕ) : Idx H → ℕ := Sum.elim Subtype.val (fun j => p*j.val)
def scale (H p : ℕ) : Idx H → ℝ := Sum.elim (fun _ => 1) (fun _ => Real.sqrt (p:ℝ))
def columns (H p : ℕ) (i : Idx H) : ThresholdHilbert :=
  scale H p i • actualPrimeGenerator (conductor H p i)
def rescaledGram (H p : ℕ) := gramMatrix (columns H p)
def blockLimit (H : ℕ) : Matrix (Idx H) (Idx H) ℝ :=
  Matrix.fromBlocks (gramMatrix (fun i : OldIdx H => actualPrimeGenerator i.val))
    0 0 (continuumGram (fun j : NewIdx H => j.val))

theorem blockLimit_det_pos (H : ℕ) : 0 < (blockLimit H).det := by
  rw [blockLimit,Matrix.det_fromBlocks_zero₂₁]
  exact mul_pos (gramMatrix_det_pos (physical_independent _
    (QCRTScreenedCoordinates.old_gt_one H) Subtype.val_injective))
    (continuumGram_posDef (fun j : NewIdx H => j.val)
      (fun j => Nat.pos_of_mem_divisors j.property) Subtype.val_injective).det_pos

theorem rescaledGram_tendsto (H : ℕ) :
    Tendsto (rescaledGram H) atTop (𝓝 (blockLimit H)) := by
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simpa [rescaledGram,gramMatrix,columns,conductor,scale,blockLimit] using
        (tendsto_const_nhds (x := inner ℝ (actualPrimeGenerator i.val) (actualPrimeGenerator j.val)) :
          Tendsto (fun _ : ℕ => _) atTop _)
    | inr j =>
      simpa [rescaledGram,gramMatrix,columns,conductor,scale,blockLimit] using
        cross_gram_tendsto i.val j.val (Nat.pos_of_mem_divisors j.property)
  | inr i =>
    cases j with
    | inl j =>
      simpa [rescaledGram,gramMatrix,columns,conductor,scale,blockLimit,
        real_inner_comm (Real.sqrt _ • _) (actualPrimeGenerator _)] using
        cross_gram_tendsto j.val i.val (Nat.pos_of_mem_divisors i.property)
    | inr j =>
      have h := rescaled_gram_tendsto (Nat.pos_of_mem_divisors i.property)
        (Nat.pos_of_mem_divisors j.property)
      simpa only [rescaledGram,gramMatrix,columns,conductor,scale,Sum.elim_inr,
        real_inner_smul_left,real_inner_smul_right,← mul_assoc,Real.mul_self_sqrt
          (Nat.cast_nonneg _),blockLimit,Matrix.fromBlocks_apply₂₂,continuumGram] using h

/-- Inversion is continuous at the nonsingular block limit. -/
theorem inverseGram_tendsto (H : ℕ) :
    Tendsto (fun p => (rescaledGram H p)⁻¹) atTop (𝓝 (blockLimit H)⁻¹) := by
  apply (continuousAt_matrix_inv (blockLimit H) ?_).tendsto.comp (rescaledGram_tendsto H)
  have hi : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
  rw [hi]
  exact continuousAt_inv₀ (blockLimit_det_pos H).ne'

/-- Uniform in every sufficiently large integer p, in particular every such prime. -/
theorem inverseGram_bound (H : ℕ) :
    ∀ᶠ p in atTop, ‖(rescaledGram H p)⁻¹‖ ≤ ‖(blockLimit H)⁻¹‖+1 := by
  exact ((inverseGram_tendsto H).norm.eventually
    (gt_mem_nhds (show ‖(blockLimit H)⁻¹‖ < ‖(blockLimit H)⁻¹‖+1 by linarith))).mono
      (fun _ h => h.le)

theorem conductor_gt_one {H p : ℕ} (hp : p.Prime) (i : Idx H) : 1 < conductor H p i := by
  cases i with
  | inl i => exact QCRTScreenedCoordinates.old_gt_one H i
  | inr i =>
    have hi := Nat.pos_of_mem_divisors i.property
    exact hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hi)

theorem conductor_dvd (H p : ℕ) (i : Idx H) : conductor H p i ∣ H*p := by
  cases i with
  | inl i => exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase i.property)) _
  | inr i => simpa [conductor,mul_comm] using Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors i.property)

theorem conductor_injective {H p : ℕ} (hH : 0 < H) (hp : p.Prime) (hbig : H < p) :
    Function.Injective (conductor H p) := by
  have hlo (i : OldIdx H) : i.val ≤ H :=
    Nat.le_of_dvd hH (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase i.property))
  have hhi (j : NewIdx H) : p ≤ p*j.val := Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors j.property)
  intro i j h
  cases i <;> cases j <;> simp only [conductor,Sum.elim_inl,Sum.elim_inr] at h
  · congr 1; exact Subtype.ext h
  · rename_i i j; have := hlo i; have := hhi j; omega
  · rename_i i j; have := hhi i; have := hlo j; omega
  · congr 1; exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hp.pos h)

theorem conductor_covers {H p k : ℕ} (hH : 0 < H) (hp : p.Prime) (hk : 1 < k)
    (hkL : k ∣ H*p) : ∃ i : Idx H, conductor H p i = k := by
  by_cases hpk : p ∣ k
  · obtain ⟨d,rfl⟩ := hpk
    rw [mul_comm H p] at hkL
    have hD : d ∣ H := (Nat.dvd_of_mul_dvd_mul_left hp.pos hkL)
    exact ⟨Sum.inr ⟨d,Nat.mem_divisors.mpr ⟨hD,hH.ne'⟩⟩,rfl⟩
  · have hD := (hp.coprime_iff_not_dvd.mpr hpk).symm.dvd_of_dvd_mul_right hkL
    exact ⟨Sum.inl ⟨k,Finset.mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨hD,hH.ne'⟩⟩⟩,rfl⟩

theorem scale_pos {H p : ℕ} (hp : 0 < p) (i : Idx H) : 0 < scale H p i := by
  cases i with
  | inl i => exact zero_lt_one
  | inr i => exact Real.sqrt_pos.mpr (by exact_mod_cast hp)

theorem scale_sq_le (H p : ℕ) (i : Idx H) :
    (scale H p i)^2 ≤ (conductor H p i : ℝ) := by
  cases i with
  | inl i =>
    change (1:ℝ)^2 ≤ (i.val:ℝ)
    rw [one_pow]
    exact_mod_cast (QCRTScreenedCoordinates.old_gt_one H i).le
  | inr j =>
    simpa only [scale,conductor,Sum.elim_inr,Real.sq_sqrt (Nat.cast_nonneg _)] using
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right p (Nat.pos_of_mem_divisors j.property)) :
        (p:ℝ) ≤ (p*j.val:ℕ))

theorem columns_independent {H p : ℕ} (hH : 0 < H) (hp : p.Prime) (hbig : H < p) :
    LinearIndependent ℝ (columns H p) := by
  let u (i : Idx H) : ℝˣ := Units.mk0 (scale H p i) (scale_pos hp.pos i).ne'
  exact (physical_independent _ (conductor_gt_one hp) (conductor_injective hH hp hbig)).units_smul u

end RiemannResearch.RH.Pareto.SparseComposite
