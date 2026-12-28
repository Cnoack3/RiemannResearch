import RiemannResearch.Analysis.JacobiResolventStability
import RiemannResearch.Analysis.OrdinateConsecutive
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.PrimorialProjection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Exact root resolvent of a band of occurrences

Source: user's tridiagonal Guinand question. Termination follows from
orthogonality in the occurrence space, even for coincident ordinates.
-/
noncomputable section
open Finset Zeta23
namespace RiemannResearch.Analysis.OrdinateJacobi
open ActualZeroOrdinate PrimorialProjection

variable {ι : Type} [Fintype ι] (y : ι → ℝ)

theorem terminal_norm : d y (Fintype.card ι) = 0 := by
  classical
  by_contra hn
  have hne (j : ℕ) (hj : j ≤ Fintype.card ι) : d y j ≠ 0 := by
    intro h
    have hz (k : ℕ) (hk : j ≤ k) : d y k = 0 := by
      induction k, hk using Nat.le_induction with
      | base => exact h
      | succ k hk ih => exact breakdown y ih
    exact hn (hz _ hj)
  let w := fun j : Fin (Fintype.card ι + 1) => v y j.val
  have hi : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hdi : ∀ j, dot (w j) (w i) = if j = i then d y i.val else 0 := by
      intro j
      split
      next he => subst j; rfl
      next he =>
        rcases lt_or_gt_of_ne he with hl|hl
        · rw [dot_comm]
          exact orthogonal y i.val j.val hl
        · exact orthogonal y j.val i.val hl
    have ht := congrArg (fun z => dot z (w i)) hg
    change dot (∑ j, g j • w j) (w i) = dot 0 (w i) at ht
    have hx : dot (∑ j, g j • w j) (w i) = ∑ j, g j * dot (w j) (w i) := by
      simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    rw [hx] at ht
    simp only [hdi, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true] at ht
    exact (mul_eq_zero.mp (ht.trans (by simp [dot]))).resolve_right (hne i.val (by omega))
  have hd := hi.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi] at hd
  omega

def transformRow (z : ℂ) (j : ℕ) := ∑ i, (v y j i : ℂ) / (z - y i)

theorem transform_step (x : ℝ) {η : ℝ} (hη : 0 < η) (j : ℕ) :
    transformRow y (pole x η) (j+1) =
      (pole x η - (jacobi y).a j) * transformRow y (pole x η) j -
      (jacobi y).b j * transformRow y (pole x η) (j-1) - ∑ i, (v y j i : ℂ) := by
  unfold transformRow
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hn : pole x η - y i ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    exact hη.ne' (by simpa [pole] using him)
  rw [row]
  push_cast
  field_simp
  ring

theorem transform_zero (j : ℕ) : (∑ i, (v y (j+1) i : ℂ)) = 0 := by
  have h := orthogonal y (j+1) 0 (by omega)
  have he (i : ι) : v y 0 i = 1 := rfl
  simp only [dot,he,mul_one] at h
  exact_mod_cast h

theorem backward (x : ℝ) {η : ℝ} (hη : 0 < η) (k j : ℕ)
    (hj : j + k = Fintype.card ι) :
    transformRow y (pole x η) j = cf (jacobi y) x η k j *
      ((jacobi y).b j * transformRow y (pole x η) (j-1) + ∑ i, (v y j i : ℂ)) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at hj
    subst j
    have h := dot_zero (u := v y (Fintype.card ι)) (terminal_norm y)
    simp [cf, transformRow, h]
  | succ k ih =>
    have h := ih (j+1) (by omega)
    rw [Nat.add_sub_cancel, transform_zero, add_zero, transform_step y x hη] at h
    have he : Edges (jacobi y) := fun r => b_nonneg y (r+1)
    have hd := denom_lower x ((jacobi y).a j) hη (he j)
      (cf_bounds he x hη k (j+1)).1
    have hz := norm_pos_iff.mp (hη.trans_le hd)
    rw [cf]
    apply mul_left_cancel₀ hz
    rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    unfold denom
    linear_combination h

theorem cf_exact (x : ℝ) {η : ℝ} (hη : 0 < η) :
    (Fintype.card ι : ℂ) * cf (jacobi y) x η (Fintype.card ι) 0 =
      ∑ i, (pole x η - y i)⁻¹ := by
  have h := backward y x hη (Fintype.card ι) 0 (by omega)
  have h0 : (jacobi y).b 0 = 0 := by simp [jacobi]
  have he (i : ι) : v y 0 i = 1 := rfl
  simpa [transformRow, h0, he, mul_comm] using h.symm

theorem cf_congr {D E : Data} (x η : ℝ) (k j : ℕ)
    (he : ∀ r < j + k, D.a r = E.a r ∧ D.b r = E.b r) :
    cf D x η k j = cf E x η k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [cf, cf, (he j (by omega)).1]
    cases k with
    | zero => simp [cf,denom]
    | succ k =>
      rw [(he (j+1) (by omega)).2, ih (j+1) (fun r hr => he r (by omega))]

theorem packet_cf (x : ℝ) {η : ℝ} (hη : 0 < η) :
    ((encode y).N : ℂ) * cf (encode y).data x η (encode y).N 0 =
      ∑ i, (pole x η - y i)⁻¹ := by
  have hr : ∀ r < 0 + (encode y).N, (encode y).data.a r = (jacobi y).a r ∧
      (encode y).data.b r = (jacobi y).b r := by
    intro r hr
    simp only [zero_add, encode] at hr
    simp [Packet.data,encode,hr]
  rw [cf_congr x η _ _ hr]
  exact cf_exact y x hη

abbrev BandCopy (X : ℕ) :=
  {i : Copies (2 * LocalizedTwins.height X) //
    LocalizedTwins.height X < copyOrdinate (2 * LocalizedTwins.height X) i}

def bandOrd (X : ℕ) (i : BandCopy X) :=
  copyOrdinate (2 * LocalizedTwins.height X) i.val

def bandPacket (X : ℕ) := encode (bandOrd X)

def freeWave (X n : ℕ) (t : ℝ) : ℝ :=
  let T := LocalizedTwins.height X
  let H := LocalizedTwins.kernel (fun u => (bump u : ℂ)) X
  ((n : ℂ) ^ criticalPoint t *
    H n (criticalPoint t - ((3 : ℂ) * T / 2) * Complex.I)).re

theorem band_only (X n : ℕ) :
    guinandRow X n = 1 + ∑ i : BandCopy X, freeWave X n (bandOrd X i) := by
  classical
  let T := LocalizedTwins.height X
  let p := fun i : Copies (2*T) => T < copyOrdinate (2*T) i
  have he := Fintype.sum_subtype_add_sum_subtype p
    (fun i => ordinateWave X n (copyOrdinate (2*T) i))
  have hh (i : {i // p i}) : ordinateWave X n (copyOrdinate (2*T) i.val) =
      -freeWave X n (bandOrd X i) := by
    have hi : T < copyOrdinate (2*T) i.val := i.property
    exact if_pos hi
  have hz (i : {i // ¬ p i}) : ordinateWave X n (copyOrdinate (2*T) i.val) = 0 := by
    have hi : ¬ T < copyOrdinate (2*T) i.val := i.property
    exact if_neg hi
  unfold guinandRow
  rw [← he]
  simp only [hh,hz,sum_neg_distrib,sum_const_zero,add_zero,sub_neg_eq_add]
  congr 2

run_cmd do
  for decl in [``terminal_norm,
      ``cf_exact,
      ``packet_cf,
      ``band_only] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.OrdinateJacobi
end
