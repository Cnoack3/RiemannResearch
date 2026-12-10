import RiemannResearch.Analysis.FourierBoxTranslation
import RiemannResearch.Analysis.FMZSignedRowNorm
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Fourier block estimates for the actual zero occurrences

The positive atomic measure assigns mass 1/T to each occurrence. Translation
is valid for any lattice offset and for a block in any one nonzero direction.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate ZeroOrdinate

def rawMode (T u : ℝ) : ℂ := ordinateSum T u / (T : ℂ)

def angularHom {d : ℕ} (α : Fin d → ℝ) : (Fin d → ℤ) →+ ℝ where
  toFun := angularFrequency α
  map_zero' := by simp [angularFrequency]
  map_add' a b := by
    simp [angularFrequency, add_mul, Finset.sum_add_distrib, mul_add]

theorem rawMode_eq_of_ne {u : ℝ} (hu : u ≠ 0) (T : ℝ) :
    rawMode T u = signedMode T u + mainMode u := by
  simp [rawMode, signedMode, ordinateMode_eq, hu]

theorem norm_signedMode_le_raw (T u : ℝ) :
    ‖signedMode T u‖ ≤ ‖rawMode T u‖ + 1 / (Real.pi * Real.exp 1) := by
  by_cases hu : u = 0
  · simp [signedMode, ordinateMode, mainMode, orient, hu] <;> positivity
  · exact (norm_sub_le _ _).trans (add_le_add
      (by simp [ordinateMode_eq, rawMode, hu]) (norm_mainMode_le _))

/-- Every difference box for the atomic ordinate measure satisfies the
positive Fourier modulation inequality, even when the lattice map has a kernel. -/
theorem actual_difference_shift_le {G : Type*} [AddCommGroup G]
    {T : ℝ} (hT : 0 < T) (v : G →+ ℝ) (A : Finset G) (m : G) :
    ∑ j ∈ A, ∑ l ∈ A, ‖rawMode T (v (m + (j - l)))‖ ^ 2 ≤
      ∑ j ∈ A, ∑ l ∈ A, ‖rawMode T (v (j - l))‖ ^ 2 := by
  let χ := fun (k : G) (c : Copies T) => phase (v k) c.1.1.im
  have addPhase (u u' t : ℝ) : phase (u + u') t = phase u t * phase u' t := by
    simp [phase, add_mul, Complex.exp_add]
  have hcoeff (k : G) : positiveFourierCoeff Finset.univ (fun _ : Copies T => T⁻¹) χ k =
      rawMode T (v k) := by
    rw [positiveFourierCoeff, rawMode, ordinateSum, sum_eq_copies]
    simp only [Complex.ofReal_inv, ← Finset.mul_sum, div_eq_mul_inv, χ, mul_comm]
  have h := fourier_difference_shift_le Finset.univ (fun _ : Copies T => T⁻¹) χ
    (fun _ _ => inv_nonneg.mpr hT.le) (fun c => by simp [χ])
    (fun j l c => by simp [χ, addPhase])
    (fun j l c => by simp [χ, sub_eq_add_neg, addPhase, phase_neg])
    (fun k c => by simp [χ]) A m
  simpa only [hcoeff] using h

def lineSegment {G : Type*} [AddCommGroup G] (e : ℤ →+ G) (h : ℕ) : Finset G :=
  open scoped Classical in (Finset.Icc (-(h : ℤ)) h).image e

theorem mem_lineSegment {G : Type*} [AddCommGroup G] {e : ℤ →+ G} {h : ℕ} {k : G} :
    k ∈ lineSegment e h ↔ ∃ b : ℤ, -(h : ℤ) ≤ b ∧ b ≤ h ∧ e b = k := by
  classical
  simp only [lineSegment, Finset.mem_image, Finset.mem_Icc, and_assoc]

theorem card_lineSegment {G : Type*} [AddCommGroup G] (e : ℤ →+ G) (he : Function.Injective e)
    (h : ℕ) : (lineSegment e h).card = 2 * h + 1 := by
  classical
  rw [lineSegment, Finset.card_image_of_injective _ he, Int.card_Icc]
  omega

/-- Spatial frequency offset is arbitrary. The factor two compares intervals
of radii h and 2h; all central differences have radius at most 4h. -/
theorem actual_translated_line_bound {G : Type*} [AddCommGroup G]
    {T : ℝ} (hT : 0 < T) (v : G →+ ℝ) (e : ℤ →+ G) (he : Function.Injective e)
    (h : ℕ) (m : G) :
    (∑ k ∈ lineSegment e h, ‖rawMode T (v (m + k))‖ ^ 2) ≤
      2 * ∑ k ∈ lineSegment e (4 * h), ‖rawMode T (v k)‖ ^ 2 := by
  let f := fun k => ‖rawMode T (v k)‖ ^ 2
  have hb := fourier_box_of_difference_shift f (fun _ => sq_nonneg _)
    (lineSegment e (2 * h)) (lineSegment e h) (lineSegment e h) (lineSegment e (4 * h)) m
    (by
      intro k hk
      obtain ⟨b, hl, hu, rfl⟩ := mem_lineSegment.mp hk
      exact mem_lineSegment.mpr ⟨b, by omega, by omega, rfl⟩)
    (by
      intro j hj k hk
      obtain ⟨a, hal, hau, rfl⟩ := mem_lineSegment.mp hj
      obtain ⟨b, hbl, hbu, rfl⟩ := mem_lineSegment.mp hk
      exact mem_lineSegment.mpr ⟨a + b, by omega, by omega, map_add ..⟩)
    (by
      intro j hj k hk
      obtain ⟨a, hal, hau, rfl⟩ := mem_lineSegment.mp hj
      obtain ⟨b, hbl, hbu, rfl⟩ := mem_lineSegment.mp hk
      exact mem_lineSegment.mpr ⟨a - b, by omega, by omega, map_sub ..⟩)
    (actual_difference_shift_le hT v _ m)
  simp only [card_lineSegment e he, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hb
  have hsum : 0 ≤ ∑ k ∈ lineSegment e (4 * h), f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (h : ℝ) + 1 by positivity)).mp
  change _ ≤ (2 * (h : ℝ) + 1) * (2 * ∑ k ∈ lineSegment e (4 * h), f k)
  refine hb.trans ?_
  nlinarith only [hsum]

end RiemannResearch.Analysis.GeneralFrequencyFMZ
