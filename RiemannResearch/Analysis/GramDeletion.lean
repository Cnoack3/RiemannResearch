import RiemannResearch.Analysis.SignedAndreief
import RiemannResearch.Analysis.ParityDeletion
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp

/-! # Finite Gram ratios after deleting rows

Counting measure in Andréief gives the ordered squared minors, including
zero weights on repeated columns. The resulting estimate works with a
common set of rows for every translate of the test.
-/

noncomputable section
open MeasureTheory Matrix Finset
namespace RiemannResearch.Analysis.VandermondeParity
variable {n r : ℕ}

def minorMass (f : Fin r → Fin n → ℂ) (x : Fin r → Fin n) : ℝ :=
  ‖(evaluation f x).det‖^2

def totalMass (f : Fin r → Fin n → ℂ) : ℝ := ∑ x, minorMass f x

def atomGram (f : Fin r → Fin n → ℂ) (w : Fin n → ℝ) :=
  weightedGram Measure.count f (fun j => (w j : ℂ))

theorem ordered_minors (f : Fin r → Fin n → ℂ) (w : Fin n → ℝ) :
    ((∑ x : Fin r → Fin n, (∏ j, w (x j)) * minorMass f x : ℝ) : ℂ) =
      (r.factorial : ℂ) * (atomGram f w).det := by
  have h := signed_andreief Measure.count f (fun j => (w j : ℂ))
    (fun _ _ => Integrable.of_finite)
  rw [integral_fintype Integrable.of_finite] at h
  simpa [atomGram, minorMass, Measure.real, Measure.pi_singleton] using h

theorem minor_injective (f : Fin r → Fin n → ℂ) (x : Fin r → Fin n)
    (h : minorMass f x / totalMass f ≠ 0) : Function.Injective x := by
  intro i j he
  by_contra hij
  have hz : (evaluation f x).det = 0 := by
    apply Matrix.det_zero_of_column_eq hij
    intro k
    simp [evaluation, he]
  simp [minorMass, hz] at h

theorem minor_law (f : Fin r → Fin n → ℂ) (w : Fin n → ℝ) :
    (atomGram f w).det / (atomGram f 1).det =
      ((∑ x : Fin r → Fin n, minorMass f x / totalMass f *
        ∏ j ∈ univ.image x, w j : ℝ) : ℂ) := by
  have h0 : (totalMass f : ℂ) = (r.factorial : ℂ) * (atomGram f 1).det := by
    simpa only [totalMass, Pi.one_apply, prod_const_one, one_mul] using
      ordered_minors f 1
  have hf' : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero r)
  rw [← mul_div_mul_left _ _ hf', ← h0, ← ordered_minors, ← Complex.ofReal_div,
    sum_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm, mul_div_right_comm]
  by_cases hx : minorMass f x / totalMass f = 0
  · simp [hx]
  rw [prod_image (minor_injective f x hx).injOn]

/-- Bound the loss across all test positions by exposure times the number
of omitted rows. The probability law is derived from the Gram, with no law imposed
on the sites. -/
theorem gram_deletion {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (w : ι → Fin n → ℝ) (hw : ∀ i j, |w i j| = 1)
    (hi : ∀ j, Integrable (fun i => |w i j - 1|) μ)
    {c : ℝ} (hc : ∀ j, (∫ i, |w i j - 1| ∂μ) ≤ c) :
    (∫ i, |(∏ j, w i j) - ((atomGram f (w i)).det / (atomGram f 1).det).re| ∂μ) ≤
      ((n - r : ℕ) : ℝ) * c := by
  simp_rw [minor_law f, Complex.ofReal_re]
  have hm : ∑ x, minorMass f x / totalMass f = 1 :=
    (sum_div ..).symm.trans (div_self hf.ne')
  have h := averaged_cost μ (univ : Finset (Fin n)) univ (fun x => univ.image x)
    (fun x => minorMass f x / totalMass f) r
    (fun x _ => div_nonneg (sq_nonneg _) hf.le) hm (fun x _ hx => by
      refine ⟨subset_univ _, ?_⟩
      rw [card_image_of_injective _ (minor_injective f x hx), card_univ, Fintype.card_fin])
    w hw hi hc
  simpa only [card_univ, Fintype.card_fin] using h

/-- The affected test positions for each site can be arbitrary measurable
sets. For translations on a block, take C j to be the reflected test
translated by the j-th ordinate and restrict volume to the block. -/
theorem window_loss {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsFiniteMeasure μ]
    (f : Fin r → Fin n → ℂ) (hf : 0 < totalMass f)
    (C : Fin n → Set ι) (hm : ∀ j, MeasurableSet (C j))
    {q : ℝ} (hq : ∀ j, μ.real (C j) ≤ q) :
    let w := fun i j => (C j).indicator (fun _ => (-2 : ℝ)) i + 1
    (∫ i, |(∏ j, w i j) - ((atomGram f (w i)).det / (atomGram f 1).det).re| ∂μ) ≤
      ((n - r : ℕ) : ℝ) * (2*q) := by
  intro w
  have he (j : Fin n) : (fun i => |w i j - 1|) = (C j).indicator (fun _ => (2 : ℝ)) := by
    funext i
    by_cases h : i ∈ C j <;> norm_num [w, h]
  apply gram_deletion μ f hf w
  · intro i j
    by_cases h : i ∈ C j <;> norm_num [w, h]
  · intro j
    rw [he]
    exact (integrable_const _).indicator (hm j)
  · intro j
    rw [he, integral_indicator (hm j), setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hq j) (by norm_num)

end RiemannResearch.Analysis.VandermondeParity
