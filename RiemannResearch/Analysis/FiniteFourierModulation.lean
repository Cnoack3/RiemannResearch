import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite modulation of Fourier difference energies

Expanding the squared Fourier sums gives a nonnegative kernel on pairs.
This is the finite Fejér comparison used for the signed FMZ estimates.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Fourier

/-- For a finite positive kernel on pairs, modulation by unit phases can
only decrease its absolute sum. This directly handles the expanded double
sum of a positive tensor Fejér polynomial on actual zero occurrences. -/
theorem positive_pair_translation {ι : Type*} (s : Finset ι)
    (mass : ι → ι → ℝ) (phase : ι → ι → ℂ)
    (hm : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ mass i j)
    (hphase : ∀ i ∈ s, ∀ j ∈ s, ‖phase i j‖ ≤ 1) :
    ‖∑ i ∈ s, ∑ j ∈ s, (mass i j : ℂ) * phase i j‖ ≤
      ∑ i ∈ s, ∑ j ∈ s, mass i j := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm i hi j hj)]
  exact (mul_le_mul_of_nonneg_left (hphase i hi j hj) (hm i hi j hj)).trans_eq (mul_one _)


private theorem finite_square_expansion {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ((‖∑ x ∈ s, g x‖^2 : ℝ) : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, g x * star (g y) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change (∑ x ∈ s, g x) * (starRingEnd ℂ) (∑ y ∈ s, g y) = _
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, starRingEnd_apply]
  exact Finset.sum_comm

/-- Sum of squared coefficients indexed by the differences of a finite box.
For Fourier columns F(x,j)=sqrt(mass x)*exp(2*pi*i*j*x), modulation shifts
the center of that box of differences. -/
def differenceEnergy {ι κ : Type*} (s : Finset ι) (A : Finset κ)
    (F : ι → κ → ℂ) (u : ι → ℂ) : ℝ :=
  ∑ j ∈ A, ∑ l ∈ A, ‖∑ x ∈ s, u x * (F x j * star (F x l))‖^2

theorem differenceEnergy_eq {ι κ : Type*} (s : Finset ι) (A : Finset κ)
    (F : ι → κ → ℂ) (u : ι → ℂ) :
    (differenceEnergy s A F u : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, ((‖∑ j ∈ A, F x j * star (F y j)‖^2 : ℝ) : ℂ) *
        (u x * star (u y)) := by
  classical
  let t := fun (jl : κ × κ) (xy : ι × ι) =>
    (u xy.1 * (F xy.1 jl.1 * star (F xy.1 jl.2))) *
    star (u xy.2 * (F xy.2 jl.1 * star (F xy.2 jl.2)))
  calc
    _ = ∑ j ∈ A, ∑ l ∈ A, ∑ x ∈ s, ∑ y ∈ s, t (j,l) (x,y) := by
      simp only [differenceEnergy, Complex.ofReal_sum, finite_square_expansion, t]
    _ = ∑ x ∈ s, ∑ y ∈ s, ∑ j ∈ A, ∑ l ∈ A, t (j,l) (x,y) := by
      simp_rw [Finset.sum_comm (s := A) (t := s)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [finite_square_expansion]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro l hl
      simp only [t, star_mul, star_star]
      ring

/-- Finite Fejér translation, including the exact double expansion. The
difference multiplicities of [0,2h)^d give the paper's tensor tent weights. -/
theorem differenceEnergy_modulation_le {ι κ : Type*} (s : Finset ι) (A : Finset κ)
    (F : ι → κ → ℂ) (u : ι → ℂ) (hu : ∀ x ∈ s, ‖u x‖ ≤ 1) :
    differenceEnergy s A F u ≤ differenceEnergy s A F (fun _ => 1) := by
  classical
  let B := fun x y => ‖∑ j ∈ A, F x j * star (F y j)‖^2
  have h0 : 0 ≤ differenceEnergy s A F u :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := differenceEnergy_eq s A F (fun _ => 1)
  have hplain : (∑ x ∈ s, ∑ y ∈ s, B x y) = differenceEnergy s A F (fun _ => 1) := by
    simp only [star_one, mul_one, ← Complex.ofReal_sum] at he
    exact_mod_cast he.symm
  calc
    _ = ‖(differenceEnergy s A F u : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    _ = ‖∑ x ∈ s, ∑ y ∈ s, (B x y : ℂ) * (u x * star (u y))‖ :=
      congrArg norm (differenceEnergy_eq s A F u)
    _ ≤ ∑ x ∈ s, ∑ y ∈ s, B x y := by
      apply positive_pair_translation
      · intro x hx y hy
        exact sq_nonneg _
      · intro x hx y hy
        rw [norm_mul, norm_star]
        simpa using mul_le_mul (hu x hx) (hu y hy) (norm_nonneg _) zero_le_one
    _ = _ := hplain


/-- Absolute row sum bound for a symmetric nonnegative Gram majorant, proved
on a finite frequency cube. The coefficients can be the norms of complex
test coefficients in the synthesis norm estimate. -/
theorem finite_gram_row_bound {ι : Type*} (s : Finset ι) (g : ι → ι → ℝ) (c : ι → ℝ)
    {B : ℝ} (hg : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ g i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, g i j = g j i)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, g i j) ≤ B) :
    (∑ i ∈ s, ∑ j ∈ s, g i j * (c i * c j)) ≤ B * ∑ i ∈ s, (c i)^2 := by
  have hleft : (∑ i ∈ s, ∑ j ∈ s, g i j * (c i)^2) ≤ B * ∑ i ∈ s, (c i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  have hright : (∑ i ∈ s, ∑ j ∈ s, g i j * (c j)^2) ≤ B * ∑ i ∈ s, (c i)^2 := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hleft
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsym i hi j hj]
  have hp : (∑ i ∈ s, ∑ j ∈ s, 2 * (g i j * (c i * c j))) ≤
      ∑ i ∈ s, ∑ j ∈ s, (g i j * (c i)^2 + g i j * (c j)^2) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    nlinarith only [mul_nonneg (hg i hi j hj) (sq_nonneg (c i - c j))]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hp
  linarith only [hp, hleft, hright]

end RiemannResearch.Fourier
