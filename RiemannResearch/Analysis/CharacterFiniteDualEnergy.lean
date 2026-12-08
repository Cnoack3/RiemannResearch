import RiemannResearch.Analysis.CharacterResidueMobius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Finite dual energy for actual character jumps

For f : ℕ → ℂ with f 0 = 0, define the signed jump
h_(n+1) = χ(n+1) f(1) - (f(n+1) - f(n)). The sum of |h_e/e|² through N
is at most fifteen times the physical Pareto head energy through N, and hence
at most sixteen times that energy. The proof uses the actual Dirichlet-character
norm bound and explicit finite reciprocal-weight sums.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.ImprimitiveEuler.CharacterMobius

/-- The exact physical Pareto energy through site N. -/
def physicalHead (N : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Finset.range N,
    ‖f (n + 1)‖ ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

/-- h_(n+1), with the actual Dirichlet-character coefficient. -/
def dualJump {M : ℕ} (χ : DirichletCharacter ℂ M) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  coeff χ (n + 1) * f 1 - (f (n + 1) - f n)

/-- The exact sum of normalized jump energies at sites 1 through N. -/
def dualEnergy {M : ℕ} (χ : DirichletCharacter ℂ M) (N : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ n ∈ Finset.range N, ‖dualJump χ f n‖ ^ 2 / ((n : ℝ) + 1) ^ 2

theorem dualEnergy_eq_sum_norm_div {M : ℕ} (χ : DirichletCharacter ℂ M)
    (N : ℕ) (f : ℕ → ℂ) :
    dualEnergy χ N f =
      ∑ n ∈ Finset.range N, ‖dualJump χ f n / ((n + 1 : ℕ) : ℂ)‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro n _
  rw [norm_div, Complex.norm_natCast, div_pow, Nat.cast_add, Nat.cast_one]

theorem physicalHead_nonneg (N : ℕ) (f : ℕ → ℂ) : 0 ≤ physicalHead N f := by
  unfold physicalHead
  exact Finset.sum_nonneg fun n _ => by positivity

theorem physicalHead_succ (N : ℕ) (f : ℕ → ℂ) :
    physicalHead (N + 1) f = physicalHead N f +
      ‖f (N + 1)‖ ^ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  simp only [physicalHead, Finset.sum_range_succ]

theorem physicalHead_le_succ (N : ℕ) (f : ℕ → ℂ) :
    physicalHead N f ≤ physicalHead (N + 1) f := by
  rw [physicalHead_succ]
  have h : 0 ≤ ‖f (N + 1)‖ ^ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    positivity
  linarith

private theorem first_sq_le_head (N : ℕ) (f : ℕ → ℂ) :
    ‖f 1‖ ^ 2 ≤ 2 * physicalHead (N + 1) f := by
  have h := Finset.single_le_sum
    (f := fun n : ℕ => ‖f (n + 1)‖ ^ 2 /
      (((n : ℝ) + 1) * ((n : ℝ) + 2)))
    (fun n (_ : n ∈ Finset.range (N + 1)) => by positivity)
    (show 0 ∈ Finset.range (N + 1) by simp)
  have hh : ‖f 1‖ ^ 2 / 2 ≤ physicalHead (N + 1) f := by
    simpa only [physicalHead, Nat.cast_zero, zero_add, one_mul] using h
  linarith only [hh]

private theorem tail_sum_le (g : ℕ → ℝ) (hg : 0 ≤ g 0) (N : ℕ) :
    (∑ n ∈ Finset.range N, g (n + 1)) ≤
      ∑ n ∈ Finset.range (N + 1), g n := by
  rw [Finset.sum_range_succ']
  linarith

private theorem shifted_physical_le (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range N,
      ‖f (n + 2)‖ ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) ≤
      physicalHead (N + 1) f := by
  have h := tail_sum_le
    (fun n : ℕ => ‖f (n + 1)‖ ^ 2 /
      (((n : ℝ) + 1) * ((n : ℝ) + 2))) (by positivity) N
  simpa [physicalHead, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
    show (1 : ℝ) + 2 = 3 by norm_num] using h

private theorem reciprocal_weight_sum (N : ℕ) :
    (∑ n ∈ Finset.range N,
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have he :
        1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) =
          1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) := by
      field_simp [h1, h2]
      <;> ring
    rw [he]
    push_cast
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    ring

private theorem reciprocal_square_tail_le_one (N : ℕ) :
    (∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 2) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      apply Finset.sum_le_sum
      intro n _
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    _ = 1 - 1 / ((N : ℝ) + 1) := reciprocal_weight_sum N
    _ ≤ 1 := by
      have h : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
      linarith

private theorem square_denominator_le_two_weight {x e : ℝ}
    (hx : 0 ≤ x) (he : 1 ≤ e) :
    x / e ^ 2 ≤ 2 * (x / (e * (e + 1))) := by
  have hepos : 0 < e := lt_of_lt_of_le zero_lt_one he
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (sq_pos_of_pos hepos) (mul_pos hepos (by linarith))).2
  have hden : e * (e + 1) ≤ 2 * e ^ 2 := by nlinarith
  calc
    x * (e * (e + 1)) ≤ x * (2 * e ^ 2) :=
      mul_le_mul_of_nonneg_left hden hx
    _ = 2 * x * e ^ 2 := by ring

private theorem current_square_sum_le (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range N, ‖f (n + 2)‖ ^ 2 / ((n : ℝ) + 2) ^ 2) ≤
      2 * physicalHead (N + 1) f := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        2 * (‖f (n + 2)‖ ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
      apply Finset.sum_le_sum
      intro n _
      simpa only [show (n : ℝ) + 2 + 1 = (n : ℝ) + 3 by ring] using
        square_denominator_le_two_weight (sq_nonneg ‖f (n + 2)‖)
          (show 1 ≤ (n : ℝ) + 2 by
            have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith)
    _ = 2 * ∑ n ∈ Finset.range N,
        ‖f (n + 2)‖ ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (shifted_physical_le N f) (by norm_num)

private theorem previous_square_sum_le (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range N, ‖f (n + 1)‖ ^ 2 / ((n : ℝ) + 2) ^ 2) ≤
      physicalHead (N + 1) f := by
  calc
    _ ≤ physicalHead N f := by
      unfold physicalHead
      apply Finset.sum_le_sum
      intro n _
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    _ ≤ _ := physicalHead_le_succ N f

/-- Pointwise norm bound applied to the actual three terms in the signed jump. -/
theorem dualJump_norm_sq_le {M : ℕ} (χ : DirichletCharacter ℂ M)
    (f : ℕ → ℂ) (n : ℕ) :
    ‖dualJump χ f n‖ ^ 2 ≤
      3 * (‖f 1‖ ^ 2 + ‖f (n + 1)‖ ^ 2 + ‖f n‖ ^ 2) := by
  have hc : ‖coeff χ (n + 1) * f 1‖ ≤ ‖f 1‖ := by
    rw [norm_mul]
    simpa only [coeff, one_mul] using
      mul_le_mul_of_nonneg_right (χ.norm_le_one ((n + 1 : ℕ) : ZMod M)) (norm_nonneg (f 1))
  have hn : ‖dualJump χ f n‖ ≤ ‖f 1‖ + ‖f (n + 1)‖ + ‖f n‖ := by
    calc
      _ ≤ ‖coeff χ (n + 1) * f 1‖ + ‖f (n + 1) - f n‖ := norm_sub_le _ _
      _ ≤ ‖f 1‖ + (‖f (n + 1)‖ + ‖f n‖) :=
        add_le_add hc (norm_sub_le _ _)
      _ = _ := by ring
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith only [hs,
    sq_nonneg (‖f 1‖ - ‖f (n + 1)‖),
    sq_nonneg (‖f 1‖ - ‖f n‖),
    sq_nonneg (‖f (n + 1)‖ - ‖f n‖)]

private theorem dualEnergy_tail_le_fifteen {M : ℕ} (χ : DirichletCharacter ℂ M)
    (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range N,
      ‖dualJump χ f (n + 1)‖ ^ 2 / ((n : ℝ) + 2) ^ 2) ≤
      15 * physicalHead (N + 1) f := by
  let A := ∑ n ∈ Finset.range N, ‖f 1‖ ^ 2 / ((n : ℝ) + 2) ^ 2
  let B := ∑ n ∈ Finset.range N, ‖f (n + 2)‖ ^ 2 / ((n : ℝ) + 2) ^ 2
  let C := ∑ n ∈ Finset.range N, ‖f (n + 1)‖ ^ 2 / ((n : ℝ) + 2) ^ 2
  have hA : A ≤ 2 * physicalHead (N + 1) f := by
    calc
      A = ‖f 1‖ ^ 2 *
          ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 2) ^ 2 := by
        dsimp only [A]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ ≤ ‖f 1‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (reciprocal_square_tail_le_one N) (sq_nonneg _)
      _ ≤ _ := by simpa only [mul_one] using first_sq_le_head N f
  have hB : B ≤ 2 * physicalHead (N + 1) f := current_square_sum_le N f
  have hC : C ≤ physicalHead (N + 1) f := previous_square_sum_le N f
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        3 * (‖f 1‖ ^ 2 / ((n : ℝ) + 2) ^ 2 +
          ‖f (n + 2)‖ ^ 2 / ((n : ℝ) + 2) ^ 2 +
          ‖f (n + 1)‖ ^ 2 / ((n : ℝ) + 2) ^ 2) := by
      apply Finset.sum_le_sum
      intro n _
      have h := div_le_div_of_nonneg_right
        (dualJump_norm_sq_le χ f (n + 1)) (sq_nonneg ((n : ℝ) + 2))
      simpa only [show n + 1 + 1 = n + 2 by omega,
        add_div, mul_div_assoc] using h
    _ = 3 * (A + B + C) := by
      dsimp only [A, B, C]
      simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

/-- Finite dual energy is at most fifteen times the complete physical head
energy. The zero-left-endpoint hypothesis makes the first jump vanish. -/
theorem dualEnergy_le_fifteen {M : ℕ} (χ : DirichletCharacter ℂ M)
    (N : ℕ) (f : ℕ → ℂ) (hf : f 0 = 0) :
    dualEnergy χ N f ≤ 15 * physicalHead N f := by
  cases N with
  | zero => simp [dualEnergy, physicalHead]
  | succ N =>
    have he :
        dualEnergy χ (N + 1) f =
          ∑ n ∈ Finset.range N,
            ‖dualJump χ f (n + 1)‖ ^ 2 / ((n : ℝ) + 2) ^ 2 := by
      simp [dualEnergy, Finset.sum_range_succ', dualJump, coeff, hf,
        Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    rw [he]
    exact dualEnergy_tail_le_fifteen χ N f

/-- Convenient square of the paper's norm constant four. -/
theorem dualEnergy_le_sixteen {M : ℕ} (χ : DirichletCharacter ℂ M)
    (N : ℕ) (f : ℕ → ℂ) (hf : f 0 = 0) :
    dualEnergy χ N f ≤ 16 * physicalHead N f := by
  have h := dualEnergy_le_fifteen χ N f hf
  have hp := physicalHead_nonneg N f
  linarith

/-- The jump entering the bound is the concrete finite character convolution
of the actual normalized residue-row coefficients. -/
theorem finiteValue_dualJump {M : ℕ} (χ : DirichletCharacter ℂ M)
    (D : Finset ℕ) (hD : ∀ d ∈ D, 1 < d) (a : ℕ → ℂ) (n : ℕ) :
    dualJump χ (finiteValue χ D a) n =
      ∑ d ∈ D, if d ∣ n + 1 then a d * coeff χ ((n + 1) / d) else 0 :=
  finiteValue_jump χ D hD a n

/-- Specialization to the actual finite normalized residue-row combination. -/
theorem finiteValue_dualEnergy_le_sixteen {M : ℕ} (χ : DirichletCharacter ℂ M)
    (D : Finset ℕ) (a : ℕ → ℂ) (N : ℕ) :
    dualEnergy χ N (finiteValue χ D a) ≤
      16 * physicalHead N (finiteValue χ D a) :=
  dualEnergy_le_sixteen χ N (finiteValue χ D a) (by simp [finiteValue])

end RiemannResearch.ImprimitiveEuler.CharacterMobius
