import RiemannResearch.Analysis.FZPhaseGram
import RiemannResearch.Analysis.FZExteriorMass
import Mathlib.Tactic

/-!
# Selberg control for increments of the reflected weight

Use the horizontal displacement of every occurrence, including critical-line
zeros. Discrete first differences provide common weights for a Gram bound.
The Selberg quarter-slope theorem is the unconditional input.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


theorem total_tilt_eighth :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, (∑ i, tilt T (1 / 8) i) ≤ B * T * Real.log T := by
  obtain ⟨C, H, hC, hH, hs⟩ := uniformSelbergDensity_quarter
  refine ⟨1 + 4 * C, by positivity, ?_⟩
  filter_upwards [count_log_one, eventually_ge_atTop H] with T hN ht
  have ht' := hH.trans_le ht
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos ht'
  have he := exterior_scaled (T := T) (a := 1 / 4) (c := 1 / 8) (δ:=0) ht' (by norm_num)
    (by norm_num) (K := 2 * C * T * Real.log T) (by positivity) le_rfl
    (fun t hx => strictTail_of_selbergDensity T C _ t ht0 hx (hs T ht))
  norm_num at he
  have h : (∑ i, tilt T (1 / 8) i) ≤ (Ncount 0 T : ℝ) + exterior T (1 / 8) 0 := by
    rw [show (Ncount 0 T : ℝ) = ∑ _ : Copies T, (1 : ℝ) by
      simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, mul_one]]
    unfold exterior badWeightedSum FiniteStrictTail.badSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold tilt
    split
    · linarith
    rename_i hi
    have hz : copyDisplacement T i = 0 :=
      le_antisymm (le_of_not_gt hi) (abs_nonneg _)
    simp [hz]
  linarith

/-- The step from a to a+y, bounded using supporting lines to exp. -/
theorem cosh_increment_le {a y : ℝ} (hy : 0 ≤ y) :
    Real.cosh (a + y) - Real.cosh a ≤ y * (a + y) * Real.exp (a + y) := by
  let b := a + y
  have hb : a + y = b := rfl
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_nonneg b)
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) (Real.exp_nonneg (-b))
  have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * b)) (Real.exp_nonneg b)
  rw [← Real.exp_add, show -y + b = a by unfold b; ring] at h1
  rw [← Real.exp_add, show y + -b = -a by unfold b; ring] at h2
  rw [← Real.exp_add, show -2 * b + b = -b by ring] at h3
  rw [hb, Real.cosh_eq, Real.cosh_eq]
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 hy]

def coshStep (P : ℝ) (j : ℕ) (δ : ℝ) :=
  (Real.cosh (((j : ℝ) + 1) * (P * δ)) - Real.cosh (j * (P * δ))) / ((j : ℝ) + 1)

theorem cosh_step_sum (P δ : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * coshStep P j δ) = Real.cosh (n * (P * δ)) - 1 := by
  have he (j : ℕ) : ((j : ℝ) + 1) * coshStep P j δ =
      Real.cosh (((j + 1 : ℕ) : ℝ) * (P * δ)) - Real.cosh (j * (P * δ)) := by
    rw [coshStep, mul_div_cancel₀ _ (by positivity : (j : ℝ) + 1 ≠ 0), Nat.cast_add, Nat.cast_one]
  simp_rw [he]
  simpa using Finset.sum_range_sub (fun j : ℕ => Real.cosh (j * (P * δ))) n

theorem cosh_step_bound {P L δ : ℝ} (hp : 0 < P) (hl : 0 < L) (hd : 0 ≤ δ) (j : ℕ)
    (hj : P * ((j : ℝ) + 1) ≤ L / 32) :
    |coshStep P j δ| ≤ (4096 * P ^ 2 / L ^ 2) * Real.exp (L * δ / 16) := by
  let y := P * δ
  let n := (j : ℝ) + 1
  have hy : 0 ≤ y := mul_nonneg hp.le hd
  have hn : 0 < n := by unfold n; positivity
  have he : (j : ℝ) * y + y = n * y := by unfold n; ring
  have ha : 0 ≤ (j : ℝ) * y := by positivity
  have h := cosh_increment_le (a := (j : ℝ) * y) hy
  rw [he] at h
  have hm : Real.cosh (j * y) ≤ Real.cosh (n * y) := by
    rw [← he]
    let a := (j : ℝ) * y
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) (Real.exp_nonneg a)
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_nonneg (-a))
    rw [← Real.exp_add, add_comm y a] at h1
    rw [← Real.exp_add, show -y + -a = -(a + y) by ring] at h2
    have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -a ≤ a by change 0 ≤ a at ha; linarith)) hy
    change Real.cosh a ≤ Real.cosh (a + y)
    rw [Real.cosh_eq, Real.cosh_eq]
    linarith only [h1, h2, h3]
  change |(Real.cosh (n * y) - Real.cosh (j * y)) / n| ≤ _
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hm) hn.le)]
  refine le_trans (b := y ^ 2 * Real.exp (n * y)) ((div_le_iff₀ hn).mpr (by linarith only [h])) ?_
  have h1 : L * δ / 64 ≤ Real.exp (L * δ / 64) := by linarith [Real.add_one_le_exp (L * δ / 64)]
  have hs := pow_le_pow_left₀ (by positivity) h1 2
  rw [sq (Real.exp _), ← Real.exp_add] at hs
  have he' : n * y ≤ L * δ / 32 := by
    unfold n y
    linarith only [mul_le_mul_of_nonneg_right hj hd]
  have h2 := mul_le_mul_of_nonneg_right hs (Real.exp_nonneg (n * y))
  rw [← Real.exp_add] at h2
  have h3 := h2.trans (Real.exp_le_exp.mpr
    (show L * δ / 64 + L * δ / 64 + n * y ≤ L * δ / 16 by linarith))
  refine le_trans (b := 4096 * P ^ 2 / L ^ 2 * ((L * δ / 64) ^ 2 * Real.exp (n * y))) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left h3 (by positivity))
  unfold y
  field_simp
  <;> ring

def stepMarks (P T : ℝ) (j : ℕ) (i : Copies T) :=
  coshStep P j (copyDisplacement T i)

theorem step_square {P : ℝ} (hp : 0 < P) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ j : ℕ,
      P * ((j : ℝ) + 1) ≤ Real.log T / 32 →
      (∑ i, stepMarks P T j i ^ 2) ≤ D * T / (Real.log T) ^ 3 := by
  obtain ⟨B, hB, h⟩ := total_tilt_eighth
  refine ⟨(4096 * P ^ 2) ^ 2 * B, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T ht hT
  intro j hj
  have hl := Real.log_pos hT
  let C := 4096 * P ^ 2 / (Real.log T) ^ 2
  have hi (i : Copies T) : stepMarks P T j i ^ 2 ≤ C ^ 2 * tilt T (1 / 8) i := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (cosh_step_bound hp hl
      (show 0 ≤ copyDisplacement T i from abs_nonneg _) j hj) 2
    rw [sq_abs, mul_pow, sq (Real.exp _), ← Real.exp_add] at he
    refine he.trans_eq ?_
    unfold C tilt
    congr 2
    ring
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg C)).trans_eq ?_
  unfold C
  field_simp

end RiemannResearch.Analysis.FZInterval
