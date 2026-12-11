import RiemannResearch.RH.ParetoPalmTranslateModulus

/-! # Error incurred by replacing one continuum translate with a legal row

Both inequalities retain the conductor correction. They hold for every
positive conductor and every real translation parameter.
-/

noncomputable section
open Set Filter MeasureTheory

namespace RiemannResearch.RH.Pareto.PalmTranslate

def legalRow (d : ℕ) (y : ℝ) : ℝ :=
  Real.sqrt d * (Real.exp (-y/2) * normalizedAtom d ⌊Real.exp y⌋₊)

private theorem two_shift_L1 (a b : ℝ) :
    (∫ y : ℝ, |kernel (y-a) - kernel (y-b)|) ≤ 8 * Real.sqrt |a-b| := by
  have he := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => |kernel y - kernel (y-(b-a))|) a
  have hn (y : ℝ) : (y-a)-(b-a) = y-b := by ring
  simp only [hn] at he
  rw [he, abs_sub_comm a b]
  exact translate_L1 _

private theorem two_shift_L2_sq (a b : ℝ) :
    (∫ y : ℝ, (kernel (y-a) - kernel (y-b))^2) ≤ 8 * Real.sqrt |a-b| := by
  have he := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => (kernel y - kernel (y-(b-a)))^2) a
  have hn (y : ℝ) : (y-a)-(b-a) = y-b := by ring
  simp only [hn] at he
  rw [he, abs_sub_comm a b]
  exact translate_L2_sq _

/-- L¹ comparison with the *physical* scaled row, including the root-conductor correction. -/
theorem legalRow_L1_error (a : ℝ) (d : ℕ) (hd : 0 < d) :
    (∫ y : ℝ, |kernel (y-a) - legalRow d y|) ≤
      8 * Real.sqrt |a-Real.log d| + (∫ y, kernel y) / Real.sqrt d := by
  let Δ (y : ℝ) := kernel (y-a) - kernel (y-Real.log d)
  let corr (y : ℝ) := kernel y / Real.sqrt d
  have hi : Integrable Δ := (kernel_integrable.comp_sub_right a).sub
    (kernel_integrable.comp_sub_right _)
  have hc : Integrable corr := kernel_integrable.div_const _
  have hn (y : ℝ) : 0 ≤ corr y := div_nonneg (kernel_nonneg _) (Real.sqrt_nonneg _)
  have he (y : ℝ) : kernel (y-a) - legalRow d y = Δ y + corr y := by
    rw [legalRow, scaled_atom_eq_translate d hd]
    dsimp only [Δ, corr]
    ring
  simp_rw [he]
  have hA : Integrable (fun y => |Δ y|) := by simpa only [Real.norm_eq_abs] using hi.norm
  have hB : Integrable (fun y => |Δ y + corr y|) := by
    simpa only [Real.norm_eq_abs, Pi.add_apply] using (hi.add hc).norm
  calc
    _ ≤ ∫ y, (|Δ y| + corr y) := integral_mono hB (hA.add hc) (fun y => by
      simpa only [abs_of_nonneg (hn y)] using abs_add_le (Δ y) (corr y))
    _ = (∫ y, |Δ y|) + (∫ y, kernel y) / Real.sqrt d := by
      rw [integral_add hA hc]
      dsimp only [corr]
      rw [integral_div]
    _ ≤ _ := add_le_add (two_shift_L1 a (Real.log d)) le_rfl

private theorem kernel_square_integrable : Integrable (fun y => (kernel y)^2) := by
  apply kernel_integrable.mono' (kernel_integrable.1.pow 2)
  exact ae_of_all _ fun y => by
    change ‖(kernel y)^2‖ ≤ kernel y
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_of_le_one_right (kernel_nonneg _) (kernel_le_one _)

/-- Squared L² error for a row selected at conductor d. -/
theorem legalRow_L2_error_sq (a : ℝ) (d : ℕ) (hd : 0 < d) :
    (∫ y : ℝ, (kernel (y-a) - legalRow d y)^2) ≤
      2*(8 * Real.sqrt |a-Real.log d| + (∫ y, (kernel y)^2) / d) := by
  let Δ (y : ℝ) := kernel (y-a) - kernel (y-Real.log d)
  let corr (y : ℝ) := kernel y / Real.sqrt d
  have hi : Integrable Δ := (kernel_integrable.comp_sub_right a).sub
    (kernel_integrable.comp_sub_right _)
  have hc : Integrable corr := kernel_integrable.div_const _
  have hΔ (y : ℝ) : |Δ y| ≤ 1 := by
    apply abs_le.mpr
    dsimp [Δ]
    constructor <;> linarith [kernel_nonneg (y-a), kernel_le_one (y-a),
      kernel_nonneg (y-Real.log d), kernel_le_one (y-Real.log d)]
  have hA : Integrable (fun y => (Δ y)^2) := by
    apply hi.norm.mono' (hi.1.pow 2)
    exact ae_of_all _ fun y => by
      change ‖(Δ y)^2‖ ≤ ‖Δ y‖
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← sq_abs, pow_two]
      exact mul_le_of_le_one_right (abs_nonneg _) (hΔ y)
  have hcorr (y : ℝ) : (corr y)^2 = (kernel y)^2 / (d:ℝ) := by
    change (kernel y / Real.sqrt d)^2 = (kernel y)^2 / (d : ℝ)
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hB : Integrable (fun y => (corr y)^2) := by
    simp_rw [hcorr]
    exact kernel_square_integrable.div_const _
  have hpos (y : ℝ) : (Δ y + corr y)^2 ≤ 2*((Δ y)^2+(corr y)^2) := by
    nlinarith [sq_nonneg (Δ y - corr y)]
  have hAB := (hA.add hB).const_mul (2:ℝ)
  have hleft : Integrable (fun y => (Δ y + corr y)^2) := by
    apply hAB.mono' ((hi.add hc).1.pow 2)
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpos y)
  have he (y : ℝ) : kernel (y-a) - legalRow d y = Δ y + corr y := by
    rw [legalRow, scaled_atom_eq_translate d hd]
    dsimp only [Δ, corr]
    ring
  simp_rw [he]
  calc
    _ ≤ ∫ y, 2*((Δ y)^2+(corr y)^2) := integral_mono hleft hAB hpos
    _ = 2*((∫ y, (Δ y)^2) + (∫ y, (kernel y)^2) / d) := by
      rw [integral_const_mul, integral_add hA hB]
      simp_rw [hcorr]
      rw [integral_div]
    _ ≤ _ := by gcongr; exact two_shift_L2_sq a _

end RiemannResearch.RH.Pareto.PalmTranslate
