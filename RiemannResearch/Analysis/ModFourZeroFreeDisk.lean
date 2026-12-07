import RiemannResearch.Analysis.ModFourDilationCertificate
import RiemannResearch.RH.WeilExplicitFormula.ThmE.SeamL

/-!
# A seventeen-dilation certificate for the Dirichlet beta function

The signed coefficients have denominator 32. Two thousand and forty-eight
physical unit cells are certified by integer upper sums, and every remaining
cell is covered by the amplitude estimate on the final reciprocal interval.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.ImprimitiveEuler.ModFourDilation
open RiemannResearch.RH.Burnol RiemannResearch.RH.Burnol.ContinuousNyman
open ModFourTrial (chiFour)

/-- Each pair specifies an integer dilation and its signed numerator. -/
def diskCoefficients : List (ℕ × ℤ) :=
  [(1, 31), (3, 27), (5, -17), (7, 17), (9, 3), (11, 12), (13, -9), (15, -15),
    (17, -7), (19, 8), (21, 14), (23, 5), (29, -2), (31, 4), (33, 4), (37, -7), (39, -5)]

private def blockUnits : ℕ → ℕ
  | 0 => 550857 | 1 => 19469 | 2 => 6142 | 3 => 6767
  | 4 => 2088 | 5 => 2024 | 6 => 1184 | 7 => 1267
  | 8 => 694 | 9 => 581 | 10 => 466 | 11 => 386
  | 12 => 568 | 13 => 332 | 14 => 308 | 15 => 324
  | _ => 0

set_option maxRecDepth 8192 in
private theorem certificate_block (k : ℕ) (hk : k < 16) :
    headUnits diskCoefficients 32 16777216 (128 * k) 128 = blockUnits k := by
  interval_cases k <;> decide +kernel

theorem disk_head_units : headUnits diskCoefficients 32 16777216 0 2048 = 593457 := by
  have split (k : ℕ) : headUnits diskCoefficients 32 16777216 0 (128 * k) =
      ∑ j ∈ Finset.range k, headUnits diskCoefficients 32 16777216 (128 * j) 128 := by
    induction k with
    | zero => simp [headUnits]
    | succ k ih =>
      rw [Nat.mul_succ, headUnits_add, Nat.zero_add, ih, Finset.sum_range_succ]
  calc
    _ = ∑ j ∈ Finset.range 16, headUnits diskCoefficients 32 16777216 (128 * j) 128 := split 16
    _ = ∑ j ∈ Finset.range 16, blockUnits j := Finset.sum_congr rfl fun j hj =>
      certificate_block j (Finset.mem_range.mp hj)
    _ = 593457 := by decide +kernel

theorem disk_error_upper : ‖unitVector - trial diskCoefficients 32‖ ^ 2 ≤
    593457 / 16777216 + (94 / 32) ^ 2 / 2049 := by
  have h := trial_error_le_units diskCoefficients (D := 32) (P := 16777216)
    (by decide) (by decide) 2048
  rw [disk_head_units, show amplitude diskCoefficients 32 = 94 by decide +kernel] at h
  norm_num1 at h ⊢
  exact h

theorem disk_error_lt : ‖unitVector - trial diskCoefficients 32‖ ^ 2 < 1 / 25 :=
  disk_error_upper.trans_lt (by norm_num)

/-- The boundary of the simplified certificate is included because the actual
full squared error is strictly smaller than 1/25. -/
theorem nonzero_on_certified_disk {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1)
    (hd : ‖s‖ ^ 2 ≤ 25 * (2 * s.re - 1)) : chiFour.LFunction s ≠ 0 := by
  intro hz
  have hpos : ∀ p ∈ diskCoefficients, 0 < p.1 := by decide
  have hρ : 0 < ‖s‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by linarith))) 2
  have hf := (trial_zero_floor diskCoefficients 32 hpos hs hs' hz).trans_lt disk_error_lt
  have hh := (div_lt_iff₀ hρ).mp hf
  linarith only [hd, hh]

/-- The disk covers a closed height range uniformly up to the edge of the
right-hand critical strip. -/
theorem nonzero_on_three_quarters_rectangle {s : ℂ} (hs : 3 / 4 ≤ s.re)
    (hs' : s.re < 1) (ht : s.im ^ 2 ≤ 191 / 16) : chiFour.LFunction s ≠ 0 := by
  apply nonzero_on_certified_disk (by linarith : 1 / 2 < s.re) hs'
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith only [ht, hs, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs'.le)]

/-- The primitive functional equation gives the reflected disk at the same height. -/
theorem nonzero_on_reflected_disk {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1 / 2)
    (hd : ‖1 - star s‖ ^ 2 ≤ 25 * (1 - 2 * s.re)) : chiFour.LFunction s ≠ 0 := by
  intro hz
  have h := Zeta23.ThmE.L_reflect_zero (by decide : 1 < 4) ModFourTrial.chiFour_isPrimitive
    s ⟨hz, hs, by linarith⟩
  have hr : (1 - star s).re = 1 - s.re := by simp [Complex.star_def]
  apply nonzero_on_certified_disk (s := 1 - star s) (by rw [hr]; linarith)
    (by rw [hr]; linarith) _ h.1
  rw [hr]
  linarith only [hd]

/-- Every nontrivial zero in the certified height range lies strictly between
the quarter and three-quarter lines. -/
theorem zero_in_central_half {s : ℂ} (hz : chiFour.LFunction s = 0) (hs : 0 < s.re)
    (hs' : s.re < 1) (ht : s.im ^ 2 ≤ 191 / 16) : 1 / 4 < s.re ∧ s.re < 3 / 4 := by
  have hr := Zeta23.ThmE.L_reflect_zero (by decide : 1 < 4) ModFourTrial.chiFour_isPrimitive
    s ⟨hz, hs, hs'⟩
  constructor
  · by_contra! hbad
    apply nonzero_on_three_quarters_rectangle (s := 1 - star s) _ _ _ hr.1
    · simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
      linarith
    · simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
      linarith
    · simpa [Complex.star_def] using ht
  · exact lt_of_not_ge fun hbad => nonzero_on_three_quarters_rectangle hbad hs' ht hz

theorem nonzero_at_three_quarters_three :
    chiFour.LFunction ((3 / 4 : ℂ) + 3 * Complex.I) ≠ 0 := by
  apply nonzero_on_three_quarters_rectangle <;>
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

#print axioms disk_error_upper
#print axioms nonzero_on_three_quarters_rectangle
end RiemannResearch.ImprimitiveEuler.ModFourDilation
