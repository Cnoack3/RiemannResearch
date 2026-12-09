import RiemannResearch.RH.GramHardyBounds

/-! A disjoint-block lower bound for the genuine residue matrix. In contrast
with the individual columns, normalized moving blocks have nonvanishing images. -/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.RawResidueBounds

theorem rawMatrix_below_conductor {m d : ℕ} (hm : 0 < m) (hmd : m < d) :
    1 / (2 * (d : ℝ)) ≤ rawMatrix m d := by
  have hd : 0 < d := hm.trans hmd
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnat : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hsite : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hnat
  have hsucc : ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by linarith
  have hroot : 1 / (2 * (m : ℝ)) ≤ Real.sqrt (paretoWeight (m - 1)) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow, one_pow, Real.sq_sqrt (paretoWeight_pos _).le, paretoWeight, hsite, hsucc]
    apply one_div_le_one_div_of_le (mul_pos hmR (by positivity))
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    nlinarith only [mul_nonneg hmR.le (sub_nonneg.mpr hm1), sq_nonneg (m : ℝ)]
  simp only [rawMatrix, dif_pos hd, if_pos hm, column_coordinate_formula, hnat, Nat.mod_eq_of_lt hmd]
  calc
    1 / (2 * (d : ℝ)) = (1 / (2 * (m : ℝ))) * ((m : ℝ) / d) := by
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hroot (by positivity)

/-- Each of M consecutive physical rows sees a response at least one sixth
from the unnormalized unit-coefficient block of M later conductors. -/
theorem block_row_lower (M : ℕ) (hM : 0 < M) {i : ℕ} (hi : i < M) :
    (1 : ℝ) / 6 ≤ ∑ j ∈ Finset.range M, rawMatrix (M + i) (2 * M + j) := by
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  calc
    (1 : ℝ) / 6 = ∑ _j ∈ Finset.range M, 1 / (6 * (M : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hd : 0 < 2 * M + j := by omega
      have hdR : 0 < ((2 * M + j : ℕ) : ℝ) := Nat.cast_pos.mpr hd
      refine le_trans ?_ (rawMatrix_below_conductor (show 0 < M + i by omega)
        (show M + i < 2 * M + j by omega))
      apply one_div_le_one_div_of_le (by positivity)
      have hjR : (j : ℝ) ≤ M := by exact_mod_cast hj'.le
      push_cast
      linarith

theorem block_energy_lower (M : ℕ) (hM : 0 < M) :
    (M : ℝ) / 36 ≤ ∑ i ∈ Finset.range M,
      (∑ j ∈ Finset.range M, rawMatrix (M + i) (2 * M + j)) ^ 2 := by
  calc
    (M : ℝ) / 36 = ∑ _i ∈ Finset.range M, ((1 : ℝ) / 6) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ (by norm_num) (block_row_lower M hM (Finset.mem_range.mp hi)) 2

end RiemannResearch.RH.Pareto.RawResidueBounds
