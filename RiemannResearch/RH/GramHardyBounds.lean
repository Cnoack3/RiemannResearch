import RiemannResearch.RH.GramResidueBounds

/-! Finite Hardy domination of the actual normalized Pareto-residue synthesis.
The square estimate is uniform in the cutoff and yields a norm-four operator
on completion. Classical Hardy bounds are the repository's finite prefix and
adjoint inequalities. -/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.RawResidueBounds
open RiemannResearch.Analysis.DiscretePrefixHardy
open RiemannResearch.Analysis.DiscreteTailHardy

/-- Matrix in positive physical sites and positive conductors, including the
zero column at conductor one. The value at site zero is set to zero. -/
def rawMatrix (m d : ℕ) : ℝ :=
  if hd : 0 < d then if 0 < m then normalizedResidueHilbert d hd (m - 1) else 0 else 0

theorem rawMatrix_envelope {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    |rawMatrix m d| ≤ 1 / max (m : ℝ) (d : ℝ) := by
  have hm' : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ m from hm)
  simpa only [rawMatrix, dif_pos hd, if_pos hm, hm'] using
    column_coordinate_le_max d hd (m - 1)

private theorem row_le_hardy_pair (a : ℕ → ℝ) (T m : ℕ)
    (hm : m ∈ Finset.Icc 1 T) :
    |∑ d ∈ Finset.Icc 1 T, a d * rawMatrix m d| ≤
      prefixSum (fun d => |a d|) m / (m : ℝ) +
        ∑ d ∈ Finset.Icc m T, |a d| / (d : ℝ) := by
  classical
  have hm' := Finset.mem_Icc.mp hm
  have hp : (Finset.Icc 1 T).filter (fun d => d ≤ m) = Finset.Icc 1 m := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hq : (Finset.Icc 1 T).filter (fun d => m ≤ d) = Finset.Icc m T := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 T, |a d * rawMatrix m d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 T,
        ((if d ≤ m then |a d| / (m : ℝ) else 0) +
         (if m ≤ d then |a d| / (d : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Finset.mem_Icc.mp hd
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (rawMatrix_envelope hm'.1 hd'.1) (abs_nonneg _)).trans
      by_cases h : d ≤ m
      · have hR : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
        rw [max_eq_left hR, if_pos h, mul_one_div]
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · have hh : m ≤ d := Nat.le_of_lt (Nat.lt_of_not_ge h)
        have hR : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hh
        simp only [max_eq_right hR, if_neg h, if_pos hh, zero_add, mul_one_div, le_refl]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [← Finset.sum_filter, hp, hq, prefixSum, Finset.sum_div]

/-- Norm-four synthesis bound, squared, uniformly on all finite principal
sections of the concrete raw residue matrix. -/
theorem finite_raw_synthesis_energy (a : ℕ → ℝ) (T : ℕ) :
    (∑ m ∈ Finset.Icc 1 T, (∑ d ∈ Finset.Icc 1 T, a d * rawMatrix m d) ^ 2) ≤
      16 * ∑ d ∈ Finset.Icc 1 T, a d ^ 2 := by
  let p := fun m : ℕ => prefixSum (fun d => |a d|) m / (m : ℝ)
  let q := fun m : ℕ => ∑ d ∈ Finset.Icc m T, |a d| / (d : ℝ)
  have hp : (∑ m ∈ Finset.Icc 1 T, p m ^ 2) ≤ 4 * ∑ d ∈ Finset.Icc 1 T, a d ^ 2 := by
    simpa only [p, sq_abs] using finite_hardy_sq (fun d => |a d|) T
  have hq : (∑ m ∈ Finset.Icc 1 T, q m ^ 2) ≤ 4 * ∑ d ∈ Finset.Icc 1 T, a d ^ 2 := by
    have ht := finite_adjoint_hardy_sq (fun d => |a d| / (d : ℝ)) T
    have he : (∑ d ∈ Finset.Icc 1 T, ((d : ℝ) * (|a d| / (d : ℝ))) ^ 2) =
        ∑ d ∈ Finset.Icc 1 T, a d ^ 2 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1).ne'
      rw [show (d : ℝ) * (|a d| / (d : ℝ)) = |a d| by field_simp]
      exact sq_abs _
    rw [he] at ht
    exact ht
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 T, (2 * p m ^ 2 + 2 * q m ^ 2) := by
      apply Finset.sum_le_sum
      intro m hm
      have h₁ : 0 ≤ p m := div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (Nat.cast_nonneg _)
      have h₂ : 0 ≤ q m := Finset.sum_nonneg (fun d _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      have hs := (sq_le_sq₀ (abs_nonneg _) (add_nonneg h₁ h₂)).mpr (row_le_hardy_pair a T m hm)
      rw [sq_abs] at hs
      nlinarith only [hs, sq_nonneg (p m - q m)]
    _ = 2 * (∑ m ∈ Finset.Icc 1 T, p m ^ 2) + 2 * (∑ m ∈ Finset.Icc 1 T, q m ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by linarith only [hp, hq]

end RiemannResearch.RH.Pareto.RawResidueBounds
