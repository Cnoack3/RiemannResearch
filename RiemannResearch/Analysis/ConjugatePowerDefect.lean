import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.DiskPowerDetection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A two-index obstruction for conjugate power sums

For the real trace U(m) of a finite family and its conjugate, the difference
U(m)^2 - U(2m) is a power sum over ordered pairs of distinct *indices*.
Taking real parts lets us keep one representative of each pair of conjugate products.
We pad the deleted diagonal by zeros, which do not affect positive powers.

The resulting family has at most 2 N² entries. The product of a point with
its conjugate survives even if the original point is real or repeated.
-/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.Analysis.ConjugatePowerDefect
open DiskPowerDetection

variable {ι : Type*} [Fintype ι]

/-- The same-sign pairs omit the diagonal. The opposite-sign pairs keep it. -/
def products [DecidableEq ι] (z : ι → ℂ) : (ι × ι) ⊕ (ι × ι) → ℂ
  | .inl (a,b) => if a = b then 0 else z a * z b
  | .inr (a,b) => z a * conj (z b)

/-- Exact ordered-pair identity after folding by conjugation. -/
theorem products_identity [DecidableEq ι] (z : ι → ℂ) {m : ℕ} (hm : 0 < m) :
    2 * (∑ j, (products z j ^ m).re) =
      (2 * ∑ j, (z j ^ m).re)^2 - 2 * (∑ j, (z j ^ (2*m)).re) := by
  have he (a b : ι) :
      (products z (.inl (a,b)) ^ m).re + (products z (.inr (a,b)) ^ m).re =
        2 * (z a ^ m).re * (z b ^ m).re -
          (if a = b then (z a ^ (2*m)).re else 0) := by
    by_cases h : a = b
    · subst b
      rw [two_mul m, pow_add]
      simp only [products, if_true, zero_pow hm.ne', Complex.zero_re, zero_add,
        mul_pow, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [products, if_neg h, mul_pow, ← map_pow, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← Finset.sum_add_distrib, he, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- A unit error at each of the two readings still permits a strict violation. -/
private theorem robust {N X u v p q : ℝ} (hn : 0 ≤ N) (hx : 100 * (N + 1) < X)
    (hu : |u| ≤ 2 * N * X) (hv : X ^ 2 / 2 < u ^ 2 - v)
    (hp : |p - u| ≤ 1) (hq : |q - v| ≤ 1) : q < p^2 := by
  have he : |(p - u) * u| ≤ 2 * N * X := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans hu
  have hx1 : 1 < X := by linarith only [hx, hn]
  have hsmall : 8 * N + 2 < X := by linarith only [hx, hn]
  have hslack : 4 * N * X + 1 < X^2 / 2 := by
    linarith only [hx1, mul_lt_mul_of_pos_right hsmall (zero_lt_one.trans hx1)]
  linarith only [hslack, hv, (abs_le.mp hq).2, (abs_le.mp he).1, sq_nonneg (p - u)]

/-- The same detecting exponent works for every perturbation at m and 2m.
Only the values at these two indices enter the conclusion. -/
theorem power_defect (z : ι → ℂ) (i : ι)
    (hi : 100 * ((Fintype.card ι : ℝ) + 1) < ‖z i‖) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 * (Fintype.card ι)^2 ∧
      ∀ P : ℕ → ℝ, |P m - 2 * (∑ j, (z j ^ m).re)| ≤ 1 →
        |P (2*m) - 2 * (∑ j, (z j ^ (2*m)).re)| ≤ 1 → P (2*m) < (P m)^2 := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖)
    (show (Finset.univ : Finset ι).Nonempty from ⟨i,Finset.mem_univ _⟩)
  let R := ‖z a‖
  have hg : 100 * ((Fintype.card ι : ℝ) + 1) < R := hi.trans_le (ha i (Finset.mem_univ i))
  have hp : 1 < R := by linarith only [hg, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hpos : 0 < R := zero_lt_one.trans hp
  let w := fun j => z j / (R : ℂ)
  have hw (j : ι) : ‖w j‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact (div_le_one hpos).mpr (ha j (Finset.mem_univ j))
  have hunit : ‖w a‖ = 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact div_self hpos.ne'
  have hd (j : (ι × ι) ⊕ (ι × ι)) : ‖products w j‖ ≤ 1 := by
    rcases j with ⟨b,c⟩ | ⟨b,c⟩
    · by_cases h : b = c
      · simp [products, h]
      · rw [products, if_neg h, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw b)).trans (hw c)
    · rw [products, norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw b)).trans (hw c)
  have he : ‖products w (.inr (a,a))‖ = 1 := by
    rw [products, norm_mul, Complex.norm_conj, hunit, one_mul]
  obtain ⟨m,hm,hL,hb⟩ := one_sided_peak (products w) hd (.inr (a,a)) he
  have hM : m ≤ 16 * (Fintype.card ι)^2 := by
    rw [Fintype.card_sum, Fintype.card_prod] at hL
    exact hL.trans (le_of_eq (by ring))
  have hr : 100 * ((Fintype.card ι : ℝ) + 1) < R^m :=
    hg.trans_le (le_self_pow₀ hp.le hm.ne')
  have hs (r : ℕ) : 2 * (∑ j, (z j ^ r).re) = R^r * (2 * ∑ j, (w j ^ r).re) := by
    rw [mul_left_comm (R^r) 2]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hid : z j = (R:ℂ) * w j := by
      dsimp only [w]
      field_simp [show (R:ℂ) ≠ 0 by exact_mod_cast hpos.ne']
    conv_lhs => rw [hid, mul_pow, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hu : |2 * (∑ j, (z j ^ m).re)| ≤ 2 * (Fintype.card ι : ℝ) * R^m := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : ι, R^m := by
        refine Finset.sum_le_sum fun j _ => (Complex.abs_re_le_norm _).trans ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (ha j (Finset.mem_univ j)) m
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hv : (R^m)^2 / 2 <
      (2 * ∑ j, (z j ^ m).re)^2 - 2 * (∑ j, (z j ^ (2*m)).re) := by
    have hdisk : 1 / 2 <
        (2 * ∑ j, (w j ^ m).re)^2 - 2 * (∑ j, (w j ^ (2*m)).re) := by
      rw [← products_identity w hm]
      linarith only [hb]
    rw [hs m, hs (2*m), show R^(2*m) = (R^m)^2 by rw [two_mul m, pow_add, sq], mul_pow]
    linarith only [mul_lt_mul_of_pos_left hdisk (pow_pos (pow_pos hpos m) 2)]
  exact ⟨m, hm, hM, fun _ h₁ h₂ => robust (Nat.cast_nonneg _) hr hu hv h₁ h₂⟩

#print axioms power_defect

end RiemannResearch.Analysis.ConjugatePowerDefect
