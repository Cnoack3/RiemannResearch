import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.Basic

/-! # The arithmetic coefficients of the middle inverse block

For a normalized finite mollifier `m`, the Dirichlet inverse of `ζ * m`
is `m⁻¹ * μ`. Restricting this same inverse to `U < e ≤ R` preserves μ
on the complete product interval `D * U < n ≤ R` when `m` has length D.
The two interfaces retain their exact finite convolution sums.
-/

noncomputable section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction

namespace RiemannResearch.Analysis.InghamInverse

/-- The actual inverse of the Dirichlet convolution of zeta with the normalized mollifier. -/
def detectorInverse (m : ArithmeticFunction ℂ) (hm : m 1 = 1) : ArithmeticFunction ℂ :=
  ArithmeticFunction.dirichletInverse m (hm.symm ▸ invertibleOne) *
    (ArithmeticFunction.moebius : ArithmeticFunction ℂ)

theorem mollifier_mul_detectorInverse (m : ArithmeticFunction ℂ) (hm : m 1 = 1) :
    m * detectorInverse m hm = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
  unfold detectorInverse
  rw [← mul_assoc, ArithmeticFunction.self_mul_dirichletInverse, one_mul]

theorem detectorInverse_is_inverse (m : ArithmeticFunction ℂ) (hm : m 1 = 1) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * m) * detectorInverse m hm = 1 := by
  rw [mul_assoc, mollifier_mul_detectorInverse, ArithmeticFunction.coe_zeta_mul_coe_moebius]

/-- The coefficient function of the same inverse restricted to the middle interval. -/
def inverseMiddleBlock (q : ArithmeticFunction ℂ) (U R : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun e => if U < e ∧ e ≤ R then q e else 0, by simp⟩

/-- Signed finite coefficient at either interface or anywhere in the full product. -/
theorem mollifier_mul_middle_apply (m q : ArithmeticFunction ℂ) (U R n : ℕ) :
    (m * inverseMiddleBlock q U R) n =
      ∑ de ∈ n.divisorsAntidiagonal, m de.1 * (if U < de.2 ∧ de.2 ≤ R then q de.2 else 0) := by
  rfl

private theorem right_factor_le {n : ℕ} {de : ℕ × ℕ} (hd : de ∈ n.divisorsAntidiagonal) :
    de.2 ≤ n := by
  obtain ⟨heq, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨de.1, by simpa [Nat.mul_comm] using heq.symm⟩

theorem mollifier_middle_zero_below (m q : ArithmeticFunction ℂ) {U R n : ℕ} (hn : n ≤ U) :
    (m * inverseMiddleBlock q U R) n = 0 := by
  rw [mollifier_mul_middle_apply]
  apply Finset.sum_eq_zero
  intro de hd
  have he : ¬ (U < de.2 ∧ de.2 ≤ R) := fun h => (not_lt_of_ge ((right_factor_le hd).trans hn)) h.1
  simp [he]

theorem mollifier_middle_zero_above (m q : ArithmeticFunction ℂ) {D U R n : ℕ}
    (hlen : ∀ d, D < d → m d = 0) (hn : D * R < n) :
    (m * inverseMiddleBlock q U R) n = 0 := by
  rw [mollifier_mul_middle_apply]
  apply Finset.sum_eq_zero
  intro de hd
  by_cases hb : U < de.2 ∧ de.2 ≤ R
  · have hlarge : D < de.1 := by
      by_contra! hsmall
      have hprod := Nat.mul_le_mul hsmall hb.2
      rw [(Nat.mem_divisorsAntidiagonal.mp hd).1] at hprod
      exact hn.not_ge hprod
    simp [hlen de.1 hlarge]
  · simp [hb]

/-- The middle product has exactly the Möbius coefficients on its entire interior. -/
theorem mollifier_middle_eq_moebius (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D U R n : ℕ} (hlen : ∀ d, D < d → m d = 0) (hlo : D * U < n) (hhi : n ≤ R) :
    (m * inverseMiddleBlock (detectorInverse m hm) U R) n =
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) n := by
  calc
    _ = (m * detectorInverse m hm) n := by
      rw [mollifier_mul_middle_apply, ArithmeticFunction.mul_apply]
      apply Finset.sum_congr rfl
      intro de hd
      by_cases hmD : de.1 ≤ D
      · have hU : U < de.2 := by
          by_contra! he
          have hprod := Nat.mul_le_mul hmD he
          rw [(Nat.mem_divisorsAntidiagonal.mp hd).1] at hprod
          exact hlo.not_ge hprod
        simp [hU, (right_factor_le hd).trans hhi]
      · simp [hlen de.1 (lt_of_not_ge hmD)]
    _ = _ := by rw [mollifier_mul_detectorInverse]

/-- The detector's finite Möbius mollifier, with weight w at conductor n.
Use w(n)=f(log n / log S) for the physical taper. -/
def taperedMobiusMollifier (D : ℕ) (w : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ≤ D then (ArithmeticFunction.moebius n : ℂ) * w n else 0, by simp⟩

theorem taperedMobiusMollifier_one {D : ℕ} (hD : 1 ≤ D) {w : ℕ → ℂ} (hw : w 1 = 1) :
    taperedMobiusMollifier D w 1 = 1 := by
  change (if 1 ≤ D then (ArithmeticFunction.moebius 1 : ℂ) * w 1 else 0) = 1
  simp [hD, hw, ArithmeticFunction.moebius_apply_one]

theorem taperedMobiusMollifier_support (D : ℕ) (w : ℕ → ℂ) {d : ℕ} (hd : D < d) :
    taperedMobiusMollifier D w d = 0 := by
  change (if d ≤ D then _ else 0) = 0
  simp [not_le.mpr hd]

theorem tapered_middle_eq_moebius {D U R n : ℕ} (hD : 1 ≤ D)
    {w : ℕ → ℂ} (hw : w 1 = 1) (hlo : D * U < n) (hhi : n ≤ R) :
    (taperedMobiusMollifier D w * inverseMiddleBlock
      (detectorInverse (taperedMobiusMollifier D w) (taperedMobiusMollifier_one hD hw)) U R) n =
        (ArithmeticFunction.moebius : ArithmeticFunction ℂ) n :=
  mollifier_middle_eq_moebius _ _ (fun _ hd => taperedMobiusMollifier_support D w hd) hlo hhi

end RiemannResearch.Analysis.InghamInverse
