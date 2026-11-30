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

/-- At full truncation, m times the inverse prefix has its exact Möbius coefficients through R. -/
theorem mollifier_prefix_eq_moebius (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D R n : ℕ} (hlen : ∀ d, D < d → m d = 0) (hR : n ≤ R) :
    (m * inverseMiddleBlock (detectorInverse m hm) 0 R) n =
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) n := by
  by_cases h0 : n = 0
  · simp [h0]
  · exact mollifier_middle_eq_moebius m hm hlen (by simpa using Nat.pos_of_ne_zero h0) hR

/-- A length-D mollifier acts as the identity at n if n has no nontrivial divisor through D. -/
theorem mollifier_mul_apply_rough (m a : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D n : ℕ} (hlen : ∀ d, D < d → m d = 0) (hn : n ≠ 0)
    (hrough : ∀ d, d ∣ n → d ≤ D → d = 1) : (m * a) n = a n := by
  rw [ArithmeticFunction.mul_apply]
  have hmem : (1, n) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul n, hn⟩
  have hsum : ∑ de ∈ n.divisorsAntidiagonal, m de.1 * a de.2 = m 1 * a n := by
    apply Finset.sum_eq_single (1, n)
    · rintro ⟨d,e⟩ hd hne
      have heq : d * e = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
      have hD : D < d := by
        by_contra! hsmall
        have hd1 := hrough d ⟨e, heq.symm⟩ hsmall
        subst d
        have he : e = n := by simpa using heq
        exact hne (by simp [he])
      simp [hlen d hD]
    · exact fun hout => (hout hmem).elim
  simpa [hm] using hsum

/-- On a D-rough index the true inverse agrees with μ, including at the lower interface. -/
theorem detectorInverse_apply_rough (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D n : ℕ} (hlen : ∀ d, D < d → m d = 0) (hn : n ≠ 0)
    (hrough : ∀ d, d ∣ n → d ≤ D → d = 1) :
    detectorInverse m hm n = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) n := by
  rw [← mollifier_mul_apply_rough m (detectorInverse m hm) hm hlen hn hrough, mollifier_mul_detectorInverse]

/-- On every D-rough index the middle product is precisely the restricted Möbius coefficient. -/
theorem mollifier_middle_apply_rough (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D U R n : ℕ} (hlen : ∀ d, D < d → m d = 0) (hn : n ≠ 0)
    (hrough : ∀ d, d ∣ n → d ≤ D → d = 1) :
    (m * inverseMiddleBlock (detectorInverse m hm) U R) n =
      (if U < n ∧ n ≤ R then (ArithmeticFunction.moebius : ArithmeticFunction ℂ) n else 0) := by
  rw [mollifier_mul_apply_rough m _ hm hlen hn hrough]
  change (if U < n ∧ n ≤ R then detectorInverse m hm n else 0) = _
  rw [detectorInverse_apply_rough m hm hlen hn hrough]

/-- The actual inverse coefficient at each prime beyond the mollifier is exactly minus one. -/
theorem detectorInverse_apply_large_prime (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D p : ℕ} (hlen : ∀ d, D < d → m d = 0) (hp : p.Prime) (hD : D < p) :
    detectorInverse m hm p = -1 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f p) (mollifier_mul_detectorInverse m hm)
  change (m * detectorInverse m hm) p = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) p at h
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => m d * detectorInverse m hm e),
    hp.sum_divisors, ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime hp] at h
  simpa [hlen p hD, hm] using h

/-- A mollifier of length D vanishes at every multiple of a prime greater than D. -/
private theorem mollifier_zero_of_large_dvd (m : ArithmeticFunction ℂ) {D p d : ℕ}
    (hlen : ∀ k, D < k → m k = 0) (hD : D < p) (hd : p ∣ d) : m d = 0 := by
  by_cases h0 : d = 0
  · simp [h0]
  · exact hlen d (lt_of_lt_of_le hD (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd))

/-- Inverting the finite mollifier introduces no prime factor larger than its length. -/
theorem mollifier_inverse_zero_of_large_prime (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D p : ℕ} (hlen : ∀ k, D < k → m k = 0) (hp : p.Prime) (hD : D < p)
    {n : ℕ} (hn : p ∣ n) :
    ArithmeticFunction.dirichletInverse m (hm.symm ▸ invertibleOne) n = 0 := by
  change ArithmeticFunction.dirichletInverseFun m (hm.symm ▸ invertibleOne) n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · simp [hn0]
    have hn1 : n ≠ 1 := by
      intro he
      exact hp.ne_one (Nat.dvd_one.mp (he ▸ hn))
    rw [ArithmeticFunction.dirichletInverseFun_apply_ne _ _ hn0 hn1]
    suffices hz : ∑ d ∈ n.properDivisors, m (n / d) *
        ArithmeticFunction.dirichletInverseFun m (hm.symm ▸ invertibleOne) d = 0 by
      rw [hz, mul_zero]
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    have hpProd : p ∣ n / d * d := by rwa [Nat.div_mul_cancel hdvd]
    rcases hp.dvd_mul.mp hpProd with hquot | hp_d
    · rw [mollifier_zero_of_large_dvd m hlen hD hquot, zero_mul]
    · rw [ih d hlt hp_d, mul_zero]

private theorem large_prime_square_right {p n : ℕ} (hp : p.Prime)
    {de : ℕ × ℕ} (hd : de ∈ n.divisorsAntidiagonal)
    (hn : p ^ 2 ∣ n) (hleft : ¬p ∣ de.1) : p ^ 2 ∣ de.2 := by
  apply ((hp.coprime_iff_not_dvd.mpr hleft).pow_left 2).dvd_of_dvd_mul_left
  rwa [(Nat.mem_divisorsAntidiagonal.mp hd).1]

/-- At any scale, the true inverse has no coefficient divisible by the square of a prime
larger than the mollifier length. -/
theorem detectorInverse_zero_of_large_prime_sq (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D p n : ℕ} (hlen : ∀ k, D < k → m k = 0) (hp : p.Prime) (hD : D < p)
    (hn : p ^ 2 ∣ n) : detectorInverse m hm n = 0 := by
  rw [detectorInverse, ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro de hd
  by_cases hleft : p ∣ de.1
  · rw [mollifier_inverse_zero_of_large_prime m hm hlen hp hD hleft, zero_mul]
  · have hright := large_prime_square_right hp hd hn hleft
    have hnsq : ¬Squarefree de.2 := by
      intro hsq
      exact hp.prime.not_isUnit (hsq p (by simpa [pow_two] using hright))
    rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    simp

/-- The square obstruction survives truncation on both interfaces, for every U and R. -/
theorem mollifier_middle_zero_of_large_prime_sq (m : ArithmeticFunction ℂ) (hm : m 1 = 1)
    {D p n : ℕ} (hlen : ∀ k, D < k → m k = 0) (hp : p.Prime) (hD : D < p)
    (hn : p ^ 2 ∣ n) (U R : ℕ) :
    (m * inverseMiddleBlock (detectorInverse m hm) U R) n = 0 := by
  rw [mollifier_mul_middle_apply]
  apply Finset.sum_eq_zero
  intro de hd
  by_cases hleft : p ∣ de.1
  · simp [mollifier_zero_of_large_dvd m hlen hD hleft]
  · have hright := large_prime_square_right hp hd hn hleft
    simp [detectorInverse_zero_of_large_prime_sq m hm hlen hp hD hright]

end RiemannResearch.Analysis.InghamInverse
