/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicInverseConvolution
import RiemannResearch.Analysis.DyadicInverseMiddleCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RiemannResearch.Analysis.DivisorCountSubpower

/-! # Uniform pointwise bound for the actual finite detector inverse

The Möbius plateau forces each nontrivial term in the inverse recurrence to
reduce the remaining index by a factor of at least `X`. Iteration through
a fixed height exponent costs a fixed power of the ordinary divisor count.
This supplies the coefficient estimate used by the product-fiber fourth
moment in `RiemannResearch/RH/MiddleSparseOrderTwo.md`.
-/

noncomputable section
open scoped BigOperators
open ArithmeticFunction
namespace RiemannResearch.Analysis.InghamInverse

private def divisorBase (n : ℕ) : ℝ := ((n.divisors.card : ℝ) + 1) ^ 2 + 1

private theorem divisorBase_mono {a n : ℕ} (hn : n ≠ 0) (h : a ∣ n) :
    divisorBase a ≤ divisorBase n := by
  have hc : (a.divisors.card : ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn h)
  unfold divisorBase
  gcongr

private theorem unit_norm_le_one (n : ℕ) : ‖(1 : ArithmeticFunction ℂ) n‖ ≤ 1 := by
  rw [ArithmeticFunction.one_apply]
  split_ifs <;> simp

/-- The plateau bounds the number of factors that can contribute at a fixed index. -/
theorem inverse_pointwise_of_plateau_recurrence (v q : ArithmeticFunction ℂ) (X : ℕ)
    (hrec : q + v * q = 1)
    (hplateau : ∀ a < X, v a = 0)
    (hv : ∀ a, ‖v a‖ ≤ (a.divisors.card : ℝ) + 1)
    (j n : ℕ) (hn : n ≠ 0) (hlim : n < X ^ j) :
    ‖q n‖ ≤ (((n.divisors.card : ℝ) + 1) ^ 2 + 1) ^ j := by
  change ‖q n‖ ≤ divisorBase n ^ j
  induction j generalizing n with
  | zero => simp at hlim; omega
  | succ j ih =>
    have hbase : 1 ≤ divisorBase n := by
      unfold divisorBase
      linarith [sq_nonneg ((n.divisors.card : ℝ) + 1)]
    have hpower : 1 ≤ divisorBase n ^ j := one_le_pow₀ hbase
    have hnorm (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) :
        ‖v p.1 * q p.2‖ ≤ ((n.divisors.card : ℝ) + 1) * divisorBase n ^ j := by
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      by_cases hsmall : p.1 < X
      · rw [hplateau _ hsmall, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (by positivity)
      have h0 : p.2 ≠ 0 := by intro h; simp [h] at hprod; exact hn hprod.symm
      have hlt : p.2 < X ^ j := by
        by_contra! h
        have hpge := Nat.mul_le_mul (Nat.le_of_not_gt hsmall) h
        rw [pow_succ, Nat.mul_comm (X ^ j) X] at hlim
        exact (Nat.not_lt_of_ge (hprod ▸ hpge)) hlim
      have hleft : p.1 ∣ n := ⟨p.2, hprod.symm⟩
      have hright : p.2 ∣ n := ⟨p.1, by simpa [mul_comm] using hprod.symm⟩
      have hc : (p.1.divisors.card : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn hleft)
      rw [norm_mul]
      apply mul_le_mul (le_trans (hv _) (by linarith)) _ (norm_nonneg _) (by positivity)
      exact (ih _ h0 hlt).trans (pow_le_pow_left₀ (by unfold divisorBase; positivity)
        (divisorBase_mono hn hright) j)
    have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
      rw [← Nat.map_div_right_divisors]; simp
    have hmul : ‖(v * q) n‖ ≤ (n.divisors.card : ℝ) *
        (((n.divisors.card : ℝ) + 1) * divisorBase n ^ j) := by
      rw [ArithmeticFunction.mul_apply]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hnorm).trans (by
        simp [hcard]))
    have hq : q n = (1 : ArithmeticFunction ℂ) n - (v * q) n := by
      have h := congrArg (fun a : ArithmeticFunction ℂ => a n) hrec
      change q n + (v * q) n = _ at h
      exact eq_sub_of_add_eq h
    rw [hq]
    refine (norm_sub_le _ _).trans ((add_le_add (unit_norm_le_one _) hmul).trans ?_)
    rw [pow_succ]
    change 1 + _ ≤ divisorBase n ^ j * (((n.divisors.card : ℝ) + 1) ^ 2 + 1)
    have hc : 0 ≤ (n.divisors.card : ℝ) := by positivity
    nlinarith [mul_nonneg hc (le_trans (by norm_num : (0:ℝ) ≤ 1) hpower)]

/-- Instantiation with the Möbius coefficients and the mollifier's exact inverse identity. -/
theorem inverse_pointwise_mobius_plateau (m q : ArithmeticFunction ℂ) (X : ℕ)
    (hmq : m * q = (ArithmeticFunction.moebius : ArithmeticFunction ℂ))
    (hplateau : ∀ a < X, m a = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) a)
    (hm : ∀ a, ‖m a‖ ≤ 1) (j n : ℕ) (hn : n ≠ 0) (hlim : n < X ^ j) :
    ‖q n‖ ≤ (((n.divisors.card : ℝ) + 1) ^ 2 + 1) ^ j := by
  let z : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  let v : ArithmeticFunction ℂ := z * m - 1
  have hz : z * (ArithmeticFunction.moebius : ArithmeticFunction ℂ) = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  have hrec : q + v * q = 1 := by
    dsimp [v]
    rw [sub_mul, one_mul, mul_assoc, hmq, hz]
    abel
  have hgap (a : ℕ) (ha : a < X) : v a = 0 := by
    have hh : (z * m) a = (z * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) a := by
      dsimp only [z]
      rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_apply]
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hdvd, ha0⟩ := Nat.mem_divisors.mp hd
      exact hplateau d (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd) ha)
    change (z * m) a - (1 : ArithmeticFunction ℂ) a = 0
    rw [hh, hz, sub_self]
  have hbound (a : ℕ) : ‖v a‖ ≤ (a.divisors.card : ℝ) + 1 := by
    change ‖(z * m) a - (1 : ArithmeticFunction ℂ) a‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ?_ (unit_norm_le_one _))
    dsimp only [z]
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun d _ => hm d)).trans (by simp))
  exact inverse_pointwise_of_plateau_recurrence v q X hrec hgap hbound j n hn hlim

/-- A fixed convolution depth costs a fixed power of the ordinary divisor count. -/
theorem inverse_le_divisor_power (m q : ArithmeticFunction ℂ) (X : ℕ)
    (hmq : m * q = (ArithmeticFunction.moebius : ArithmeticFunction ℂ))
    (hplateau : ∀ a < X, m a = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) a)
    (hm : ∀ a, ‖m a‖ ≤ 1) (j n : ℕ) (hn : n ≠ 0) (hlim : n < X ^ j) :
    ‖q n‖ ≤ (5 : ℝ) ^ j * (n.divisors.card : ℝ) ^ (2 * j) := by
  have hd : 1 ≤ (n.divisors.card : ℝ) := by
    have hpos : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
    exact_mod_cast (show 1 ≤ n.divisors.card from hpos)
  have hbase : ((n.divisors.card : ℝ) + 1) ^ 2 + 1 ≤ 5 * (n.divisors.card : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ (n.divisors.card : ℝ) from by positivity)]
  calc
    ‖q n‖ ≤ _ := inverse_pointwise_mobius_plateau m q X hmq hplateau hm j n hn hlim
    _ ≤ (5 * (n.divisors.card : ℝ) ^ 2) ^ j := pow_le_pow_left₀ (by positivity) hbase j
    _ = _ := by rw [mul_pow, pow_mul]

/-- A plateau through the floor of S^plateauExp gives the required bounded depth
for every coefficient through S as soon as plateauExp * j ≥ 1. -/
theorem index_lt_plateau_power_of_height (S plateauExp : ℝ) (j n : ℕ)
    (hS : 1 ≤ S) (hj : 0 < j) (hdepth : 1 ≤ plateauExp * (j : ℝ)) (hn : (n : ℝ) ≤ S) :
    n < (⌊S ^ plateauExp⌋₊ + 1) ^ j := by
  have hpos : 0 ≤ S := by linarith
  have hfloor : S ^ plateauExp < (⌊S ^ plateauExp⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlarge : S ≤ (S ^ plateauExp) ^ j := by
    rw [← Real.rpow_mul_natCast hpos]
    simpa using Real.rpow_le_rpow_of_exponent_le hS hdepth
  have hstrict := pow_lt_pow_left₀ hfloor (Real.rpow_nonneg hpos plateauExp) hj.ne'
  exact_mod_cast (lt_of_le_of_lt (hn.trans hlarge) hstrict)

/-- The only asymptotic input beyond the exact plateau and inverse identities is the
ordinary divisor-count bound. The constant here is uniform in the cutoff and coefficients. -/
theorem inverse_subpower_of_divisor_bound
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η)
    (j : ℕ) (hj : 0 < j) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m q : ArithmeticFunction ℂ) (X n : ℕ), n ≠ 0 → n < X ^ j →
      m * q = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) →
      (∀ a < X, m a = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) a) →
      (∀ a, ‖m a‖ ≤ 1) → ‖q n‖ ≤ C * (n : ℝ) ^ ε := by
  let k : ℕ := 2 * j
  have hk : 0 < k := by dsimp [k]; omega
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C, hC, hCb⟩ := hdiv (ε / k) (div_pos hε hkr)
  refine ⟨5 ^ j * C ^ k, by positivity, ?_⟩
  intro m q X n hn hlim hmq hplateau hm
  have hb := inverse_le_divisor_power m q X hmq hplateau hm j n hn hlim
  change ‖q n‖ ≤ (5 : ℝ) ^ j * (n.divisors.card : ℝ) ^ k at hb
  have hr : ((n : ℝ) ^ (ε / (k : ℝ))) ^ k = (n : ℝ) ^ ε := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (n : ℝ)), div_mul_cancel₀ ε hkr.ne']
  calc
    ‖q n‖ ≤ _ := hb
    _ ≤ (5 : ℝ) ^ j * (C * (n : ℝ) ^ (ε / k)) ^ k := by
      gcongr
      exact hCb n hn
    _ = _ := by rw [mul_pow, hr, mul_assoc]

private theorem taper_eq_moebius_below {D X : ℕ} {w : ℕ → ℂ} (hXD : X ≤ D + 1)
    (hplateau : ∀ a < X, w a = 1) : ∀ a < X,
      taperedMobiusMollifier D w a = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) a := by
  intro a ha
  change (if a ≤ D then (ArithmeticFunction.moebius a : ℂ) * w a else 0) =
    (ArithmeticFunction.moebius a : ℂ)
  rw [if_pos (by omega), hplateau _ ha, mul_one]

/-- Coefficientwise bound for the actual tapered Möbius mollifier. -/
theorem taper_norm_le_one (D : ℕ) {w : ℕ → ℂ} (hw : ∀ a, ‖w a‖ ≤ 1) (a : ℕ) :
    ‖taperedMobiusMollifier D w a‖ ≤ 1 := by
  change ‖if a ≤ D then (ArithmeticFunction.moebius a : ℂ) * w a else 0‖ ≤ 1
  split_ifs
  · obtain ⟨hl, hu⟩ := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := a))
    have hcases : ArithmeticFunction.moebius a = -1 ∨
        ArithmeticFunction.moebius a = 0 ∨ ArithmeticFunction.moebius a = 1 := by omega
    have ha : ‖(ArithmeticFunction.moebius a : ℂ)‖ ≤ 1 := by
      rcases hcases with h | h | h <;> norm_num [h]
    rw [norm_mul]
    simpa using mul_le_mul ha (hw a) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  · simp

/-- Normalized bounded tapers with a common Möbius plateau have a uniform pointwise
divisor-power majorant for their actual inverse coefficients. -/
theorem tapered_detector_inverse_le_divisor_power (D X j n : ℕ) (w : ℕ → ℂ)
    (hD : 1 ≤ D) (hw1 : w 1 = 1) (hXD : X ≤ D + 1)
    (hplateau : ∀ a < X, w a = 1) (hw : ∀ a, ‖w a‖ ≤ 1)
    (hn : n ≠ 0) (hlim : n < X ^ j) :
    ‖detectorInverse (taperedMobiusMollifier D w) (taperedMobiusMollifier_one hD hw1) n‖ ≤
      (5 : ℝ) ^ j * (n.divisors.card : ℝ) ^ (2 * j) :=
  inverse_le_divisor_power _ _ X (mollifier_mul_detectorInverse _ _)
    (taper_eq_moebius_below hXD hplateau) (taper_norm_le_one D hw) j n hn hlim

/-- Uniform in the height and in the normalized taper with the specified plateau.
The height condition gives a single fixed convolution depth for all n ≤ S. -/
theorem tapered_detector_inverse_subpower (plateauExp ε : ℝ) (j : ℕ) (hj : 0 < j)
    (hdepth : 1 ≤ plateauExp * (j : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ) (D n : ℕ) (w : ℕ → ℂ) (hD : 1 ≤ D) (hw1 : w 1 = 1),
      1 ≤ S → ⌊S ^ plateauExp⌋₊ ≤ D → (∀ a ≤ ⌊S ^ plateauExp⌋₊, w a = 1) →
      (∀ a, ‖w a‖ ≤ 1) → n ≠ 0 → (n : ℝ) ≤ S →
      ‖detectorInverse (taperedMobiusMollifier D w) (taperedMobiusMollifier_one hD hw1) n‖ ≤
        C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := inverse_subpower_of_divisor_bound divisor_count_subpower j hj ε hε
  refine ⟨C, hC, ?_⟩
  intro S D n w hD hw1 hS hXD hplateau hw hn hnS
  exact h _ _ (⌊S ^ plateauExp⌋₊ + 1) n hn (index_lt_plateau_power_of_height S plateauExp j n hS hj hdepth hnS)
    (mollifier_mul_detectorInverse _ _) (taper_eq_moebius_below (by omega) (fun a ha => hplateau a (by omega)))
    (taper_norm_le_one D hw)

/-- For any fixed positive plateau exponent, every coefficient through S is subpower,
uniformly in the height and the shape of the normalized bounded taper. -/
theorem tapered_detector_inverse_subpower_of_pos (plateauExp ε : ℝ)
    (hplateauExp : 0 < plateauExp) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ) (D n : ℕ) (w : ℕ → ℂ) (hD : 1 ≤ D) (hw1 : w 1 = 1),
      1 ≤ S → ⌊S ^ plateauExp⌋₊ ≤ D → (∀ a ≤ ⌊S ^ plateauExp⌋₊, w a = 1) →
      (∀ a, ‖w a‖ ≤ 1) → n ≠ 0 → (n : ℝ) ≤ S →
      ‖detectorInverse (taperedMobiusMollifier D w) (taperedMobiusMollifier_one hD hw1) n‖ ≤
        C * (n : ℝ) ^ ε := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / plateauExp)
  have hjpos : 0 < (j : ℝ) := (div_pos zero_lt_one hplateauExp).trans hj
  have hdepth : 1 ≤ plateauExp * (j : ℝ) := by
    simpa [mul_comm] using ((div_lt_iff₀ hplateauExp).mp hj).le
  exact tapered_detector_inverse_subpower plateauExp ε j (by exact_mod_cast hjpos) hdepth hε

end RiemannResearch.Analysis.InghamInverse
