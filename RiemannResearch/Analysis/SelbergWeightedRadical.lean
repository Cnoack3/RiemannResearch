/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SelbergRadicalDiagonal
import RiemannResearch.Analysis.SelbergRealJordanMollifier
import RiemannResearch.Analysis.SelbergMollifierOptimization
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.LinearCombination

/-!
# A weighted radical decomposition of the Selberg quadratic form

For a nonnegative mass g on [1,N], take the signed sum of its multiples
at each d with sign μ(d). Its Jordan coordinates are exactly the masses
of the individual radical classes, times their Möbius signs. This gives
a contraction for every g(n) ≤ n^(-a). The intended application is the
Lambert series in the moving Conrey–Baluyot detector.

Source: the user-provided moving-energy problem. We use the radical
mass identity and divisor incidence inverse proved in the imported modules.
-/
noncomputable section
open Set UniqueFactorizationMonoid
open scoped BigOperators

namespace RiemannResearch.Analysis.SelbergMollifier

def signedMultiples (N : ℕ) (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) *
    ∑ n ∈ Finset.Icc 1 N, if d ∣ n then g n else 0

def radicalMass (N : ℕ) (g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, if radical n = r then g n else 0

def gcdForm (a : ℝ) (N : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
    b d * b e * (Nat.gcd d e : ℝ) ^ a

private theorem radical_multiplier {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    (if d ∣ radical n then (ArithmeticFunction.moebius (radical n / d) : ℝ) else 0) *
        (ArithmeticFunction.moebius (radical n) : ℝ) =
      if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  by_cases hd : d ∣ radical n
  · rw [if_pos hd, if_pos (hd.trans radical_dvd_self)]
    have hs : Squarefree (d * (radical n / d)) := by
      rw [Nat.mul_div_cancel' hd]
      exact squarefree_radical
    have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.coprime_of_squarefree_mul hs)
    rw [Nat.mul_div_cancel' hd] at hμ
    have hsq : (ArithmeticFunction.moebius (radical n / d) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
        (Nat.squarefree_mul_iff.mp hs).2.2
    rw [hμ, Int.cast_mul]
    linear_combination (ArithmeticFunction.moebius d : ℝ) * hsq
  · rw [if_neg hd, zero_mul]
    split_ifs with h
    · have hns : ¬ Squarefree d := by
        intro hs
        apply hd
        rw [Nat.radical_eq_prod_primeFactors, ← Nat.prod_primeFactors_of_squarefree hs]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hn)
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
    · rfl

theorem signedMultiples_eq_inverse (N : ℕ) (g : ℕ → ℝ) :
    signedMultiples N g = divisorInverse N.factorial
      (fun r => (ArithmeticFunction.moebius r : ℝ) * radicalMass N g r) := by
  funext d
  unfold signedMultiples divisorInverse radicalMass
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hr : radical n ∈ N.factorial.divisors :=
    Nat.mem_divisors.mpr ⟨radical_dvd_self.trans (Nat.dvd_factorial hn₁ hn₂),
      (Nat.factorial_pos N).ne'⟩
  rw [Finset.sum_eq_single_of_mem (radical n) hr]
  · rw [if_pos rfl, ← mul_assoc, radical_multiplier hn0]
    split_ifs <;> simp
  · intro r _ hne
    simp [Ne.symm hne]

theorem signedMultiples_coordinate (N : ℕ) (g : ℕ → ℝ) {r : ℕ}
    (hr : r ∈ N.factorial.divisors) :
    divisorCoordinate N.factorial (signedMultiples N g) r =
      (ArithmeticFunction.moebius r : ℝ) * radicalMass N g r := by
  rw [signedMultiples_eq_inverse, divisorCoordinate_inverse _ _ _ hr]

theorem gcdForm_factorial (a : ℝ) (N : ℕ) (b : ℕ → ℝ) (hb : ∀ d, N < d → b d = 0) :
    gcdForm a N b = ∑ d ∈ N.factorial.divisors, ∑ e ∈ N.factorial.divisors,
      b d * b e * (Nat.gcd d e : ℝ) ^ a := by
  rw [gcdForm,← cutoffSet_factorial N,cutoffSet]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ≤ N
  · rw [if_pos hd]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ≤ N
    · rw [if_pos he]
    · simp [he,hb e (lt_of_not_ge he)]
  · simp [hd,hb d (lt_of_not_ge hd)]

private theorem gcdForm_truncate (a : ℝ) (N : ℕ) (b : ℕ → ℝ) :
    gcdForm a N b = gcdForm a N (fun n => if n ≤ N then b n else 0) := by
  unfold gcdForm
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  simp only [if_pos (Finset.mem_Icc.mp hd).2,if_pos (Finset.mem_Icc.mp he).2]

theorem gcdForm_nonneg {a : ℝ} (ha : 0 < a) (N : ℕ) (b : ℕ → ℝ) :
    0 ≤ gcdForm a N b := by
  let c := fun n => if n ≤ N then b n else 0
  have he : gcdForm a N b = gcdForm a N c := gcdForm_truncate a N b
  have hc (d : ℕ) (h : N < d) : c d = 0 := if_neg (not_le.mpr h)
  rw [he,gcdForm_factorial a N c hc,gcd_rpow_energy_eq,divisorEnergy]
  exact Finset.sum_nonneg fun r hr => mul_nonneg
    (realJordan_pos ha (Nat.pos_of_mem_divisors hr).ne').le (sq_nonneg _)

/-- Normalization at 1 forces the whole first arithmetic term to be at least one. -/
theorem normalized_gcdForm_lower {a : ℝ} (ha : 1 < a) {N : ℕ} (hN : 1 ≤ N)
    (b : ℕ → ℝ) (hb : b 1 = 1) :
    1 ≤ diagonalZeta a * gcdForm a N b := by
  let c := fun n => if n ≤ N then b n else 0
  have he : gcdForm a N b = gcdForm a N c := gcdForm_truncate a N b
  have hc (d : ℕ) (h : N < d) : c d = 0 := if_neg (not_le.mpr h)
  have hc1 : c 1 = 1 := by simp [c,hN,hb]
  have ha0 := zero_lt_one.trans ha
  have hfac := (Nat.factorial_pos N).ne'
  let G := cutoffMass N.factorial N (realJordan a)
  have hG : 0 < G := cutoffMass_realJordan_pos ha0 _ _ hfac hN
  have hle : G ≤ diagonalZeta a := by
    apply sub_nonneg.mp
    unfold G
    rw [zeta_sub_cutoffMass_eq ha]
    exact tsum_nonneg fun n => by split_ifs <;> positivity
  rw [he,gcdForm_factorial a N c hc,gcd_rpow_cutoff_completion ha0 _ _ hfac hN c hc hc1]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Finset.sum_nonneg fun r hr => mul_nonneg (realJordan_pos ha0
      (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr).1).ne').le (sq_nonneg _)))
      (hG.trans_le hle).le)
  rw [← mul_div_assoc,mul_one]
  exact (one_le_div hG).mpr hle

theorem signedMultiples_gcdForm (a : ℝ) (N : ℕ) (g : ℕ → ℝ) :
    gcdForm a N (signedMultiples N g) =
      ∑ r ∈ N.factorial.divisors, realJordan a r *
        ((ArithmeticFunction.moebius r : ℝ) * radicalMass N g r) ^ 2 := by
  have hz (d : ℕ) (hd : N < d) : signedMultiples N g d = 0 := by
    unfold signedMultiples
    rw [Finset.sum_eq_zero, mul_zero]
    intro n hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    exact if_neg fun h => (not_le.mpr hd) ((Nat.le_of_dvd h₁ h).trans h₂)
  rw [gcdForm_factorial _ _ _ hz,gcd_rpow_energy_eq,divisorEnergy]
  apply Finset.sum_congr rfl
  intro r hr
  rw [signedMultiples_coordinate N g hr]

theorem signedMultiples_contraction {a : ℝ} (ha : 1 < a) (N : ℕ) (g : ℕ → ℝ)
    (hg : ∀ n ∈ Finset.Icc 1 N, 0 ≤ g n ∧ g n ≤ (n : ℝ) ^ (-a)) :
    gcdForm a N (signedMultiples N g) ≤ ∑ n ∈ Finset.Icc 1 N, g n := by
  classical
  have ha0 := zero_lt_one.trans ha
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-a)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hb (r : ℕ) (hr : r ∈ N.factorial.divisors) :
      realJordan a r * radicalMass N g r ≤ 1 := by
    have hle : radicalMass N g r ≤ (ArithmeticFunction.moebius r : ℝ) ^ 2 / realJordan a r := by
      rw [← radical_block_mass ha0 r]
      apply le_trans _ ((hs.indicator (integersWithRadical r)).sum_le_tsum
        (Finset.Icc 1 N) (fun n _ => Set.indicator_nonneg (fun x _ =>
          Real.rpow_nonneg (Nat.cast_nonneg x) _) _))
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      by_cases h : radical n = r
      · rw [if_pos h, Set.indicator_of_mem (show n ∈ integersWithRadical r from ⟨hn0,h⟩)]
        exact (hg n hn).2
      · rw [if_neg h]
        exact Set.indicator_nonneg (fun x _ => Real.rpow_nonneg (Nat.cast_nonneg x) _) _
    rw [mul_comm]
    apply ((le_div_iff₀ (realJordan_pos ha0 (Nat.pos_of_mem_divisors hr).ne')).mp hle).trans
    rcases ArithmeticFunction.moebius_eq_or r with h | h | h <;> norm_num [h]
  rw [signedMultiples_gcdForm]
  trans signedMultiples N g 1
  · rw [← divisorCoordinate_moebius_normalization N.factorial (Nat.factorial_pos N).ne'
      (signedMultiples N g)]
    apply Finset.sum_le_sum
    intro r hr
    rw [signedMultiples_coordinate N g hr]
    have hnn : 0 ≤ radicalMass N g r := Finset.sum_nonneg fun n hn =>
      by split_ifs <;> first | exact (hg n hn).1 | exact le_rfl
    have h := mul_le_mul_of_nonneg_left (hb r hr)
      (mul_nonneg (sq_nonneg (ArithmeticFunction.moebius r : ℝ)) hnn)
    linarith only [h]
  · simp [signedMultiples]

end RiemannResearch.Analysis.SelbergMollifier
