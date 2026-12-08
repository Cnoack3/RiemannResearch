/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SelbergRealJordanMollifier
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Selberg's diagonal as an exact radical cutoff

Simonič, §4.1 and Lemmas 8–9, https://arxiv.org/abs/1910.08274.
Every positive integer with radical r has the form r*m with all primes of
m dividing r. This gives the exact retained mass and an all-displacement
upper bound for the excess of the optimal arithmetic diagonal.
-/

noncomputable section
open Set UniqueFactorizationMonoid
open scoped BigOperators

namespace RiemannResearch.Analysis.SelbergMollifier

/-- The positive integers whose product of distinct prime factors is r. -/
def integersWithRadical (r : ℕ) : Set ℕ := {n | n ≠ 0 ∧ radical n = r}

private theorem dvd_of_radical_eq {n r : ℕ} (h : radical n = r) : r ∣ n := by
  rw [← h]
  exact radical_dvd_self

private def radicalFiberEquiv {r : ℕ} (hr : Squarefree r) :
    Nat.factoredNumbers r.primeFactors ≃ integersWithRadical r where
  toFun m := ⟨r * m.1, Nat.mul_ne_zero hr.ne_zero m.2.1, by
    rw [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_mul hr.ne_zero m.2.1,
      Finset.union_eq_left.mpr (Nat.primeFactors_subset_of_mem_factoredNumbers m.2),
      Nat.prod_primeFactors_of_squarefree hr]⟩
  invFun n := ⟨n.1 / r, by
    have hdiv : r ∣ n.1 := dvd_of_radical_eq n.2.2
    have hmul := Nat.mul_div_cancel' hdiv
    apply Nat.mem_factoredNumbers_of_primeFactors_subset
    · intro hz
      rw [hz, Nat.mul_zero] at hmul
      exact n.2.1 hmul.symm
    · calc
        _ ⊆ n.1.primeFactors := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdiv) n.2.1
        _ = r.primeFactors := (Nat.primeFactors_radical n.1).symm.trans
          (congrArg Nat.primeFactors n.2.2)⟩
  left_inv m := by
    apply Subtype.ext
    exact Nat.mul_div_cancel_left m.1 (Nat.pos_of_ne_zero hr.ne_zero)
  right_inv n := by
    apply Subtype.ext
    apply Nat.mul_div_cancel'
    exact dvd_of_radical_eq n.2.2

/-- Each squarefree radical contributes its whole geometric series. -/
theorem radical_block_mass {a : ℝ} (ha : 0 < a) (r : ℕ) :
    (∑' n : ℕ, (integersWithRadical r).indicator (fun k : ℕ => (k : ℝ) ^ (-a)) n) =
      (ArithmeticFunction.moebius r : ℝ) ^ 2 / realJordan a r := by
  classical
  by_cases hr : Squarefree r
  · let f : ℕ →* ℝ :=
      { toFun := fun n => (n : ℝ) ^ (-a)
        map_one' := by simp
        map_mul' := fun m n => by simp [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
    have hp {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
      change ‖(p : ℝ) ^ (-a)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := f) (@hp) r.primeFactors).2
    have hfilt : r.primeFactors.filter Nat.Prime = r.primeFactors :=
      Finset.filter_eq_self.mpr (fun p h => Nat.prime_of_mem_primeFactors h)
    rw [hfilt] at H
    have hmu : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr
    rw [← tsum_subtype, ← (radicalFiberEquiv hr).tsum_eq, hmu,
      realJordan_eq_product a hr.ne_zero]
    change (∑' m : Nat.factoredNumbers r.primeFactors, f (r * m.1)) = _
    simp_rw [map_mul]
    rw [tsum_mul_left, H.tsum_eq]
    change (r : ℝ) ^ (-a) * (∏ p ∈ r.primeFactors, (1 - (p : ℝ) ^ (-a))⁻¹) = _
    rw [Real.rpow_neg (Nat.cast_nonneg r), Finset.prod_inv_distrib]
    simp [mul_inv_rev, mul_comm]
  · have hempty : integersWithRadical r = ∅ := by
      ext n
      simp only [integersWithRadical, mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hr (h.2 ▸ (squarefree_radical : Squarefree (radical n)))
    simp [hempty, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hr]

/-- The cutoff mass includes exactly the integers with radical at most X. -/
theorem cutoffMass_eq_radical_series {a : ℝ} (ha : 1 < a) (X : ℕ) :
    cutoffMass X.factorial X (realJordan a) =
      ∑' n : ℕ, if radical n ≤ X then (n : ℝ) ^ (-a) else 0 := by
  classical
  let f := fun n : ℕ => (n : ℝ) ^ (-a)
  have hs : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  rw [cutoffMass_factorial]
  simp_rw [← radical_block_mass (by linarith : 0 < a)]
  rw [← Summable.tsum_finsetSum (f := fun r n => (integersWithRadical r).indicator f n)
    (fun r _ => hs.indicator (integersWithRadical r))]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [integersWithRadical, f, Real.zero_rpow (by linarith : -a ≠ 0)]
  · have hpos : 1 ≤ radical n := Nat.radical_pos n
    simp [integersWithRadical, Set.indicator_apply, hn, Finset.sum_ite_eq,
      Finset.mem_Icc, hpos, f]

/-- A finite initial segment is contained in the radical cutoff. -/
theorem sum_Icc_rpow_le_cutoffMass {a : ℝ} (ha : 1 < a) (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ (-a)) ≤ cutoffMass X.factorial X (realJordan a) := by
  classical
  let g := fun n : ℕ => if radical n ≤ X then (n : ℝ) ^ (-a) else 0
  have hnn (n : ℕ) : 0 ≤ g n := by dsimp [g]; split_ifs <;> positivity
  have hs : Summable g :=
    (Real.summable_nat_rpow.mpr (by linarith : -a < -1)).of_nonneg_of_le hnn
      (fun n => by dsimp [g]; split_ifs <;> first | exact le_rfl | positivity)
  rw [cutoffMass_eq_radical_series ha]
  calc
    _ = ∑ n ∈ Finset.Icc 1 X, g n := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨h1, hX⟩ := Finset.mem_Icc.mp hn
      simp [g, (Nat.radical_le_self_iff.mpr (by omega : n ≠ 0)).trans hX]
    _ ≤ ∑' n : ℕ, g n := hs.sum_le_tsum _ (fun n _ => hnn n)

/-- The usual Dirichlet-series value, with the zero term equal to zero for a>1. -/
def diagonalZeta (a : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-a)

/-- The arithmetic normalization is precisely the analytic zeta value. -/
theorem diagonalZeta_eq_riemannZeta {a : ℝ} (ha : 1 < a) :
    (diagonalZeta a : ℂ) = riemannZeta (a : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using ha)]
  simp only [diagonalZeta, Complex.ofReal_tsum, Real.rpow_neg (Nat.cast_nonneg _),
    Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, one_div]

/-- Exact mass discarded by the arithmetic cutoff. -/
theorem zeta_sub_cutoffMass_eq {a : ℝ} (ha : 1 < a) (X : ℕ) :
    diagonalZeta a - cutoffMass X.factorial X (realJordan a) =
      ∑' n : ℕ, if X < radical n then (n : ℝ) ^ (-a) else 0 := by
  classical
  let f := fun n : ℕ => (n : ℝ) ^ (-a)
  have hs : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  let A : Set ℕ := {n | radical n ≤ X}
  have h := (hs.indicator A).tsum_add (hs.indicator Aᶜ)
  have htot : (∑' n : ℕ, (A.indicator f n + Aᶜ.indicator f n)) = diagonalZeta a := by
    apply tsum_congr
    intro n
    by_cases hn : n ∈ A <;> simp [hn, f]
  rw [htot] at h
  rw [cutoffMass_eq_radical_series ha]
  have heq : (∑' n : ℕ, if radical n ≤ X then (n : ℝ) ^ (-a) else 0) +
      (∑' n : ℕ, if X < radical n then (n : ℝ) ^ (-a) else 0) = diagonalZeta a := by
    simpa [A, f, Set.indicator_apply] using h.symm
  linarith

/-- A unit-coefficient bound at every positive displacement, with no log loss. -/
theorem optimal_diagonal_excess_le {a : ℝ} (ha : 1 < a) {X : ℕ} (hX : 1 < X) :
    let G := cutoffMass X.factorial X (realJordan a)
    0 ≤ diagonalZeta a / G - 1 ∧
      diagonalZeta a / G - 1 ≤ 1 / ((X : ℝ) ^ (a - 1) - 1) := by
  classical
  dsimp only
  let f := fun t : ℝ => t ^ (-a)
  have hs : Summable (fun n : ℕ => f n) := Real.summable_nat_rpow.mpr (by linarith)
  have hXr : 1 < (X : ℝ) := by exact_mod_cast hX
  have anti {m : ℕ} (hm : 0 < m) : AntitoneOn f (Ici (m : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by exact_mod_cast hm) hx)
      hxy (by linarith)
  have hG := cutoffMass_realJordan_pos (by linarith : 0 < a) X.factorial X
    (Nat.factorial_pos X).ne' (by omega)
  have hdiff := zeta_sub_cutoffMass_eq ha X
  have hGZ : cutoffMass X.factorial X (realJordan a) ≤ diagonalZeta a :=
    sub_nonneg.mp (hdiff ▸ tsum_nonneg (fun n => by split_ifs <;> positivity))
  have hx0 : 0 < (X : ℝ) := by linarith
  have ht := (anti (m := X) (by omega)).tsum_comp_add_le_integral X
    (integrableOn_Ioi_rpow_of_lt (by linarith : -a < -1) hx0)
    (fun t ht => Real.rpow_nonneg (hx0.trans (Set.mem_Ioi.mp ht)).le _)
  have hbase := (anti (m := 1) (by decide)).integral_le_tsum_comp_add 1 hs
    (fun t ht => Real.rpow_nonneg
      ((by norm_num : (0 : ℝ) < ((1 : ℕ):ℝ)).trans (Set.mem_Ioi.mp ht)).le _)
  dsimp only [f] at ht hbase
  rw [integral_Ioi_rpow_of_lt (by linarith : -a < -1) hx0] at ht
  rw [integral_Ioi_rpow_of_lt (by linarith : -a < -1) (by norm_num : 0 < ((1 : ℕ) : ℝ))] at hbase
  have hZ₁ : 1 / (a - 1) ≤ diagonalZeta a := by
    have hs1 := hs.sum_add_tsum_nat_add 1
    have hz : -a ≠ 0 := by linarith
    simp only [f, Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow hz, zero_add,
      Nat.cast_add, Nat.cast_one] at hs1
    simp only [Nat.cast_one, Real.one_rpow, Nat.cast_add] at hbase
    rw [show -a + 1 = -(a - 1) by ring, neg_div_neg_eq] at hbase
    dsimp [diagonalZeta]
    rw [← hs1]
    exact hbase
  have hpart := hs.sum_add_tsum_nat_add (X + 1)
  have hhead : (∑ n ∈ Finset.range (X + 1), f n) = ∑ n ∈ Finset.Icc 1 X, f n := by
    rw [show Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) by
      ext n; simp; omega, Finset.sum_insert (by simp)]
    simp [f, Real.zero_rpow (by linarith : -a ≠ 0)]
  rw [hhead] at hpart
  have hH := sum_Icc_rpow_le_cutoffMass ha X
  have htail : diagonalZeta a - cutoffMass X.factorial X (realJordan a) ≤
      (X : ℝ) ^ (1 - a) / (a - 1) := by
    change (∑ n ∈ Finset.Icc 1 X, f n) ≤ _ at hH
    have hh : (∑' n : ℕ, f ↑(n + (X + 1))) ≤ (X : ℝ) ^ (1 - a) / (a - 1) := by
      rw [show -a + 1 = 1 - a by ring] at ht
      have he : -(X : ℝ) ^ (1 - a) / (1 - a) = (X : ℝ) ^ (1 - a) / (a - 1) := by
        field_simp [show 1 - a ≠ 0 by linarith, show a - 1 ≠ 0 by linarith]
        ring
      rw [he] at ht
      simpa only [Nat.add_assoc, f] using ht
    change _ + _ = diagonalZeta a at hpart
    linarith only [hpart, hH, hh]
  let v := (X : ℝ) ^ (a - 1)
  have hv : 1 < v := Real.one_lt_rpow hXr (by linarith)
  have hinv : (X : ℝ) ^ (1 - a) = v⁻¹ := by
    dsimp [v]; rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hx0.le]
  rw [hinv] at htail
  have hle : (diagonalZeta a - cutoffMass X.factorial X (realJordan a)) * v ≤ diagonalZeta a := by
    apply (le_div_iff₀ (by linarith : 0 < v)).mp
    calc
      _ ≤ v⁻¹ / (a - 1) := htail
      _ = (1 / (a - 1)) / v := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hZ₁ (by linarith)
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hG).mpr (by simpa using hGZ))
  · rw [div_sub_one hG.ne']
    apply (div_le_div_iff₀ hG (by linarith : 0 < v - 1)).mpr
    nlinarith only [hle]

/-- info: 'RiemannResearch.Analysis.SelbergMollifier.radical_block_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radical_block_mass
/-- info: 'RiemannResearch.Analysis.SelbergMollifier.cutoffMass_eq_radical_series' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoffMass_eq_radical_series
/-- info: 'RiemannResearch.Analysis.SelbergMollifier.sum_Icc_rpow_le_cutoffMass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_Icc_rpow_le_cutoffMass
/-- info: 'RiemannResearch.Analysis.SelbergMollifier.diagonalZeta_eq_riemannZeta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonalZeta_eq_riemannZeta
/-- info: 'RiemannResearch.Analysis.SelbergMollifier.zeta_sub_cutoffMass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeta_sub_cutoffMass_eq
/-- info: 'RiemannResearch.Analysis.SelbergMollifier.optimal_diagonal_excess_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms optimal_diagonal_excess_le

end RiemannResearch.Analysis.SelbergMollifier
