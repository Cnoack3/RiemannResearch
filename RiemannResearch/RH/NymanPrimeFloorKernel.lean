import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The arithmetic kernel of centered sawtooth rows on distinct prime grids

Koksma's centered fractional-part covariance has entries gcd(m,n)^2/(12mn).
See Aistleitner, Berkes and Seip, JEMS 17 (2015), doi:10.4171/JEMS/537.
Here the factor 12 is removed. We estimate the resulting arithmetic form for
proper rational parameters with pairwise distinct prime denominators.
-/

noncomputable section
namespace RiemannResearch.RH.Burnol.ContinuousNyman

def primeFloorKernel (a p b q : ℕ) : ℝ :=
  (Nat.gcd (a*q) (b*p) : ℝ)^2 / ((a:ℝ)*q*(b:ℝ)*p)

theorem primeFloorKernel_self {a p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    primeFloorKernel a p a p = 1 := by
  simp only [primeFloorKernel, Nat.gcd_self, Nat.cast_mul]
  field_simp

theorem primeFloorKernel_offDiagonal {a p b q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (ha : 0 < a) (hap : a < p) (hb : 0 < b) (hbq : b < q) :
    primeFloorKernel a p b q ∈ Set.Icc 0 (1/((p : ℝ)*q)) := by
  have hpa : p.Coprime a := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hap)
  have hqb : q.Coprime b := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb hbq)
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hg : Nat.gcd (a*q) (b*p) = Nat.gcd a b := by
    have H : p.Coprime (a*q) := hpa.mul_right hpq
    calc
      _ = Nat.gcd (a*q) b := Nat.Coprime.gcd_mul_right_cancel_right b H
      _ = Nat.gcd a b := Nat.gcd_mul_left_left_of_gcd_eq_one hqb
  have hga : (Nat.gcd a b : ℝ) ≤ a := by exact_mod_cast Nat.gcd_le_left b ha
  have hgb : (Nat.gcd a b : ℝ) ≤ b := by exact_mod_cast Nat.gcd_le_right a hb
  have hpp := hp.pos
  have hqq := hq.pos
  rw [primeFloorKernel, hg]
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul hga hgb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (p:ℝ)*q)]

/-- Absolute signed off-diagonal error of the normalized GCD form, uniform in
every proper numerator. The diagonal term is the coefficient energy. -/
theorem primeFloorKernel_energy_error {ι : Type*} (S : Finset ι) (a p : ι → ℕ) (c : ι → ℂ)
    (hp : ∀ i ∈ S, (p i).Prime) (ha : ∀ i ∈ S, 0 < a i ∧ a i < p i)
    (hsep : Set.InjOn p (S : Set ι)) :
    |(∑ i ∈ S, ∑ j ∈ S, primeFloorKernel (a i) (p i) (a j) (p j) * (c i * star (c j)).re) -
      ∑ i ∈ S, ‖c i‖^2| ≤ (∑ i ∈ S, ‖c i‖ / p i)^2 := by
  classical
  let K := fun i j => primeFloorKernel (a i) (p i) (a j) (p j)
  let d := fun i j => K i j * (c i * star (c j)).re -
    (if i = j then ‖c i‖^2 else 0)
  have hentry (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      |d i j| ≤ (‖c i‖ / p i)*(‖c j‖ / p j) := by
    by_cases h : i = j
    · subst j
      have hz : (c i * star (c i)).re = ‖c i‖^2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
      have diag : d i i = 0 := by
        change K i i * (c i * star (c i)).re - (if i = i then ‖c i‖^2 else 0) = 0
        rw [if_pos rfl, hz, show K i i = 1 from primeFloorKernel_self (ha i hi).1 (hp i hi).pos,
          one_mul, sub_self]
      rw [diag, abs_zero]
      exact mul_self_nonneg _
    · have hh := primeFloorKernel_offDiagonal (hp i hi) (hp j hj)
        (fun e => h (hsep hi hj e)) (ha i hi).1 (ha i hi).2 (ha j hj).1 (ha j hj).2
      have hn := Complex.abs_re_le_norm (c i * star (c j))
      rw [norm_mul, norm_star] at hn
      simp only [d, if_neg h, sub_zero, abs_mul, K, abs_of_nonneg hh.1]
      calc
        _ ≤ (1 / ((p i : ℝ)*p j))*(‖c i‖*‖c j‖) :=
          mul_le_mul hh.2 hn (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have diag (i) (hi : i ∈ S) :
      ∑ j ∈ S, (if i = j then ‖c i‖^2 else 0) = ‖c i‖^2 := by simp [hi]
  have he : (∑ i ∈ S, ∑ j ∈ S, d i j) =
      (∑ i ∈ S, ∑ j ∈ S, K i j * (c i * star (c j)).re) - ∑ i ∈ S, ‖c i‖^2 := by
    simp only [d, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl diag]
  change |(∑ i ∈ S, ∑ j ∈ S, K i j * (c i * star (c j)).re) - _| ≤ _
  rw [← he]
  calc
    _ ≤ ∑ i ∈ S, |∑ j ∈ S, d i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, |d i j| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (‖c i‖ / p i)*(‖c j‖ / p j) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hentry i hi j hj
    _ = _ := by rw [sq, Finset.sum_mul_sum]

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeFloorKernel_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeFloorKernel_self

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeFloorKernel_offDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeFloorKernel_offDiagonal

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeFloorKernel_energy_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeFloorKernel_energy_error

end RiemannResearch.RH.Burnol.ContinuousNyman
