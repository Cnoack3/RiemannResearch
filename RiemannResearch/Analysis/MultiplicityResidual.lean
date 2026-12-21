import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.OccurrenceCollisionMultiplicity
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Tactic

/-!
# From two least-squares residuals to excess multiplicity

The moment data and the local detector strategy come from Yuanda Xu,
*Simple zeros of the Riemann zeta-function: a local multiplicity test and
long mixed moments*, arXiv:2611.34546v1, Theorem 1 and §§4.5, 7.1. Here the coefficient
is increased until the squared residual pays for m−1 at every integer m.
The finite inequalities are independent of the preprint. The asymptotic
mixed moments and the existence of the residuals are not assumed in any
RH-only theorem.
-/

noncomputable section
open Finset Zeta23
namespace RiemannResearch.Analysis.MultiplicityResidual
open ActualZeroCollisionCertificate ActualZeroOrdinate OrdinateCollisionCertificate

def stretch : ℝ := 5607 / 5000
def witness : ℝ := 4975789992282542264832000000000 / 6735054433292025624721100070697
def explained : ℝ :=
  42877250366431111605585433888831 / 60615489899628230622489900636273

def mix (a : ℝ) (x y : ℂ) : ℂ := (a : ℂ) * x + (1 - (a : ℂ)) * y

/-- Exact expansion around the endpoint normal equations. -/
theorem mix_energy (a : ℝ) (x y : ℂ) :
    Complex.normSq (mix a x y) = (1 - (a - 1) ^ 2) * Complex.normSq x +
      (a - 1) ^ 2 * Complex.normSq y +
      2 * a * (1 - a) * ((x * star y).re - Complex.normSq x) := by
  simp [mix, Complex.normSq_apply]
  ring

theorem endpoint_bound :
    (1 - (stretch - 1) ^ 2) * (1 - explained) + (stretch - 1) ^ 2 * (8 / 27) <
      2926894 / 10000000 := by
  norm_num [stretch, explained]

def slope (a : ℝ) : ℝ := (1 + a * witness / 2) ^ 2 - 1

def tilt : ℝ := 429 / 250

/-- The proportion bound used in this calculation is external (Xu, Theorem 1).
The inequality itself is entirely rational arithmetic. -/
theorem tilted_endpoint_bound :
    1 < slope tilt ∧
      ((1 - (tilt - 1) ^ 2) * (1 - explained) + (tilt - 1) ^ 2 * (8 / 27) +
        (slope tilt - 1) * (28725934 / 100000000)) / slope tilt < 29160349 / 100000000 := by
  norm_num [tilt, slope, witness, explained]

def loss (a : ℝ) (m : ℕ) : ℝ :=
  slope a * ((m : ℝ) - 1) - (slope a - 1) * (if 2 ≤ m then 1 else 0)

/-- Preserve the gain for multiplicities beyond two. The bound uses
the integrality of m and has a common error factor for all m. -/
theorem charge_at (a : ℝ) (ha : 0 < a) (m : ℕ) (x y : ℂ) {e : ℝ} (he : 0 ≤ e)
    (he' : a * e ≤ 1)
    (h : 2 ≤ m → y = 1 ∧ 1 + witness * ((m : ℝ) - 2) / 2 - e ≤ x.re) :
    loss a m * (1 - a * e) ^ 2 ≤ Complex.normSq (mix a x y) := by
  have ht : 0 < witness := by norm_num [witness]
  by_cases hm : 2 ≤ m
  · obtain ⟨rfl, hx⟩ := h hm
    let k := (m : ℝ) - 2
    have hk : 0 ≤ k := sub_nonneg.mpr (by exact_mod_cast hm)
    have hi : k ≤ k ^ 2 := by
      rcases eq_or_lt_of_le hm with hm|hm
      · subst m
        norm_num [k]
      · have h1 : 1 ≤ k := by
          have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
          dsimp [k]
          linarith only [h3]
        nlinarith only [h1]
    have hk2 : loss a m ≤ (1 + a * witness / 2 * k) ^ 2 := by
      rw [loss, if_pos hm, slope]
      have hm' : (m : ℝ) - 1 = 1 + k := by dsimp [k]; ring
      rw [hm']
      linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg (a * witness / 2))]
    have hre : (1 + a * witness / 2 * k) * (1 - a * e) ≤ (mix a x 1).re := by
      simp only [mix, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_one, Complex.sub_re, Complex.one_re]
      change 1 + witness * k / 2 - e ≤ x.re at hx
      linarith only [mul_le_mul_of_nonneg_left hx ha.le,
        show 0 ≤ a ^ 2 * witness * k * e by positivity]
    have hz := mul_nonneg (show 0 ≤ 1 + a * witness / 2 * k by positivity) (sub_nonneg.mpr he')
    calc
      _ ≤ (1 + a * witness / 2 * k) ^ 2 * (1 - a * e) ^ 2 :=
        mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
      _ ≤ (mix a x 1).re ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hz hre 2
      _ ≤ _ := by rw [Complex.normSq_apply]; nlinarith [sq_nonneg (mix a x 1).im]
  · have hu : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    have hs : 0 ≤ slope a := by
      rw [slope]
      nlinarith only [show 0 < a * witness by positivity, sq_nonneg (a * witness)]
    rw [loss, if_neg hm, mul_zero, sub_zero]
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hu)) (sq_nonneg _)).trans
        (Complex.normSq_nonneg _)

/-- At this stretch the charge covers the entire multiplicity excess. -/
theorem charge (m : ℕ) (x y : ℂ) {e : ℝ} (he : 0 ≤ e) (he' : stretch * e ≤ 1)
    (h : 2 ≤ m → y = 1 ∧ 1 + witness * ((m : ℝ) - 2) / 2 - e ≤ x.re) :
    ((m : ℝ) - 1) * (1 - stretch * e) ^ 2 ≤ Complex.normSq (mix stretch x y) := by
  by_cases hm : 2 ≤ m
  · have hs : 1 ≤ slope stretch := by norm_num [slope, stretch, witness]
    have hh : (m : ℝ) - 1 ≤ loss stretch m := by
      rw [loss, if_pos hm]
      linarith only [mul_nonneg (sub_nonneg.mpr hs)
        (sub_nonneg.mpr (by exact_mod_cast hm : (2 : ℝ) ≤ m))]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
      (charge_at stretch (by norm_num [stretch]) m x y he he' h)
  · have hu : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sq_nonneg _)).trans
      (Complex.normSq_nonneg _)

/-- Smoothed or sharp sum over the actual multiplicity copies. -/
theorem weighted_charge (T : ℝ) (w : Copies T → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x y : Copies T → ℂ) {e : ℝ} (he : 0 ≤ e) (he' : stretch * e ≤ 1)
    (h : ∀ i, 0 < w i →
      let m := actualOrdinateMultiplicity T (copyOrdinate T i)
      2 ≤ m → y i = 1 ∧ 1 + witness * ((m : ℝ) - 2) / 2 - e ≤ (x i).re) :
    (∑ i, w i * ((actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ) - 1)) *
      (1 - stretch * e) ^ 2 ≤ ∑ i, w i * Complex.normSq (mix stretch (x i) (y i)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  rcases (hw i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (charge _ _ _ he he' (h i hi)) (hw i)

/-- Full cutoff. The numerator c−N counts ordered unequal copies at equal height. -/
theorem sharp_charge (T : ℝ) (x y : Copies T → ℂ) {e : ℝ} (he : 0 ≤ e)
    (he' : stretch * e ≤ 1)
    (h : ∀ i,
      let m := actualOrdinateMultiplicity T (copyOrdinate T i)
      2 ≤ m → y i = 1 ∧ 1 + witness * ((m : ℝ) - 2) / 2 - e ≤ (x i).re) :
    ((actualCollision T : ℝ) - Ncount 0 T) * (1 - stretch * e) ^ 2 ≤
      ∑ i, Complex.normSq (mix stretch (x i) (y i)) := by
  have hc : actualCollision T = ∑ i, actualOrdinateMultiplicity T (copyOrdinate T i) := by
    unfold actualCollision occurrenceCollision
    exact Finset.sum_congr rfl fun i _ => collision_row_eq_ordinateMultiplicity _ i
  have hw := weighted_charge T (fun _ => 1) (fun _ => zero_le_one) x y he he' (fun i _ => h i)
  rw [hc, Nat.cast_sum]
  simpa only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_copies, nsmul_eq_mul, mul_one] using hw

/-- info: 'RiemannResearch.Analysis.MultiplicityResidual.charge_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms charge_at

/-- info: 'RiemannResearch.Analysis.MultiplicityResidual.weighted_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_charge

end RiemannResearch.Analysis.MultiplicityResidual
