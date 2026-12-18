import RiemannResearch.Analysis.FMZBandReconstruction
import RiemannResearch.Analysis.FMZUnitSampling
import RiemannResearch.Analysis.FMZCopySampling
import RiemannResearch.Analysis.FMZTwinFrequencies
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removing the equal-ordinate diagonal with the empirical cubic mass

Source: FMZ · Haar · Primes, first journal article (equal-heights).
This version counts actual zeta occurrences and keeps the two frequency
lengths and the third moment of height multiplicities separately.
-/
noncomputable section
open Zeta23 Finset
namespace RiemannResearch.Analysis.FMZSampling
open ActualZeroOrdinate FMZBands PrimeWordSampling

def coef (T : ℝ) (n : ℕ) : ℝ :=
  mask n * (-(2 * Real.pi) * Real.exp (Real.log n / 2)) / (T * Real.log n)

def row (T t : ℝ) (n : ℕ) := coef T n * Real.cos (t * Real.log n)

theorem row_sum (T : ℝ) (n : ℕ) :
    (∑ i : Copies T, row T (copyOrdinate T i) n) = reading T n := by
  rw [FMZBands.reading, spectralScore, ordinateSum, sum_eq_copies, Complex.re_sum]
  simp only [row, ZeroOrdinate.phase, Complex.exp_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    mul_one, sub_zero, add_zero, Real.exp_zero, one_mul, copyOrdinate, ← Finset.mul_sum]
  simp_rw [mul_comm (Real.log n)]
  unfold coef
  ring

def kernel (X : ℕ) (T t u : ℝ) :=
  ∑ n ∈ block X, row T t n * row T u (n+2)

def distinct (X : ℕ) (T : ℝ) : ℝ :=
  ∑ i : Copies T, ∑ j : Copies T,
    if copyOrdinate T j = copyOrdinate T i then 0
    else kernel X T (copyOrdinate T i) (copyOrdinate T j)

def diagonal (X : ℕ) (T : ℝ) : ℝ :=
  ∑ i : Copies T, mult T i * kernel X T (copyOrdinate T i) (copyOrdinate T i)

theorem split (X : ℕ) (T : ℝ) :
    distinct X T + diagonal X T = pairMoment (reading T) (block X) := by
  let y := copyOrdinate T
  have h (i : Copies T) :
      (∑ j : Copies T, if y j = y i then 0 else kernel X T (y i) (y j)) +
        mult T i * kernel X T (y i) (y i) = ∑ j : Copies T, kernel X T (y i) (y j) := by
    rw [mult, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    change (if y j = y i then 0 else _) + (if y j = y i then _ else 0) = _
    by_cases e : y j = y i <;> simp [e]
  rw [distinct, diagonal, ← sum_add_distrib]
  change (∑ i, ((∑ j, if y j = y i then 0 else kernel X T (y i) (y j)) +
    mult T i * kernel X T (y i) (y i))) = _
  simp_rw [h, kernel]
  rw [pairMoment]
  simp_rw [← row_sum T, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := block X)]
  exact sum_congr rfl fun i _ => Finset.sum_comm

open Classical in
theorem distinct_simple {T : ℝ} (hs : Function.Injective (copyOrdinate T)) (X : ℕ) :
    distinct X T = ∑ i : Copies T, ∑ j : Copies T,
      if j = i then 0 else kernel X T (copyOrdinate T i) (copyOrdinate T j) := by
  simp only [distinct, hs.eq_iff]

def coeffs (T : ℝ) (n : ℕ) : ℂ := ↑(coef T n * coef T (n+2))

theorem product_phase (X : ℕ) (T t : ℝ) :
    2 * kernel X T t t =
      (poly (block X) (coeffs T) diff t +
        tone (carrier X) t * poly (block X) (coeffs T) (plus X) t).re := by
  simp only [kernel, poly, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hc : tone (carrier X) t * (coeffs T n * tone (plus X n) t) =
      coeffs T n * tone (Real.log n + Real.log ((n:ℝ)+2)) t := by
    rw [mul_left_comm, tone, tone, tone, ← Complex.exp_add]
    congr 2
    unfold plus
    push_cast
    ring
  rw [hc]
  simp only [Complex.add_re, coeffs, tone, Complex.exp_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, Real.exp_zero]
  simp only [row, diff, Nat.cast_add, Nat.cast_ofNat, mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

/-- Under RH plus simplicity the whole diagonal collapses to two ordinary
linear ordinate sums at each site, with no multiplicity correction. -/
theorem diagonal_linear {T : ℝ} (hs : Function.Injective (copyOrdinate T)) (X : ℕ) :
    2 * diagonal X T =
    ∑ n ∈ block X, coef T n * coef T (n+2) *
      ((ordinateSum T (Real.log n - Real.log (n+2 : ℕ))).re +
       (ordinateSum T (Real.log n + Real.log (n+2 : ℕ))).re) := by
  simp only [diagonal, mult_one hs, one_mul, kernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [ordinateSum, sum_eq_copies, Complex.re_sum, ← sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [row,copyOrdinate,ZeroOrdinate.phase,Complex.exp_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
    sub_zero,add_zero,Real.exp_zero,one_mul,add_mul,sub_mul,Real.cos_add,Real.cos_sub]
  simp_rw [mul_comm (Real.log n),mul_comm (Real.log (n+2:ℕ))]
  ring

def siteSq (X : ℕ) (T : ℝ) :=
  (2 * Real.pi) ^ 2 * (2 * ((X:ℝ) + 1)) / (T * Real.log X) ^ 2

theorem coef_sq {X n : ℕ} (hx : 2 ≤ X) {T : ℝ} (ht : 0 < T)
    (hn : X ≤ n) (hu : (n:ℝ) ≤ 2 * ((X:ℝ) + 1)) :
    coef T n ^ 2 ≤ siteSq X T := by
  have hX : (1:ℝ) < X := by exact_mod_cast hx
  have hxn : (X:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hl := Real.log_pos hX
  have hlo := Real.log_le_log (by linarith : 0 < (X:ℝ)) hxn
  unfold coef siteSq
  have hm : mask n ^ 2 ≤ 1 := by unfold mask; split <;> norm_num
  rw [div_pow, mul_pow, mul_pow, neg_sq, Real.exp_half, Real.exp_log hn', Real.sq_sqrt hn'.le]
  have hnum : mask n ^ 2 * ((2 * Real.pi)^2 * n) ≤
      (2 * Real.pi)^2 * (2 * ((X:ℝ) + 1)) :=
    (mul_le_of_le_one_left (by positivity) hm).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlo ht.le) 2))

theorem coeff_energy {X : ℕ} (hx : 2 ≤ X) {T : ℝ} (ht : 0 < T) :
    ∑ n ∈ block X, ‖coeffs T n‖ ^ 2 ≤ (X:ℝ) * siteSq X T ^ 2 := by
  have he : (block X).card = X := by rw [block, Nat.card_Ioc]; omega
  calc
    _ ≤ ∑ _n ∈ block X, siteSq X T ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨_,hl,hu⟩ := coordinates (by omega) hn
      rw [coeffs, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, pow_two (siteSq X T)]
      have hlo := (mem_Ioc.mp hn).1
      exact mul_le_mul (coef_sq hx ht hlo.le (by linarith))
        (coef_sq hx ht (by omega) (by push_cast; linarith)) (sq_nonneg _)
        (by unfold siteSq; positivity)
    _ = _ := by simp [he]

def radius (X : ℕ) (T B L : ℝ) :=
  Real.sqrt (cubicMass T * (B * (cost L * (4 * ∑ n ∈ block X, ‖coeffs T n‖ ^ 2))))

def budget (X : ℕ) (T B : ℝ) :=
  (radius X T B (T + 1 + 4 * ((X:ℝ) + 1)^2) +
    radius X T B (T + 1 + 4 * ((X:ℝ) + 1))) / 2

theorem diagonal_bound {X : ℕ} (hx : 1 ≤ X) {T B : ℝ}
    (ht : 0 ≤ T) (hb : 0 ≤ B)
    (hc : ∀ x ∈ Set.Ioc 0 (T + 1), ((windows (copyOrdinate T) x).card : ℝ) ≤ B) :
    |diagonal X T| ≤ budget X T B := by
  have hd := weighted_sampling ht hb hc (block X) (coeffs T) diff
    (fun _ hn => diff_small hx hn) (le_add_of_nonneg_right (by positivity :
      0 ≤ 4 * ((X:ℝ) + 1)^2)) (fun m hm n hn =>
      (diff_space hx hm hn).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  have hp := weighted_sampling ht hb hc (block X) (coeffs T) (plus X)
    (fun _ hn => plus_small hx hn) (le_add_of_nonneg_right (by positivity :
      0 ≤ 4 * ((X:ℝ) + 1))) (fun m hm n hn =>
      (plus_space hx hm hn).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  unfold budget radius
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), mul_comm]
  rw [show 2 * |diagonal X T| = |2 * diagonal X T| by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)], diagonal, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (add_le_add hd hp)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm, product_phase, abs_mul, abs_of_nonneg (mult_nonneg T i), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mult_nonneg T i)
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_add_le _ _).trans
  rw [norm_mul, show ‖tone (carrier X) (copyOrdinate T i)‖ = 1 by
    simp [tone, Complex.norm_exp], one_mul]

/-- Signed lower bound and two-sided error, retaining the number of prime sites.
The signed main term cannot be dropped when testing a strict positive margin. -/
theorem distinct_error {X : ℕ} (hx : 1 ≤ X) {T B e : ℝ}
    (ht : 0 ≤ T) (hb : 0 ≤ B)
    (hc : ∀ x ∈ Set.Ioc 0 (T + 1), ((windows (copyOrdinate T) x).card : ℝ) ≤ B)
    (he : ∀ n ∈ block X, |reading T n - primeBit n| ≤ e ∧
      |reading T (n+2) - primeBit (n+2)| ≤ e) :
    |distinct X T - twinCount (block X)| ≤
      e * (∑ n ∈ block X, (primeBit n + primeBit (n+2))) +
      ((block X).card : ℝ) * e^2 + budget X T B := by
  have h := sparseError _ _ he
  rw [← split] at h
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1,(abs_le.mp (diagonal_bound hx ht hb hc)).2],
    by linarith [(abs_le.mp h).2,(abs_le.mp (diagonal_bound hx ht hb hc)).1]⟩


def upper (X : ℕ) (T B M : ℝ) :=
  Real.sqrt ((Ncount 0 T : ℝ) * M ^ 2 * (B *
    (cost (T + 1 + 4 * ((X:ℝ) + 1)^2) * (4 * ((X:ℝ) * siteSq X T ^ 2)))))

theorem budget_le {X : ℕ} (hx : 2 ≤ X) {T B M : ℝ} (ht : 0 < T) (hb : 0 ≤ B)
    (hm : cubicMass T ≤ (Ncount 0 T : ℝ) * M ^ 2) :
    budget X T B ≤ upper X T B M := by
  have h {L : ℝ} (hl : 0 ≤ L) (hle : L ≤ T + 1 + 4 * ((X:ℝ) + 1)^2) :
      radius X T B L ≤ upper X T B M := by
    unfold radius upper cost
    have hsum := coeff_energy hx ht
    have hcm : 0 ≤ cubicMass T := Finset.sum_nonneg fun i _ => sq_nonneg _
    apply Real.sqrt_le_sqrt
    gcongr
  have h1 := h (L := T + 1 + 4 * ((X:ℝ) + 1)^2) (by positivity) le_rfl
  have h2 := h (L := T + 1 + 4 * ((X:ℝ) + 1)) (by positivity)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) X])
  unfold budget
  linarith

/-- Both bounds are for actual zeros. The unit-window count and the
factorial cost are charged separately. Only the second estimate uses
the hypothesis of no coincident copies. -/
theorem actual_diagonal :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℕ) (T : ℝ), 2 ≤ X → 1 ≤ T →
    let B := C * Real.log (T + 3)
    |diagonal X T| ≤ upper X T B B ∧
      (Function.Injective (copyOrdinate T) → |diagonal X T| ≤ upper X T B 1) := by
  obtain ⟨C,hC,h⟩ := window_bound
  refine ⟨C,hC,?_⟩
  intro X T hx ht B
  have ht' : 0 < T := by linarith
  have hb : 0 ≤ B :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have d := diagonal_bound (X := X) (by omega) ht'.le hb (h T ht)
  refine ⟨d.trans (budget_le hx ht' hb (cubic_le (h T ht))), fun hs =>
    d.trans (budget_le hx ht' hb ?_)⟩
  rw [cubic_simple hs, one_pow, mul_one]

end RiemannResearch.Analysis.FMZSampling
