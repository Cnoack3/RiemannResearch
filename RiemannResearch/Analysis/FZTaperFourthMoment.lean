import RiemannResearch.Analysis.FZTaperCoefficients
import RiemannResearch.Analysis.DivisorPolynomialMoment
import Mathlib.Tactic

/-!
# The fourth moment of a finite logarithmic taper

Squaring the actual polynomial sends pairs to their product. Each fiber
has at most d(n) points, even when the cutoff truncates the divisor sum.
We use the interval mean value estimate in DivisorPolynomialMoment.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def taperEntry (X n : ℕ) : ℂ :=
  (((Real.log X - Real.log n) / Real.log X : ℝ) : ℂ) * (ArithmeticFunction.moebius n : ℂ)

theorem norm_taperEntry {X n : ℕ} (hx : 1 < X) (hn : n ∈ Finset.Icc 1 X) :
    ‖taperEntry X n‖ ≤ 1 := by
  obtain ⟨hn, hn'⟩ := Finset.mem_Icc.mp hn
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 := Real.log_pos (show 1 < (X : ℝ) by exact_mod_cast hx)
  have h3 := Real.log_le_log (by linarith : 0 < (n : ℝ)) (show (n : ℝ) ≤ X by exact_mod_cast hn')
  rw [taperEntry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr h3) h2.le)]
  apply mul_le_one₀ _ (norm_nonneg _) _
  · exact (div_le_one h2).mpr (sub_le_self _ (Real.log_nonneg h1))
  · rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

def taperPairs (X n : ℕ) :=
  ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter (fun p => p.1 * p.2 = n)

def taperConvolution (X n : ℕ) : ℂ :=
  ∑ p ∈ taperPairs X n, taperEntry X p.1 * taperEntry X p.2

theorem norm_taperConvolution {X : ℕ} (hx : 1 < X) (n : ℕ) :
    ‖taperConvolution X n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
  have hsub : taperPairs X n ⊆ n.divisorsAntidiagonal := by
    intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have h1 := (Finset.mem_Icc.mp ha).1
    have h2 := (Finset.mem_Icc.mp hb).1
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨he, he ▸ (by positivity : p.1 * p.2 ≠ 0)⟩
  have hcard : (taperPairs X n).card ≤ n.divisors.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨he,h0⟩ := Nat.mem_divisorsAntidiagonal.mp (hsub hp)
      exact Nat.mem_divisors.mpr ⟨⟨p.2,he.symm⟩, h0⟩
    · intro p hp q hq he
      have h1 : 0 < p.1 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
      have he' := ((Nat.mem_divisorsAntidiagonal.mp (hsub hp)).1).trans
        ((Nat.mem_divisorsAntidiagonal.mp (hsub hq)).1).symm
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left h1 (he'.trans (by rw [he])))
  rw [ArithmeticFunction.sigma_zero_apply]
  unfold taperConvolution
  refine (_root_.norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ taperPairs X n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rw [norm_mul]
      exact mul_le_one₀ (norm_taperEntry hx ha) (norm_nonneg _) (norm_taperEntry hx hb)
    _ ≤ _ := by simpa using (show ((taperPairs X n).card : ℝ) ≤ n.divisors.card by
      exact_mod_cast hcard)

theorem taper_square_eq {X : ℕ} (hx : 1 < X) (s : ℂ) :
    flatMollifier 1 X s ^ 2 =
      ∑ n ∈ Finset.Icc 1 (X ^ 2), taperConvolution X n * Complex.exp (-s * Real.log n) := by
  let D := Finset.Icc 1 X
  let f (i : ℕ) := taperEntry X i * Complex.exp (-s * Real.log i)
  have he : flatMollifier 1 X s = ∑ i ∈ D, f i := by
    rw [singleTaper_eq hx]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  let P := D ×ˢ D
  let q : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hm : ∀ p ∈ P, q p ∈ Finset.Icc 1 (X ^ 2) := by
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hA⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb,hB⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_Icc.mpr ⟨by unfold q; exact Nat.mul_pos ha hb, by
      rw [sq]; exact Nat.mul_le_mul hA hB⟩
  rw [he, sq, Finset.sum_mul_sum]
  rw [← Finset.sum_product D D (fun p => f p.1 * f p.2)]
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold taperConvolution
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  have hA : 0 < p.1 := (Finset.mem_Icc.mp ha).1
  have hB : 0 < p.2 := (Finset.mem_Icc.mp hb).1
  change p.1 * p.2 = n at he
  subst n
  unfold f
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Complex.ofReal_add,
    mul_add, Complex.exp_add]
  ring

def taperCritical (X n : ℕ) : ℂ :=
  taperConvolution X n * Complex.exp (-(1 / 2 : ℂ) * Real.log n)

theorem taperCritical_energy {X : ℕ} (hx : 1 < X) :
    (∑ n ∈ Finset.Icc 1 (X ^ 2), ‖taperCritical X n‖ ^ 2) ≤
      (1 + Real.log ((X ^ 2 : ℕ) : ℝ)) ^ 4 := by
  apply le_trans _ (ArithmeticFunction.sum_sigma_zero_sq_div_le_log_four (X^2))
  refine Finset.sum_le_sum fun n hn => ?_
  rw [← criticalDivisorCoefficient_norm_sq (show 0 < n from (Finset.mem_Icc.mp hn).1)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [taperCritical, criticalDivisorCoefficient, norm_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (norm_taperConvolution hx n) (norm_nonneg _)


theorem taper_fourth_interval {X : ℕ} (hx : 1 < X) {H T : ℝ} (ht : H ≤ T) :
    (∫ t in H..T, ‖flatMollifier 1 X (linePoint t)‖ ^ 4) ≤
      (12 * Real.sqrt (2 * π) * Real.exp (1 / 2 : ℝ)) *
        (T - H + (X : ℝ) ^ 2) * (1 + 2 * Real.log X) ^ 4 := by
  have he (t : ℝ) : ‖flatMollifier 1 X (linePoint t)‖ ^ 4 =
      ‖∑ n ∈ Finset.Icc 1 (X ^ 2), taperCritical X n *
        Complex.exp (Complex.I * t * (-Real.log n))‖ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← norm_pow, taper_square_eq hx]
    congr 2
    refine Finset.sum_congr rfl fun n hn => ?_
    unfold taperCritical
    rw [mul_assoc, ← Complex.exp_add]
    unfold linePoint
    congr 2
    ring
  simp_rw [he]
  have hx' : 0 < X := by omega
  have h := (dirichlet_polynomial_second_moment_window_le (X^2) (taperCritical X) ht
    (by positivity)).trans
    (mul_le_mul_of_nonneg_left (taperCritical_energy hx) (by have := sub_nonneg.mpr ht; positivity))
  simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h

#print axioms taper_fourth_interval


end RiemannResearch.Analysis.FZInterval
