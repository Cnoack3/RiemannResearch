/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZetaSquareResidualBound
import RiemannResearch.Analysis.ActualInghamCriticalMoment
import RiemannResearch.Analysis.DirichletTailMeanSquare
import Mathlib.Tactic

/-!
# A power saving for sparse middle coefficients of the critical-line detector

The estimate uses the actual all-heights zeta fourth moment and is uniform in the
coefficients, the selected indices and the tapered mollifier. The only restrictions
on the selected coefficients are their moduli, their number, and their lower cutoff.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.InghamInverse
open DirichletMeanSquare

/-- Restrict a critical-line Dirichlet polynomial to a finite set of indices. -/
def selectedCriticalPolynomial (P : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ P, tailTerm a (1 / 2) n t

/-- A selected finite critical-line polynomial is continuous in the ordinate. -/
theorem selectedCriticalPolynomial_continuous (P : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (selectedCriticalPolynomial P a) := by
  unfold selectedCriticalPolynomial tailTerm ZeroOrdinate.phase
  fun_prop

/-- The size and location of a sparse block give a uniform saving on every vertical ordinate. -/
theorem selectedCriticalPolynomial_norm_le (P : Finset ℕ) (a : ℕ → ℂ) {S θ : ℝ}
    (hS : 1 ≤ S) (hP : (P.card : ℝ) ≤ S ^ (θ / 2 - 5 / 1000))
    (hlo : ∀ n ∈ P, ⌊S ^ θ⌋₊ < n)
    (ha : ∀ n ∈ P, ‖a n‖ ≤ 1) (t : ℝ) :
    ‖selectedCriticalPolynomial P a t‖ ≤ S ^ (-5 / 1000 : ℝ) := by
  have hs : 0 < S := by linarith
  have hp : 0 < S ^ θ := Real.rpow_pos_of_pos hs _
  calc
    _ ≤ ∑ n ∈ P, ‖tailTerm a (1 / 2) n t‖ := norm_sum_le _ _
    _ ≤ P.card • S ^ (-θ / 2) := by
      apply Finset.sum_le_card_nsmul
      intro n hn
      have hn' := (Nat.floor_lt hp.le).mp (hlo n hn)
      have hnpos : 0 < n := by exact_mod_cast hp.trans hn'
      rw [tailTerm_norm a _ hnpos]
      calc
        _ ≤ 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (ha n hn) (by positivity)
        _ ≤ (S ^ θ) ^ (-(1 / 2 : ℝ)) := by
          rw [one_mul]
          exact Real.rpow_le_rpow_of_nonpos hp hn'.le (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hs.le]; congr 1; ring
    _ ≤ S ^ (θ / 2 - 5 / 1000) * S ^ (-θ / 2) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [← Real.rpow_add hs]; congr 1; ring

private theorem short_mollifier_norm_le (a : ℕ → ℂ) (D : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n, 0 < n → n ≤ D → ‖a n‖ ≤ B) (t : ℝ) :
    ‖tailPartial a (1 / 2) 0 D t‖ ≤ D * B := by
  rw [tailPartial_eq_sum_range]
  calc
    _ ≤ ∑ k ∈ Finset.range D, ‖tailTerm a (1 / 2) (k + 0 + 1) t‖ := norm_sum_le _ _
    _ ≤ (Finset.range D).card • B := by
      apply Finset.sum_le_card_nsmul
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [tailTerm_norm a _ (by omega)]
      have hn : (1 : ℝ) ≤ ((k + 0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hh : ((k + 0 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
      simpa using mul_le_mul (ha _ (by omega) (by omega)) hh (by positivity) hB
    _ = _ := by simp [nsmul_eq_mul]

private theorem reciprocal_sqrt_step (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) := by
  push_cast
  have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1),
    sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]

/-- A critical-line Dirichlet polynomial of length D with coefficients bounded by B
has sup norm at most 2B√D. -/
theorem short_mollifier_sqrt_norm_le (a : ℕ → ℂ) (D : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n, 0 < n → n ≤ D → ‖a n‖ ≤ B) (t : ℝ) :
    ‖tailPartial a (1 / 2) 0 D t‖ ≤ 2 * B * Real.sqrt D := by
  induction D with
  | zero => simp [tailPartial]
  | succ D ih =>
    have hprev := ih (fun n hn hnD => ha n hn (Nat.le_succ_of_le hnD))
    have hsplit : tailPartial a (1 / 2) 0 (D + 1) t =
        tailPartial a (1 / 2) 0 D t + tailTerm a (1 / 2) (D + 1) t := by
      simp [tailPartial_eq_sum_range, Finset.sum_range_succ]
    have hterm : ‖tailTerm a (1 / 2) (D + 1) t‖ ≤
        B * (2 * (Real.sqrt (D + 1 : ℕ) - Real.sqrt D)) := by
      rw [tailTerm_norm a (1 / 2) (by omega) t]
      exact mul_le_mul (ha _ (by omega) (by omega)) (reciprocal_sqrt_step D)
        (Real.rpow_nonneg (by positivity) _) hB
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add hprev hterm).trans ?_)
    exact le_of_eq (by ring)

private theorem actual_zeta_second_dyadic_power_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ S : ℝ, 1 ≤ S →
      (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t)‖ ^ 2) ≤
        K * S ^ (1004 / 1000 : ℝ) := by
  obtain ⟨C, hC, hz⟩ := exists_actual_zeta_fourth_moment_bound
  let k : ℝ := 1000 ^ 4 * (3 : ℝ) ^ (4 / 1000 : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨3 + 3 * C * k, by positivity, ?_⟩
  intro S hS
  have hs : 0 < S := by linarith
  let z (t : ℝ) := riemannZeta ((1 / 2 : ℂ) + Complex.I * t)
  have hc : Continuous z := InghamMollifier.continuous_critical_zeta
  have hHT : 2 * S / 3 ≤ 3 * S := by linarith
  have hcomp : (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 4) ≤ ∫ t in (0 : ℝ)..3 * S, ‖z t‖ ^ 4 := by
    apply intervalIntegral.integral_mono_interval (by linarith) hHT le_rfl
      (Filter.Eventually.of_forall (fun t => by change 0 ≤ ‖z t‖ ^ 4; positivity))
      (hc.norm.pow 4).continuousOn.intervalIntegrable
  have h1 : (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 2) ≤
      (3 * S - 2 * S / 3) + ∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 4 := by
    calc
      _ ≤ ∫ t in 2 * S / 3..3 * S, 1 + ‖z t‖ ^ 4 := by
        apply intervalIntegral.integral_mono_on hHT (hc.norm.pow 2).continuousOn.intervalIntegrable
          (continuous_const.add (hc.norm.pow 4)).continuousOn.intervalIntegrable
        intro t _
        change ‖z t‖ ^ 2 ≤ 1 + ‖z t‖ ^ 4
        nlinarith only [sq_nonneg (‖z t‖ ^ 2 - 1), sq_nonneg ‖z t‖]
      _ = _ := by
        have hi : IntervalIntegrable (fun t => ‖z t‖ ^ 4) volume (2 * S / 3) (3 * S) :=
          (hc.norm.pow 4).continuousOn.intervalIntegrable
        rw [intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) intervalIntegrable_const hi,
          intervalIntegral.integral_const]; simp
  have hpow (x : ℝ) (hx : 0 < x) : (x ^ (1 / 1000 : ℝ)) ^ 4 = x ^ (4 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hlog : Real.log (3 * S) ≤ 1000 * (3 * S) ^ (1 / 1000 : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 3 * S)]
    linarith only [Real.add_one_le_exp (Real.log (3 * S) * (1 / 1000 : ℝ))]
  have hlog4 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 3 * S)) hlog 4
  rw [mul_pow, hpow _ (by positivity), Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) hs.le] at hlog4
  have hlog4' : Real.log (3 * S) ^ 4 ≤ k * S ^ (4 / 1000 : ℝ) := by
    simpa [k, mul_assoc] using hlog4
  have he : S * S ^ (4 / 1000 : ℝ) = S ^ (1004 / 1000 : ℝ) := by
    calc
      _ = S ^ (1 : ℝ) * S ^ (4 / 1000 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]; norm_num
  have hle : S ≤ S ^ (1004 / 1000 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hS (show (1 : ℝ) ≤ 1004 / 1000 by norm_num)
  have hb := hz (3 * S) (by linarith)
  change (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 2) ≤ _
  calc
    _ ≤ 3 * S + C * (3 * S) * Real.log (3 * S) ^ 4 := by
      change (∫ t in (0 : ℝ)..3 * S, ‖z t‖ ^ 4) ≤ _ at hb
      linarith
    _ ≤ 3 * S + C * (3 * S) * (k * S ^ (4 / 1000 : ℝ)) := by gcongr
    _ = 3 * S + 3 * C * k * S ^ (1004 / 1000 : ℝ) := by rw [← he]; ring
    _ ≤ _ := by nlinarith only [hle]

/-- Uniform power saving for the actual zeta times a short bounded-coefficient mollifier
and a block of at most S^(θ/2−0.005) bounded coefficients above the S^θ prefix.
With θ=0.53 the cardinality exponent is 0.26; with θ=0.99 it is 0.49. -/
theorem sparse_middle_mixed_second_power_bound (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S θ : ℝ), 1 ≤ S → ∀ (D : ℕ), (D : ℝ) ≤ S ^ (1 / 1000 : ℝ) →
      ∀ (m a : ℕ → ℂ) (P : Finset ℕ),
      (∀ n, 0 < n → n ≤ D → ‖m n‖ ≤ B) →
      (∀ n ∈ P, ‖a n‖ ≤ 1) →
      (∀ n ∈ P, ⌊S ^ θ⌋₊ < n) →
      (P.card : ℝ) ≤ S ^ (θ / 2 - 5 / 1000) →
      (∫ t in 2 * S / 3..3 * S,
        ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) * tailPartial m (1 / 2) 0 D t *
          selectedCriticalPolynomial P a t‖ ^ 2) ≤ C * S ^ (996 / 1000 : ℝ) := by
  obtain ⟨K, hK, hz⟩ := actual_zeta_second_dyadic_power_bound
  refine ⟨B ^ 2 * K, by positivity, ?_⟩
  intro S θ hS D hD m a P hm ha hlo hcard
  have hs : 0 < S := by linarith
  let z (t : ℝ) := riemannZeta ((1 / 2 : ℂ) + Complex.I * t)
  let M := tailPartial m (1 / 2) 0 D
  let Q := selectedCriticalPolynomial P a
  have hc : Continuous z := InghamMollifier.continuous_critical_zeta
  have hM : Continuous M := continuous_tailPartial _ _ _ _
  have hQ : Continuous Q := selectedCriticalPolynomial_continuous _ _
  have hsupp (t : ℝ) : ‖M t‖ * ‖Q t‖ ≤ B * S ^ (-4 / 1000 : ℝ) := by
    have hm' : ‖M t‖ ≤ B * S ^ (1 / 1000 : ℝ) :=
      (short_mollifier_norm_le m D hB hm t).trans (by
        simpa [mul_comm] using (mul_le_mul_of_nonneg_right hD hB))
    calc
      _ ≤ (B * S ^ (1 / 1000 : ℝ)) * S ^ (-5 / 1000 : ℝ) :=
        mul_le_mul hm' (selectedCriticalPolynomial_norm_le P a hS hcard hlo ha t)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hs]; norm_num
  let w := B ^ 2 * S ^ (-8 / 1000 : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hsq : (B * S ^ (-4 / 1000 : ℝ)) ^ 2 = w := by
    dsimp [w]
    rw [mul_pow, ← Real.rpow_natCast (S ^ (-4 / 1000 : ℝ)) 2, ← Real.rpow_mul hs.le]; norm_num
  change (∫ t in 2 * S / 3..3 * S, ‖z t * M t * Q t‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ t in 2 * S / 3..3 * S, w * ‖z t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (((hc.mul hM).mul hQ).norm.pow 2).continuousOn.intervalIntegrable
        (continuous_const.mul (hc.norm.pow 2)).continuousOn.intervalIntegrable
      intro t _
      change ‖z t * M t * Q t‖ ^ 2 ≤ w * ‖z t‖ ^ 2
      rw [norm_mul, norm_mul, mul_assoc, mul_pow, mul_comm w]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) (hsupp t) 2
    _ = w * (∫ t in 2 * S / 3..3 * S, ‖z t‖ ^ 2) := by rw [intervalIntegral.integral_const_mul]
    _ ≤ w * (K * S ^ (1004 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left (hz S hS) hw
    _ = _ := by
      dsimp [w]
      rw [mul_mul_mul_comm, ← Real.rpow_add hs]; norm_num

end RiemannResearch.Analysis.InghamInverse
