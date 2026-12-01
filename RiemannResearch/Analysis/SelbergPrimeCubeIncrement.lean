import RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
import RiemannResearch.Analysis.PrimeDirichletHighMoment
import RiemannResearch.RH.WeilExplicitFormula.Chebyshev
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform elementary increment bound for Selberg's prime sine polynomial

The shifted coefficients are estimated by splitting at a logarithmic cutoff,
using the first Mertens theorem on each side. The finite mean value is the
repository's Montgomery--Vaughan prime polynomial estimate. This is the
polynomial ingredient of the unshifted Selberg second-moment route to actual
zero windows. See Goldston, Theorem 8 (10.5), arXiv:math/0412313. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open PrimeMoment

/-- All ordinary primes up to the specified real height. -/
def primeCutoff (Y : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊Y⌋₊).filter Nat.Prime

private def coef (h : ℝ) (p : ℕ) : ℂ :=
  (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (dirichletPhase h p - 1)

private theorem phase_add (t h : ℝ) (p : ℕ) :
    dirichletPhase (t+h) p = dirichletPhase h p * dirichletPhase t p := by
  unfold dirichletPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_im (t : ℝ) (p : ℕ) :
    (dirichletPhase t p).im = Real.sin (t * Real.log p) := by
  simp only [dirichletPhase, Complex.exp_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, Real.exp_zero]
  rw [mul_comm]

private theorem poly_increment (s : Finset ℕ) (t h : ℝ) :
    polynomial s (t+h) - polynomial s t =
      -(∑ p ∈ s, coef h p * dirichletPhase t p).im / Real.pi := by
  rw [Complex.im_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  unfold polynomial
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← phase_im, ← phase_im, phase_add]
  rw [show coef h p * dirichletPhase t p =
      (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (dirichletPhase h p * dirichletPhase t p -
        dirichletPhase t p) by unfold coef; ring]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    zero_mul, add_zero, mul_inv_rev, div_eq_mul_inv]
  ring

private theorem coef_norm_sq (h : ℝ) {p : ℕ} (hp : 0 < p) :
    ‖coef h p‖ ^ 2 = ‖dirichletPhase h p - 1‖ ^ 2 / p := by
  have hp' : 0 ≤ (p : ℝ) := by positivity
  rw [coef, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hp']
  ring

private theorem phase_le (h : ℝ) (p : ℕ) (hh : 0 ≤ h) (hp : 1 ≤ p) :
    ‖dirichletPhase h p - 1‖ ≤ h * Real.log p := by
  have he : dirichletPhase h p = Complex.exp (Complex.I * ((h * Real.log p : ℝ) : ℂ)) := by
    unfold dirichletPhase
    congr 1
    push_cast
    ring
  rw [he]
  have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh hl)] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := h * Real.log p))

private theorem phase_le_two (h : ℝ) (p : ℕ) :
    ‖dirichletPhase h p - 1‖ ≤ 2 := by
  have hn : ‖dirichletPhase h p‖ = 1 := by
    simp only [dirichletPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, mul_one, add_zero, sub_zero, Real.exp_zero]
  simpa only [hn, norm_one, one_add_one_eq_two] using
    (norm_sub_le (dirichletPhase h p) (1 : ℂ))

private theorem prime_log_mass {s : Finset ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p : ℝ) ≤ x) :
    ∑ p ∈ s, Real.log p / (p : ℝ) ≤ Real.log x + (Real.log 4 + 4) := by
  calc
    _ = ∑ p ∈ s, ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hs p hp).1]
    _ ≤ ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_Ioc.mpr ⟨(hs p hp).1.pos, Nat.le_floor (hs p hp).2⟩
      · intro p _ _
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ _ := by linarith only [(abs_le.mp (Zeta23.Cheb.mertensFirst hx)).2]

/-- Finite two-range coefficient bound with no hypothesis on zeta. -/
private theorem coef_mass {Y a h : ℝ} (hY : 1 ≤ Y) (ha : 0 < a) (hh : 0 ≤ h)
    (haM : Real.log 4 + 4 ≤ a) (hW : a ≤ Real.log Y) :
    ∑ p ∈ primeCutoff Y, ‖coef h p‖ ^ 2 ≤ 2 * (h*a)^2 + 8 * Real.log Y / a := by
  classical
  let s := primeCutoff Y
  let lo := s.filter (fun p : ℕ => (p : ℝ) ≤ Real.exp a)
  let hi := s.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.exp a)
  have hs {p : ℕ} (hp : p ∈ s) : Nat.Prime p ∧ (p : ℝ) ≤ Y := by
    obtain ⟨hm, hprime⟩ := Finset.mem_filter.mp hp
    exact ⟨hprime, (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2).trans
      (Nat.floor_le (zero_le_one.trans hY))⟩
  have hlo : ∑ p ∈ lo, ‖coef h p‖ ^ 2 ≤ (h^2*a) * (a + (Real.log 4 + 4)) := by
    have hmass := prime_log_mass (s := lo) (x := Real.exp a)
      (Real.one_le_exp ha.le) (fun p hp => ⟨(hs (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩)
    rw [Real.log_exp] at hmass
    calc
      _ ≤ ∑ p ∈ lo, (h^2*a) * (Real.log p / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hprime := (hs (Finset.mem_filter.mp hp).1).1
        have hp' : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
        have hlog := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hprime.one_le)
        have hla : Real.log (p : ℝ) ≤ a := (Real.log_le_iff_le_exp hp').mpr
          (Finset.mem_filter.mp hp).2
        rw [coef_norm_sq h hprime.pos, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hp'.le
        calc
          _ ≤ (h * Real.log p)^2 := pow_le_pow_left₀ (norm_nonneg _)
            (phase_le h p hh hprime.one_le) 2
          _ ≤ _ := by
            have hsq := mul_nonneg (sq_nonneg h) (mul_nonneg hlog (sub_nonneg.mpr hla))
            nlinarith only [hsq]
      _ = (h^2*a) * ∑ p ∈ lo, Real.log p / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have hhi : ∑ p ∈ hi, ‖coef h p‖ ^ 2 ≤ (4/a) * (Real.log Y + (Real.log 4 + 4)) := by
    have hmass := prime_log_mass (s := hi) hY (fun p hp => hs (Finset.mem_filter.mp hp).1)
    calc
      _ ≤ ∑ p ∈ hi, (4/a) * (Real.log p / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hprime := (hs (Finset.mem_filter.mp hp).1).1
        have hp' : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
        have hal : a ≤ Real.log (p : ℝ) :=
          ((Real.lt_log_iff_exp_lt hp').mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)).le
        rw [coef_norm_sq h hprime.pos, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hp'.le
        have h4 : ‖dirichletPhase h p-1‖^2 ≤ 4 := by
          calc
            _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (phase_le_two h p) 2
            _ = 4 := by norm_num
        apply h4.trans
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ ha).mpr (by linarith)
      _ = (4/a) * ∑ p ∈ hi, Real.log p / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have hadd : (∑ p ∈ lo, ‖coef h p‖^2) + (∑ p ∈ hi, ‖coef h p‖^2) =
      ∑ p ∈ s, ‖coef h p‖^2 := by
    exact Finset.sum_filter_add_sum_filter_not s (fun p : ℕ => (p : ℝ) ≤ Real.exp a) _
  rw [← hadd]
  have hu₁ := mul_le_mul_of_nonneg_left (show a + (Real.log 4 + 4) ≤ 2*a by linarith)
    (show 0 ≤ h^2*a by positivity)
  have hu₂ := mul_le_mul_of_nonneg_left
    (show Real.log Y + (Real.log 4 + 4) ≤ 2*Real.log Y by linarith)
    (show 0 ≤ 4/a by positivity)
  calc
    _ ≤ h^2*a*(2*a) + (4/a)*(2*Real.log Y) := add_le_add (hlo.trans hu₁) (hhi.trans hu₂)
    _ = _ := by ring

private theorem increment_integral_le (Y T h : ℝ) (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, (polynomial (primeCutoff Y) (t+h)-polynomial (primeCutoff Y) t)^2) ≤
      (T + 52 * (⌊Y⌋₊ : ℝ)) * ∑ p ∈ primeCutoff Y, ‖coef h p‖^2 := by
  classical
  let s := primeCutoff Y
  have H := integral_primeDirichlet_norm_pow_le (fun n : s => (n : ℕ))
    (fun n => (Finset.mem_filter.mp n.property).2) Subtype.val_injective
    (fun n : s => coef h n) 1 ⌊Y⌋₊
    (fun n => (Finset.mem_Ioc.mp (Finset.mem_filter.mp n.property).1).2) 0 T hT
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, mul_one, sub_zero] at H
  have hsum (t : ℝ) : (∑ x : s, coef h (x:ℕ) * dirichletPhase t (x:ℕ)) =
      ∑ p ∈ s, coef h p * dirichletPhase t p :=
    Finset.sum_coe_sort s (fun p : ℕ => coef h p * dirichletPhase t p)
  have hmass : (∑ x : s, ‖coef h (x:ℕ)‖^2) = ∑ p ∈ s, ‖coef h p‖^2 :=
    Finset.sum_coe_sort s (fun p : ℕ => ‖coef h p‖ ^ 2)
  simp_rw [hsum, hmass] at H
  apply le_trans _ H
  apply intervalIntegral.integral_mono_on hT
  · unfold polynomial
    exact (by fun_prop : Continuous (fun t : ℝ =>
      ((∑ p ∈ s, -(Real.pi * Real.sqrt p)⁻¹ * Real.sin ((t+h)*Real.log p)) -
      ∑ p ∈ s, -(Real.pi * Real.sqrt p)⁻¹ * Real.sin (t*Real.log p)) ^ 2)).intervalIntegrable _ _
  · unfold dirichletPhase
    apply Continuous.intervalIntegrable
    fun_prop
  · intro t _
    rw [poly_increment]
    let z := ∑ p ∈ s, coef h p * dirichletPhase t p
    change (-z.im / Real.pi)^2 ≤ ‖z‖^2
    rw [← sq_abs (-z.im / Real.pi)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_div, abs_neg, abs_of_pos Real.pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans
      (Complex.abs_im_le_norm _)

/-- At the fixed unfolded widths k³ the normalized prime increment is O(k²),
with an absolute constant and a height threshold allowed to depend on k. -/
theorem eventually_prime_increment_cube :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k → ∀ᶠ T : ℝ in atTop,
      (∫ t in (0:ℝ)..T, (polynomial (primeCutoff (2*T))
        (t + k^3/(Real.log T/(2*Real.pi))) - polynomial (primeCutoff (2*T)) t)^2) ≤
        T*C*k^2 := by
  let D := 4 * Real.pi
  refine ⟨105*(2*D^2+8), by dsimp [D]; positivity, ?_⟩
  intro k hk
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log 4+4)*k^2)] with T hT hL
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hY : 1 ≤ 2*T := by linarith
  let W := Real.log (2*T)
  let a := W/k^2
  let h := k^3/(Real.log T/(2*Real.pi))
  have hW : Real.log T ≤ W := Real.log_le_log ht (by linarith)
  have hW2 : W ≤ 2*Real.log T := by
    dsimp [W]; rw [Real.log_mul (by norm_num) ht.ne']
    linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) hT]
  have haM : Real.log 4 + 4 ≤ a := (le_div_iff₀ (sq_pos_of_pos hk0)).mpr (hL.trans hW)
  have ha : 0 < a := div_pos (hl.trans_le hW) (sq_pos_of_pos hk0)
  have haW : a ≤ W := div_le_self (hl.trans_le hW).le (by nlinarith [sq_nonneg (k-1)])
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hha : h*a ≤ D*k := by
    have hform : h*a = (2*Real.pi*k)*W/Real.log T := by
      dsimp [h,a]; field_simp [hl.ne', hk0.ne', Real.pi_ne_zero]
    rw [hform]
    apply (div_le_iff₀ hl).mpr
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_left hW2 (show 0 ≤ 2*Real.pi*k by positivity)]
  have hratio : W / a = k^2 := by dsimp [a]; field_simp [(hl.trans_le hW).ne', hk0.ne']
  have hmass := coef_mass hY ha hh haM haW
  have hmass' : (∑ p ∈ primeCutoff (2*T), ‖coef h p‖^2) ≤ (2*D^2+8)*k^2 := by
    have hp := pow_le_pow_left₀ (mul_nonneg hh ha.le) hha 2
    change _ ≤ 2*(h*a)^2 + 8 * W / a at hmass
    rw [mul_div_assoc, hratio] at hmass
    nlinarith only [hmass,hp]
  have hlen : T + 52 * (⌊2*T⌋₊ : ℝ) ≤ 105*T := by
    linarith only [Nat.floor_le (show 0 ≤ 2*T by positivity)]
  change (∫ t in (0:ℝ)..T, (polynomial (primeCutoff (2*T)) (t+h) -
    polynomial (primeCutoff (2*T)) t)^2) ≤ _
  exact (increment_integral_le _ _ _ ht.le).trans ((mul_le_mul hlen hmass'
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq (by ring))

private theorem increment_fourth_integral_le (Y T h : ℝ) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T,
      |polynomial (primeCutoff Y) (t+h) - polynomial (primeCutoff Y) t|^4) ≤
      (T + 52 * (⌊Y⌋₊ : ℝ)^2) * 2 * (∑ p ∈ primeCutoff Y, ‖coef h p‖^2)^2 := by
  classical
  let s := primeCutoff Y
  have H := integral_primeDirichlet_norm_pow_le (fun n : s => (n : ℕ))
    (fun n => (Finset.mem_filter.mp n.property).2) Subtype.val_injective
    (fun n : s => coef h n) 2 ⌊Y⌋₊
    (fun n => (Finset.mem_Ioc.mp (Finset.mem_filter.mp n.property).1).2) 0 T hT
  simp only [Nat.reduceMul, show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat, sub_zero] at H
  have hsum (t : ℝ) : (∑ x : s, coef h (x:ℕ) * dirichletPhase t (x:ℕ)) =
      ∑ p ∈ s, coef h p * dirichletPhase t p :=
    Finset.sum_coe_sort s (fun p : ℕ => coef h p * dirichletPhase t p)
  have hmass : (∑ x : s, ‖coef h (x:ℕ)‖^2) = ∑ p ∈ s, ‖coef h p‖^2 :=
    Finset.sum_coe_sort s (fun p : ℕ => ‖coef h p‖^2)
  simp_rw [hsum, hmass] at H
  apply le_trans _ H
  apply intervalIntegral.integral_mono_on hT
  · unfold polynomial
    apply Continuous.intervalIntegrable
    fun_prop
  · unfold dirichletPhase
    apply Continuous.intervalIntegrable
    fun_prop
  · intro t _
    rw [poly_increment]
    let z := ∑ p ∈ s, coef h p * dirichletPhase t p
    change |(-z.im / Real.pi)|^4 ≤ ‖z‖^4
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_div, abs_neg, abs_of_pos Real.pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans
      (Complex.abs_im_le_norm _)

/-- At fixed unfolded width the prime increment has bounded normalized fourth moment.
The square-root cutoff is the one in Selberg's unshifted fourth-moment approximation
at height `2*T` (Goldston, Theorem 8, equation (10.5)). -/
theorem eventually_prime_increment_fourth {r : ℝ} (hr : 0 ≤ r) :
    ∃ U : ℝ, ∀ᶠ T : ℝ in atTop,
      (∫ t in (0 : ℝ)..T,
        |polynomial (primeCutoff (Real.sqrt (2*T))) (t+r/(Real.log T/(2*Real.pi))) -
         polynomial (primeCutoff (Real.sqrt (2*T))) t|^4) ≤ T*U := by
  let B := 2 * (2 * Real.pi * r)^2 + 8
  refine ⟨210 * B^2, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop ((Real.exp (Real.log 4 + 4))^2)] with T hT hcut
  let Y := Real.sqrt (2*T)
  let W := Real.log Y
  let h := r / (Real.log T / (2*Real.pi))
  have ht : 0 < T := by linarith only [hT]
  have hl : 0 < Real.log T := Real.log_pos (by linarith only [hT])
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hY : 1 ≤ Y := calc
    (1 : ℝ) = Real.sqrt (1^2) := (Real.sqrt_sq zero_le_one).symm
    _ ≤ Y := Real.sqrt_le_sqrt (by linarith only [hT])
  have hYT : Y ≤ T := calc
    Y ≤ Real.sqrt (T^2) := Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hT)])
    _ = T := Real.sqrt_sq ht.le
  have hM : Real.log 4 + 4 ≤ W := calc
    _ = Real.log (Real.exp (Real.log 4 + 4)) := (Real.log_exp _).symm
    _ ≤ W := Real.log_le_log (Real.exp_pos _) (calc
      Real.exp (Real.log 4+4) = Real.sqrt ((Real.exp (Real.log 4+4))^2) :=
        (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ ≤ Y := Real.sqrt_le_sqrt (by linarith only [hcut, ht]))
  have hW : 0 < W := by linarith only [hM, Real.log_nonneg (by norm_num : 1 ≤ (4:ℝ))]
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hu : h * W ≤ 2 * Real.pi * r := calc
    _ ≤ h * Real.log T := mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hY) hYT) hh
    _ = 2 * Real.pi * r := by dsimp [h]; field_simp [hl.ne', Real.pi_ne_zero]
                                <;> ring
  have hs := coef_mass hY hW hh hM (le_refl W)
  have hm : (∑ p ∈ primeCutoff Y, ‖coef h p‖^2) ≤ B := by
    change _ ≤ 2*(h*W)^2 + 8*W/W at hs
    have he : 8*W/W = 8 := by field_simp [hW.ne']
    rw [he] at hs
    dsimp only [B]
    linarith only [hs, pow_le_pow_left₀ (mul_nonneg hh hW.le) hu 2]
  have hlen : T + 52 * (⌊Y⌋₊ : ℝ)^2 ≤ 105*T := by
    have he : Y^2 = 2*T := Real.sq_sqrt (by positivity)
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hY0) 2, he]
  have hn : 0 ≤ ∑ p ∈ primeCutoff Y, ‖coef h p‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact (increment_fourth_integral_le Y T h ht.le).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_right hlen (by norm_num : 0 ≤ (2:ℝ)))
      (pow_le_pow_left₀ hn hm 2) (sq_nonneg _) (by positivity)).trans_eq (by ring))

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
