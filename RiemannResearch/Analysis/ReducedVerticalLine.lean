import RiemannResearch.Analysis.ReducedDirichlet
import RiemannResearch.Analysis.ShiftedXiPrimeEvaluation
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# A fixed vertical line for the ordinary Dirichlet series question

One repeated zero yields a positive Poisson term on Re s = 10 at its own
height. The full prime term is uniformly small on that line. Hence a single
one-sided estimate on the line would produce the ordinary series.
It even suffices to test the heights in 90ℤ with a tighter threshold.
-/

noncomputable section
open Zeta23
open LiCriterion hiding logDeriv
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.ReducedZeta
open CompanionPoisson IntegerPrimeDirichletTail ShiftedXiPrimeEvaluation

private theorem prime_bound {s : ℂ} (h : s.re = 10) :
    ‖LSeries (fun j => (Λ j : ℂ)) s‖ ≤ 1 / 1000 := by
  have hs : 1 < s.re := by linarith
  have hsum : Summable (fun j => ‖LSeries.term (fun i => (Λ i : ℂ)) s j‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  refine (norm_tsum_le_tsum_norm hsum).trans (le_trans ?_ primeTen_le_one_thousandth)
  apply hsum.tsum_le_tsum _ (coeff_summable (by norm_num))
  intro j
  by_cases hj : j = 0
  · rw [hj, LSeries.term_zero, norm_zero]
    exact coeff_nonneg _ _
  rw [LSeries.norm_term_eq, if_neg hj, h, show (10:ℝ) = ((10:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact le_rfl

private def pole (s : ℂ) (y : ℝ) := s - 1/2 - (y:ℂ) * Complex.I

private theorem pole_re {s : ℂ} (h : s.re = 10) (y : ℝ) :
    (pole s y).re = 19/2 := by norm_num [pole, h]

private theorem pole_ne {s : ℂ} (h : s.re = 10) (y : ℝ) : pole s y ≠ 0 := by
  intro he
  have hr := pole_re h y
  rw [he, Complex.zero_re] at hr
  norm_num at hr

private theorem split_re {s : ℂ} (h : s.re = 10) (ρ : NontrivialZero) :
    (slope ρ s).re = excess ρ / 2 *
      ((pole s ρ.val.im)⁻¹.re + (pole s (-ρ.val.im))⁻¹.re) := by
  have he : pole s ρ.val.im * pole s (-ρ.val.im) = quad ρ s := by
    unfold pole quad
    push_cast
    linear_combination -((ρ.val.im : ℂ)^2) * Complex.I_sq
  have hs : slope ρ s = (excess ρ : ℂ) / 2 *
      ((pole s ρ.val.im)⁻¹ + (pole s (-ρ.val.im))⁻¹) := by
    unfold slope
    rw [← he]
    have hu := pole_ne h ρ.val.im
    have hv := pole_ne h (-ρ.val.im)
    field_simp
    unfold pole
    push_cast
    ring
  rw [hs]
  simp [Complex.mul_re]

private theorem inv_nonneg {s : ℂ} (h : s.re = 10) (y : ℝ) :
    0 ≤ (pole s y)⁻¹.re := by
  rw [Complex.inv_re, pole_re h]
  exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)

theorem multiple_peak (rh : RiemannHypothesis) {z : ℂ}
    (hz : IsNontrivialZero z) (hm : zeroMult z ≠ 1)
    {s : ℂ} (h : s.re = 10) :
    (19/2) / ((19/2)^2 + (s.im-z.im)^2) / 2 - 1/1000 ≤ (-logDeriv reduced s).re := by
  let ρ : NontrivialZero := ⟨z,hz⟩
  have hm' : (2:ℝ) ≤ zeroMult ρ.val := by
    have hn := zetaSeam.one_le_mult _ hz
    exact_mod_cast (show 2 ≤ zeroMult z by omega)
  have he : 1 ≤ excess ρ := by unfold excess; linarith
  have hv : (19/2) / ((19/2)^2 + (s.im-z.im)^2) / 2 ≤ (slope ρ s).re := by
    have hh : (pole s ρ.val.im)⁻¹.re = (19/2) / ((19/2)^2 + (s.im-z.im)^2) := by
      rw [Complex.inv_re, Complex.normSq_apply, pole_re h]
      have hi : (pole s ρ.val.im).im = s.im - z.im := by
        change (pole s z.im).im = _
        simp [pole]
      rw [hi]
      ring
    rw [split_re h, ← hh]
    have p := inv_nonneg h ρ.val.im
    have q := inv_nonneg h (-ρ.val.im)
    linarith only [q, mul_nonneg (sub_nonneg.mpr he) (add_nonneg p q)]
  obtain ⟨_,ht,hd⟩ := prime_and_excess rh (s:=s) (by linarith)
  have hs := Complex.hasSum_re ht.hasSum
  have hw := hs.summable.le_tsum ρ (fun i _ => by
    rw [split_re h]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (mult_ge_one i)) (by norm_num))
      (add_nonneg (inv_nonneg h _) (inv_nonneg h _)))
  rw [hs.tsum_eq] at hw
  rw [hd, Complex.add_re]
  have hp := (abs_le.mp ((Complex.abs_re_le_norm _).trans (prime_bound h))).1
  linarith only [hv, hw, hp]

/-- Uniform control on one vertical line, without a coefficient ansatz. -/
theorem series_iff_line (rh : RiemannHypothesis) :
    Representable ↔ ∀ s : ℂ, s.re = 10 → (-logDeriv reduced s).re ≤ 1/20 := by
  rw [representable_iff_simple rh]
  constructor
  · intro hs s h
    rw [← (canonical_series hs (s:=s) (by linarith)).2]
    exact (Complex.re_le_norm _).trans ((prime_bound h).trans (by norm_num))
  · intro h z hz
    by_contra hm
    let s : ℂ := 10 + (z.im : ℂ) * Complex.I
    have hr : s.re = 10 := by simp [s]
    have hi : s.im = z.im := by simp [s]
    have ht := multiple_peak rh hz hm hr
    have hbad := ht.trans (h s hr)
    rw [hi, sub_self] at hbad
    norm_num at hbad

/-- Samples spaced ninety units apart suffice. No zero ordinates need
to be selected in the hypothesis. -/
theorem series_iff_samples (rh : RiemannHypothesis) :
    Representable ↔ ∀ k : ℤ, (-logDeriv reduced (10 + 90 * (k:ℂ) * Complex.I)).re ≤ 1/1000 := by
  rw [representable_iff_simple rh]
  constructor
  · intro hs k
    let s : ℂ := 10 + 90 * (k:ℂ) * Complex.I
    have hr : s.re = 10 := by simp [s]
    change (-logDeriv reduced s).re ≤ _
    rw [← (canonical_series hs (s:=s) (by linarith)).2]
    exact (Complex.re_le_norm _).trans (prime_bound hr)
  · intro h z hz
    by_contra hm
    let k : ℤ := ⌊z.im / 90 + 1/2⌋
    have hl : (k:ℝ) ≤ z.im / 90 + 1/2 := Int.floor_le _
    have hu : z.im / 90 + 1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    let s : ℂ := 10 + 90 * (k:ℂ) * Complex.I
    have hr : s.re = 10 := by simp [s]
    have hi : s.im = 90 * (k:ℝ) := by simp [s]
    have hb : (s.im-z.im)^2 ≤ 45^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 45-(s.im-z.im) by linarith only [hi,hl])
        (show 0 ≤ 45+(s.im-z.im) by linarith only [hi,hu])]
    have hx : (2:ℝ)/1000 < (19/2)/((19/2)^2 + (s.im-z.im)^2)/2 := by
      rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2), lt_div_iff₀ (by positivity)]
      linarith only [hb]
    have hs : (-logDeriv reduced s).re ≤ 1/1000 := h k
    linarith only [hx, multiple_peak rh hz hm hr, hs]

/-- info: 'RiemannResearch.Analysis.ReducedZeta.series_iff_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms series_iff_samples

/-- info: 'RiemannResearch.Analysis.ReducedZeta.series_iff_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms series_iff_line
end RiemannResearch.Analysis.ReducedZeta
