import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.SimultaneousPrimeRows
import RiemannResearch.RH.ActualIntegratedZeroRealTruncation

/-! # Positive samples of the integrated-Chebyshev zero spectrum

The coefficient belongs to the first integral of the explicit formula for
Chebyshev's psi function. All zeros in this file are actual nontrivial zeta
zeros, counted with their actual multiplicities. No cutoff is fixed globally.
The final bounded shifts may depend on the chosen zero, rate and heat scale. -/

noncomputable section
open Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.IntegratedThetaHeatTrace

abbrev ActualZero := ActualZeroHorizontalEnergy.ActualZero

def a (ρ : ActualZero) : ℝ := (ρ : ℂ).im ^ 2 - (ρ : ℂ).re * ((ρ : ℂ).re + 1)
def d (ρ : ActualZero) : ℝ := (2 * (ρ : ℂ).re + 1) * (ρ : ℂ).im
def den (ρ : ActualZero) : ℝ := a ρ ^ 2 + d ρ ^ 2
def mult (ρ : ActualZero) : ℝ := zeroMult (ρ : ℂ)
def coeffRe (ρ : ActualZero) : ℝ := mult ρ * (a ρ / den ρ)
def coeffIm (ρ : ActualZero) : ℝ := mult ρ * (d ρ / den ρ)

theorem coefficient_parts (ρ : ActualZero) :
    let c : ℂ := (mult ρ : ℂ) * (-(((ρ : ℂ) * ((ρ : ℂ) + 1))⁻¹))
    c.re = coeffRe ρ ∧ c.im = coeffIm ρ := by
  let z : ℂ := (ρ : ℂ) * ((ρ : ℂ) + 1)
  have hr : z.re = -a ρ := by
    simp [z, a, Complex.mul_re, Complex.add_re, Complex.add_im]; ring
  have hi : z.im = d ρ := by
    simp [z, d, Complex.mul_im, Complex.add_re, Complex.add_im]; ring
  have hn : Complex.normSq z = den ρ := by
    rw [Complex.normSq_apply, hr, hi]; unfold den; ring
  change (((mult ρ : ℂ) * (-z⁻¹)).re = coeffRe ρ ∧
    ((mult ρ : ℂ) * (-z⁻¹)).im = coeffIm ρ)
  simp [coeffRe, coeffIm, Complex.mul_re, Complex.mul_im, Complex.inv_re,
    Complex.inv_im, hr, hi, hn]
  constructor <;> ring

theorem a_bounds (ρ : ActualZero) :
    0 < a ρ ∧ 1 + (ρ : ℂ).im ^ 2 ≤ 2 * a ρ ∧ |d ρ| ≤ (4/5 : ℝ) * a ρ := by
  let x := (ρ : ℂ).re
  let y := (ρ : ℂ).im
  have hx : 0 < x := ρ.property.2.1
  have hx' : x < 1 := ρ.property.2.2
  have hy : 20 < y ^ 2 := ActualZeroReciprocalConstant.twenty_lt_ordinate_sq ρ
  have hxy : x * (x + 1) ≤ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ x+2 by linarith)]
  have hg : (22/5 : ℝ) ≤ |y| := by
    by_contra! h
    have h' := mul_nonneg (show 0 ≤ 22/5-|y| by linarith)
      (show 0 ≤ 22/5+|y| by positivity)
    nlinarith [sq_abs y]
  have hbig := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 4*|y|+13/5 by positivity)
  change 0 < y^2 - x*(x+1) ∧ 1+y^2 ≤ 2*(y^2-x*(x+1)) ∧
    |(2*x+1)*y| ≤ 4/5*(y^2-x*(x+1))
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*x+1 by linarith)]
  have hxabs := mul_le_mul_of_nonneg_right (show 2*x+1 ≤ 3 by linarith) (abs_nonneg y)
  exact ⟨by linarith, by linarith, by nlinarith [sq_abs y]⟩

theorem den_pos (ρ : ActualZero) : 0 < den ρ := by
  have h := (a_bounds ρ).1
  unfold den
  positivity

theorem mult_pos (ρ : ActualZero) : 0 < mult ρ := by
  exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (zetaSeam.one_le_mult (ρ : ℂ) ρ.property))

theorem coeffRe_pos (ρ : ActualZero) : 0 < coeffRe ρ :=
  mul_pos (mult_pos ρ) (div_pos (a_bounds ρ).1 (den_pos ρ))

theorem coeffIm_abs_le (ρ : ActualZero) : |coeffIm ρ| ≤ (4/5 : ℝ) * coeffRe ρ := by
  rw [coeffIm, coeffRe, abs_mul, abs_div, abs_of_pos (mult_pos ρ), abs_of_pos (den_pos ρ)]
  calc
    mult ρ * (|d ρ| / den ρ) ≤ mult ρ * (((4/5 : ℝ)*a ρ) / den ρ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (a_bounds ρ).2.2
        (den_pos ρ).le) (mult_pos ρ).le
    _ = _ := by ring

theorem coeffRe_le_ordinate (ρ : ActualZero) :
    coeffRe ρ ≤ 2 * RiemannResearch.RH.ParetoHorizontalZeroBridge.ordinateInverseSquareTerm ρ := by
  have hy : 0 < 1 + (ρ : ℂ).im ^ 2 := by positivity
  have h : a ρ / den ρ ≤ 2 / (1 + (ρ : ℂ).im ^ 2) := by
    apply (div_le_div_iff₀ (den_pos ρ) hy).mpr
    have ha := mul_le_mul_of_nonneg_left (a_bounds ρ).2.1 (a_bounds ρ).1.le
    unfold den
    nlinarith [sq_nonneg (d ρ)]
  have h' := mul_le_mul_of_nonneg_left h (mult_pos ρ).le
  change mult ρ * (a ρ / den ρ) ≤ 2 * (mult ρ / (1 + (ρ : ℂ).im ^ 2))
  calc
    _ ≤ _ := h'
    _ = _ := by ring

theorem coeffRe_summable : Summable coeffRe := by
  apply Summable.of_nonneg_of_le (fun ρ => (coeffRe_pos ρ).le) coeffRe_le_ordinate
  exact RiemannResearch.RH.ParetoHorizontalZeroBridge.ordinateInverseSquareTerm_summable.mul_left 2

def displacement (ρ : ActualZero) : ℝ := (ρ : ℂ).re - 1/2
def rate (b : ℝ) (ρ : ActualZero) : ℝ :=
  displacement ρ + b * (displacement ρ ^ 2 - (ρ : ℂ).im ^ 2)
def freq (b : ℝ) (ρ : ActualZero) : ℝ := (ρ : ℂ).im * (1 + 2*b*displacement ρ)
def phase (ρ : ActualZero) (θ : ℝ) : ℝ :=
  coeffRe ρ * Real.cos θ - coeffIm ρ * Real.sin θ
def term (b t : ℝ) (ρ : ActualZero) : ℝ := phase ρ (freq b ρ * t) * Real.exp (rate b ρ * t)
def trace (b t : ℝ) : ℝ := ∑' ρ : ActualZero, term b t ρ

theorem phase_abs_le (ρ : ActualZero) (θ : ℝ) : |phase ρ θ| ≤ 2 * coeffRe ρ := by
  have hc := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩) (coeffRe_pos ρ).le
  have hs := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩) (abs_nonneg (coeffIm ρ))
  have ha := coeffIm_abs_le ρ
  unfold phase
  calc
    _ ≤ |coeffRe ρ * Real.cos θ| + |coeffIm ρ * Real.sin θ| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_pos (coeffRe_pos ρ)]
      linarith [coeffRe_pos ρ]

theorem phase_lower (ρ : ActualZero) (θ : ℝ) (h : 2/3 ≤ Real.cos θ) :
    coeffRe ρ / 15 ≤ phase ρ θ := by
  have hcos := mul_self_le_mul_self (by norm_num : 0 ≤ (2/3 : ℝ)) h
  have hsc := Real.sin_sq_add_cos_sq θ
  have hs : |Real.sin θ| ≤ 3/4 := by
    by_contra! hh
    have hh' := mul_self_lt_mul_self (by norm_num : 0 ≤ (3/4 : ℝ)) hh
    nlinarith [sq_abs (Real.sin θ)]
  have him := mul_le_mul (coeffIm_abs_le ρ) hs (abs_nonneg _) (by
    have h' := coeffRe_pos ρ; positivity)
  have hab := le_abs_self (coeffIm ρ * Real.sin θ)
  rw [abs_mul] at hab
  have hre := mul_le_mul_of_nonneg_left h (coeffRe_pos ρ).le
  unfold phase
  linarith

theorem rate_bound (b : ℝ) (hb : 0 ≤ b) (ρ : ActualZero) :
    rate b ρ ≤ 1/2 + b/4 - b*(ρ : ℂ).im ^ 2 := by
  have h₁ : -(1/2 : ℝ) ≤ displacement ρ := by
    unfold displacement; linarith [ρ.property.2.1]
  have h₂ : displacement ρ ≤ 1/2 := by
    unfold displacement; linarith [ρ.property.2.2]
  have hd : displacement ρ ^ 2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2 - displacement ρ by linarith)
      (show 0 ≤ 1/2 + displacement ρ by linarith)]
  have h := mul_le_mul_of_nonneg_left hd hb
  unfold rate
  linarith

theorem finite_large_rates (b ell : ℝ) (hb : 0 < b) :
    {ρ : ActualZero | ell < rate b ρ}.Finite := by
  let Y := (1/2 + b/4 - ell)/b + 1
  refine (RiemannResearch.RH.ActualIntegratedZeroRealTruncation.finite_headSet Y).subset ?_
  intro ρ hρ
  change ell < rate b ρ at hρ
  change |(ρ : ℂ).im| ≤ Y
  have hr := rate_bound b hb.le ρ
  have hs : (ρ : ℂ).im ^ 2 ≤ (1/2 + b/4 - ell)/b :=
    (le_div_iff₀ hb).mpr (by linarith)
  dsimp [Y]
  nlinarith [sq_nonneg (|(ρ : ℂ).im| - 1/2), sq_abs (ρ : ℂ).im]

theorem summable_term (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) : Summable (term b t) := by
  apply Summable.of_norm_bounded (coeffRe_summable.mul_left (2 * Real.exp ((1/2+b/4)*t)))
  intro ρ
  rw [Real.norm_eq_abs, term, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hr := rate_bound b hb ρ
  have hbr := mul_nonneg hb (sq_nonneg (ρ : ℂ).im)
  have he := Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
    (show rate b ρ ≤ 1/2+b/4 by linarith) ht
  have h := mul_le_mul (phase_abs_le ρ (freq b ρ * t)) he (Real.exp_pos _).le
    (by have h' := coeffRe_pos ρ; positivity)
  linarith

theorem exponent_parts (b : ℝ) (ρ : ActualZero) :
    let z : ℂ := (ρ : ℂ) - ((1/2 : ℝ) : ℂ)
    let w : ℂ := z + (b : ℂ) * z ^ 2
    w.re = rate b ρ ∧ w.im = freq b ρ := by
  dsimp
  constructor <;>
    simp [rate, freq, displacement, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring

/-- Identify the real term with the multiplicity-weighted complex heat spectrum
of the first Chebyshev integral. -/
theorem term_eq_complex_re (b t : ℝ) (ρ : ActualZero) :
    let z : ℂ := (ρ : ℂ) - ((1/2 : ℝ) : ℂ)
    let c : ℂ := (mult ρ : ℂ) * (-(((ρ : ℂ) * ((ρ : ℂ) + 1))⁻¹))
    term b t ρ = (c * Complex.exp ((t : ℂ) * (z + (b : ℂ) * z ^ 2))).re := by
  let z : ℂ := (ρ : ℂ) - ((1/2 : ℝ) : ℂ)
  let w : ℂ := z + (b : ℂ) * z ^ 2
  let c : ℂ := (mult ρ : ℂ) * (-(((ρ : ℂ) * ((ρ : ℂ) + 1))⁻¹))
  have hc : c.re = coeffRe ρ ∧ c.im = coeffIm ρ := coefficient_parts ρ
  have hw : w.re = rate b ρ ∧ w.im = freq b ρ := exponent_parts b ρ
  change term b t ρ = (c * Complex.exp ((t : ℂ) * w)).re
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, hc.1, hc.2,
    hw.1, hw.2, term, phase]
  rw [mul_comm t (rate b ρ), mul_comm t (freq b ρ)]
  ring

/-- Near every sufficiently large cutoff, an actual zero whose heat rate
exceeds ell yields an exponentially large reading. The error has only rate ell.
The shifts are drawn from one finite set for every positive target T. -/
theorem finite_shift_lower (b ell : ℝ) (hb : 0 < b) (ρ₀ : ActualZero)
    (h₀ : ell < rate b ρ₀) :
    ∃ S : Finset ℝ, (∀ r ∈ S, 0 < r) ∧
      ∀ T : ℝ, 0 < T → ∃ r ∈ S, 0 ≤ T-r →
        coeffRe ρ₀ / 15 * Real.exp (rate b ρ₀ * (T-r)) -
          (∑' ρ : ActualZero, coeffRe ρ) * (2 * Real.exp (ell*(T-r))) ≤ trace b (T-r) := by
  classical
  let head := (finite_large_rates b ell hb).toFinset
  have hh (ρ : ActualZero) : ρ ∈ head ↔ ell < rate b ρ := by
    exact Set.Finite.mem_toFinset _
  obtain ⟨S,hpos,hS⟩ :=
    PrimePhasePassage.SharedArray.finite_phase_shifts (fun ρ : ↥head => freq b ρ.val)
  refine ⟨S,hpos,fun T hT => ?_⟩
  obtain ⟨r,hr,halign⟩ := hS T hT
  refine ⟨r,hr,fun ht => ?_⟩
  let t := T-r
  let A := coeffRe ρ₀ / 15 * Real.exp (rate b ρ₀ * t)
  let K := 2 * Real.exp (ell*t)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsum := (hasSum_ite_eq ρ₀ A).sub (coeffRe_summable.hasSum.mul_right K)
  have hl (ρ : ActualZero) :
      (if ρ = ρ₀ then A else 0) - coeffRe ρ * K ≤ term b t ρ := by
    have hcost := mul_nonneg (coeffRe_pos ρ).le hK
    by_cases hg : ell < rate b ρ
    · have hx := phase_lower ρ (freq b ρ*t) (halign ⟨ρ,(hh ρ).mpr hg⟩)
      have hx' := mul_le_mul_of_nonneg_right hx (Real.exp_pos (rate b ρ*t)).le
      have hnon := mul_nonneg (show 0 ≤ coeffRe ρ / 15 by
        have hp := coeffRe_pos ρ; positivity) (Real.exp_pos (rate b ρ*t)).le
      by_cases he : ρ = ρ₀
      · subst ρ
        rw [if_pos rfl]
        exact (sub_le_self A hcost).trans hx'
      · simp only [if_neg he, term]
        linarith
    · have he : ρ ≠ ρ₀ := by rintro rfl; exact hg h₀
      rw [if_neg he]
      have hp := (abs_le.mp (phase_abs_le ρ (freq b ρ*t))).1
      have hex := Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right (le_of_not_gt hg) ht
      calc
        0 - coeffRe ρ * K = -(2*coeffRe ρ) * Real.exp (ell*t) := by dsimp [K]; ring
        _ ≤ -(2*coeffRe ρ) * Real.exp (rate b ρ*t) :=
          mul_le_mul_of_nonpos_left hex (by linarith [coeffRe_pos ρ])
        _ ≤ term b t ρ := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  have hle := hsum.summable.tsum_le_tsum hl (summable_term b t hb.le ht)
  rw [hsum.tsum_eq] at hle
  exact hle

#print axioms coefficient_parts
#print axioms finite_shift_lower
end RiemannResearch.Analysis.IntegratedThetaHeatTrace
