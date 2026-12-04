import RiemannResearch.Analysis.PrimeBoundaryMaskContour
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Exact averaging of the translated prime polynomial

A fixed ordinate t is covered by the continuum of centers from t-h to t+h.
The mean of its k-th phase is sinc(k u h). Dividing the kth coefficient
before applying the argument principle removes this attenuation exactly.
-/

noncomputable section
open Complex Set MeasureTheory Zeta23
open scoped BigOperators
open RiemannResearch.Analysis.OrdinateLagPhase
open RiemannResearch.Analysis.ZeroOrdinate (finitePhaseKernel integral_phase_eq_finitePhaseKernel)

namespace RiemannResearch.Analysis.PrimeBoundaryMask

private theorem integral_symmetric_phase {h : ℝ} (hh : 0 < h) (v : ℝ) :
    (∫ t in -h..h, OrdinateLagPhase.phase v t) = ((2 * h * Real.sinc (v * h) : ℝ) : ℂ) := by
  have hp (t : ℝ) : OrdinateLagPhase.phase v t = Complex.exp (((v : ℂ) * I) * (t : ℂ)) := by
    unfold OrdinateLagPhase.phase
    congr 1
    push_cast
    ring
  simp_rw [hp]
  rw [integral_phase_eq_finitePhaseKernel]
  by_cases hv : v = 0
  · subst v
    simp [finitePhaseKernel] <;> ring
  · have hc : (v : ℂ) ≠ 0 := by exact_mod_cast hv
    have hch : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have ha (x : ℝ) : Complex.exp (((v : ℂ) * I) * (x : ℂ)) =
        ((Real.cos (v * x) : ℝ) : ℂ) + ((Real.sin (v * x) : ℝ) : ℂ) * I := by
      rw [show ((v : ℂ) * I) * (x : ℂ) = ((v * x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [finitePhaseKernel, if_neg hv, Real.sinc_of_ne_zero (mul_ne_zero hv hh.ne')]
    rw [ha h, ha (-h)]
    simp only [mul_neg, Real.cos_neg, Real.sin_neg]
    push_cast
    field_simp [hc, hch, Complex.I_ne_zero] <;> ring

/-- The average over full-cell centers is independent of the ordinate being tested. -/
theorem center_phase_integral {h : ℝ} (hh : 0 < h) (v t : ℝ) :
    (∫ c in t - h..t + h, OrdinateLagPhase.phase v (t - c)) =
      ((2 * h * Real.sinc (v * h) : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_comp_sub_left,
    show t - (t + h) = -h by ring, show t - (t - h) = h by ring]
  exact integral_symmetric_phase hh v

theorem harmonic_sinc_pos {u h : ℝ} (hu : 0 ≤ u) (hh : 0 < h) (hband : 6 * u * h < Real.pi)
    {k : ℕ} (hk : k ∈ Finset.range 7) : 0 < Real.sinc ((k : ℝ) * u * h) := by
  have hk' : k ≤ 6 := by have := Finset.mem_range.mp hk; omega
  have hkr : (k : ℝ) ≤ 6 := by exact_mod_cast hk'
  have hlo : 0 ≤ (k : ℝ) * u * h := by positivity
  have hhi : (k : ℝ) * u * h < Real.pi :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkr hu) hh.le).trans_lt hband
  by_cases hz : (k : ℝ) * u * h = 0
  · simp [hz]
  · have hp := lt_of_le_of_ne hlo (Ne.symm hz)
    rw [Real.sinc_of_ne_zero hz]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp hhi) hp

/-- The corrected entire function retains the seven frequencies of a single prime. -/
def correctedWeight (u h c : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 7,
    ((coefficient (leftRadius u) (rightRadius u) k / Real.sinc ((k : ℝ) * u * h) : ℝ) : ℂ) *
      Complex.exp ((((k : ℝ) * u : ℝ) : ℂ) * (s - 1 / 2 - (c : ℂ) * I))

theorem differentiable_correctedWeight (u h c : ℝ) : Differentiable ℂ (correctedWeight u h c) := by
  unfold correctedWeight
  fun_prop

private theorem corrected_harmonic_phase (u c : ℝ) (s : ℂ) (k : ℕ) :
    Complex.exp ((((k : ℝ) * u : ℝ) : ℂ) * (s - 1 / 2 - (c : ℂ) * I)) =
      ((Real.exp (u * (s.re - 1 / 2)) ^ k : ℝ) : ℂ) *
        OrdinateLagPhase.phase ((k : ℝ) * u) (s.im - c) := by
  rw [← Real.exp_nat_mul, Complex.ofReal_exp, OrdinateLagPhase.phase, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- Exact recovery of every real mark, including both identically vanishing boundary marks. -/
theorem center_average_correctedWeight {u h : ℝ} (hu : 0 ≤ u) (hh : 0 < h)
    (hband : 6 * u * h < Real.pi) (s : ℂ) :
    (∫ c in s.im - h..s.im + h, correctedWeight u h c s) =
      ((2 * h * mark u (s.re - 1 / 2) : ℝ) : ℂ) := by
  let a := leftRadius u
  let b := rightRadius u
  let x := Real.exp (u * (s.re - 1 / 2))
  let v (k : ℕ) : ℝ := (k : ℝ) * u
  let C (k : ℕ) : ℂ := ((coefficient a b k / Real.sinc (v k * h) * x ^ k : ℝ) : ℂ)
  have he (c : ℝ) : correctedWeight u h c s =
      ∑ k ∈ Finset.range 7, C k * OrdinateLagPhase.phase (v k) (s.im - c) := by
    unfold correctedWeight
    apply Finset.sum_congr rfl
    intro k _
    rw [corrected_harmonic_phase]
    dsimp [C, a, b, v, x]
    push_cast
    ring
  have hi (k : ℕ) : IntervalIntegrable (fun c => C k * OrdinateLagPhase.phase (v k) (s.im - c))
      volume (s.im - h) (s.im + h) := by
    apply Continuous.intervalIntegrable
    unfold OrdinateLagPhase.phase
    fun_prop
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun k _ => hi k)]
  change _ = ((2 * h * mask a b x : ℝ) : ℂ)
  rw [mask_eq_sum, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_const_mul, center_phase_integral hh]
  have hs : Real.sinc (v k * h) ≠ 0 := (harmonic_sinc_pos hu hh hband hk).ne'
  dsimp only [C]
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp [hs]

/-- The averaged entire test vanishes on each actual vertical contour edge. -/
theorem center_integral_correctedWeight_edge {u h : ℝ} (hu : 0 ≤ u) (hh : 0 < h)
    (hband : 6 * u * h < Real.pi) {σ : ℝ} (hσ : σ = -1 ∨ σ = 2) (t : ℝ) :
    (∫ c in t - h..t + h, correctedWeight u h c ((σ : ℂ) + t * I)) = 0 := by
  have he := center_average_correctedWeight hu hh hband ((σ : ℂ) + t * I)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
    Complex.add_re, Complex.mul_re, sub_zero] at he
  rw [he]
  rcases hσ with rfl | rfl
  · have hr : Real.exp (u * (-1 - 1 / 2)) = leftRadius u := by
      unfold leftRadius
      congr 1
      ring
    have hz : mark u (-1 - 1/2) = 0 := by
      unfold mark
      rw [hr]
      simp [mask]
    rw [hz, mul_zero, Complex.ofReal_zero]
  · have hr : Real.exp (u * (2 - 1 / 2)) = rightRadius u := by
      unfold rightRadius
      congr 1
      ring
    have hz : mark u (2 - 1/2) = 0 := by
      unfold mark
      rw [hr]
      simp [mask]
    rw [hz, mul_zero, Complex.ofReal_zero]

end RiemannResearch.Analysis.PrimeBoundaryMask
