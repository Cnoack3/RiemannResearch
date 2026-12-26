import RiemannResearch.Analysis.FSZFullArc
import RiemannResearch.Analysis.FZTwoWidths
import RiemannResearch.Analysis.FZStripTransfer
import RiemannResearch.Analysis.FSZProfile
import RiemannResearch.Analysis.FSZTheoremTwo
import RiemannResearch.Analysis.FZAnnularRH
import RiemannResearch.Analysis.FZActualPrimitive
import RiemannResearch.Analysis.FZResonantPrimitive
import RiemannResearch.Analysis.FZPrimeScale

/-!
# The integral formulation of (1.3)–(1.4)

In Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, the second
term is integrated against a density. We identify the actual arithmetic
primitive from FZPrimeScale with the arctangent on the right half-plane.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Real
namespace RiemannResearch.Analysis.FZInterval
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def primeDensity (p a q : ℕ) :=
  FSZInterval.density (radius p a) (amplitude p q) (2 * π * q)

theorem bias_angle {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (K : ℝ) (q : ℕ) (x : ℝ) :
    bias K r q x = -K * FSZInterval.phase r (2 * π * q * x) := by
  have hw : wave q x = Complex.exp (↑(2 * π * q * x : ℝ) * Complex.I) := by
    rw [wave, fourier_coe_apply]
    congr 1
    push_cast
    ring
  have harg {z : ℂ} (h : 0 < z.re) : z.arg = Real.arctan (z.im / z.re) := by
    have hab := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
    rw [← Complex.tan_arg,Real.arctan_tan hab.1 hab.2]
  rw [bias,harmonicLog,Complex.log_im,harg (disc_right hr hl q x),
    disc,hw]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,Complex.I_im,Complex.I_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,
    mul_one,Real.exp_zero,one_mul,zero_sub,neg_div,Real.arctan_neg,FSZInterval.phase]
  ring

theorem prime_integral {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (q : ℕ) (x y : ℝ) :
    (∫ t in x..y, primeDensity p a q t) = resonant p a q y - resonant p a q x := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  unfold primeDensity resonant
  rw [FSZInterval.integral_density hr hl, bias_angle hr hl, bias_angle hr hl]

theorem prime_derivative {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (q : ℕ) (x : ℝ) :
    deriv (resonant p a q) x = primeDensity p a q x := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  rw [show resonant p a q = fun t => -amplitude p q *
    FSZInterval.phase (radius p a) (2 * π * q * t) by
      funext t; exact bias_angle hr hl _ _ _]
  have hx : HasDerivAt (fun t : ℝ => 2 * π * q * t) (2 * π * q) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * π * q)
  exact (((FSZInterval.phase_deriv hr hl _).comp x hx).const_mul (-amplitude p q)).deriv

/-- The zeta case of (3.2) for absolutely continuous tests. -/
theorem resonant_ac (rh : RiemannHypothesis) {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hc : a.Coprime q) {f : ℝ → ℂ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading (scale p a q) T f) atTop
      (𝓝 (∫ x, (primeDensity p a q x : ℂ) * f x ∂unitMeasure)) := by
  obtain ⟨_,_,hs⟩ := logarithmic_discrepancy_of_RH rh (scale_pos hp ha hq)
  simpa only [prime_derivative hp ha] using prime_ac hp ha hq hc hs hf he

/-- The same exceptional height bound works for arbitrary signed sums
of intervals, including families whose cardinalities grow with height. -/
theorem signed_arc_tests {α : ℝ} {G : ℝ → ℝ} (law : IntervalLaw α G)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (s : Finset ℕ) (w x y : ℕ → ℝ),
      (∀ i ∈ s, x i ∈ Icc (0 : ℝ) 1 ∧ y i ∈ Icc (0 : ℝ) 1) →
      |∑ i ∈ s, w i * (sharp α T (x i) (y i) - (G (y i) - G (x i)))| ≤
        (∑ i ∈ s, |w i|) * ε := by
  filter_upwards [law ε he] with T h
  intro s w x y hxy
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ (hxy i hi).1 _ (hxy i hi).2).le (abs_nonneg _)

end RiemannResearch.Analysis.FZInterval

end
