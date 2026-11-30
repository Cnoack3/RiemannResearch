import RiemannResearch.Analysis.SineCumulativeProbe
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.EvenIntegralHalfLine

/-! # A sinc-fourth positive probe and absolute cumulative GUE totals

The realized space-side probe is f_B(x) = sinc(πBx/2)^4. Its second moment
is exactly 4/(π²B³). The proof uses only the already checked sinc-square
half-line mass and the sine double-angle identity. The stochastic statement
explicitly consumes the sine Campbell expectation of the ordered distinct pairs.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.GaussianGapTests

private theorem full_sincSq_pi :
    (∫ x : ℝ, Real.sinc (Real.pi*x)^2) = 1 := by
  let f : ℝ → ℝ := fun x => Real.sinc (Real.pi*x)^2
  have hev (x : ℝ) : f (-x) = f x := by simp [f]
  have hm : (∫ x in Ioi 0, f x) = 1/2 := MontgomeryPositiveGap.integral_sinc_sq_pi_Ioi
  have hm' : (∫ x in Iic 0, f x) = 1/2 := by
    have h := integral_comp_neg_Ioi (0:ℝ) f
    simpa only [neg_zero, hev, hm] using h.symm
  have hp : IntegrableOn f (Ioi 0) := by
    by_contra h
    have hh := integral_undef h
    rw [hm] at hh
    norm_num at hh
  have hn : IntegrableOn f (Iic 0) := by
    by_contra h
    have hh := integral_undef h
    rw [hm'] at hh
    norm_num at hh
  have hi : Integrable f := by
    simpa only [Iic_union_Ioi, integrableOn_univ] using hn.union hp
  have hh := integral_eq_two_smul_Ioi_of_even f hi hev
  rw [hm, smul_eq_mul] at hh
  norm_num at hh
  exact hh

private theorem scaled_sincSq_mass {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, Real.sinc (Real.pi*(x*b))^2) = b⁻¹ := by
  have h := Measure.integral_comp_mul_right (fun x : ℝ => Real.sinc (Real.pi*x)^2) b
  simpa only [full_sincSq_pi, abs_of_pos (inv_pos.mpr hb), smul_eq_mul, mul_one] using h

private theorem scaled_sincSq_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.sinc (Real.pi*(x*b))^2) := by
  by_contra h
  have hh := integral_undef h
  rw [scaled_sincSq_mass hb] at hh
  exact (inv_pos.mpr hb).ne' hh

private theorem sincFourth_second_integrand {b : ℝ} (hb : 0 < b) (x : ℝ) :
    x^2 * Real.sinc (Real.pi*(x*b))^4 =
      ((Real.pi*b)^2)⁻¹ * (Real.sinc (Real.pi*(x*b))^2 -
        Real.sinc (Real.pi*(x*(2*b)))^2) := by
  by_cases hx : x = 0
  · simp [hx]
  let t := Real.pi*(x*b)
  have ht : t ≠ 0 := mul_ne_zero Real.pi_ne_zero (mul_ne_zero hx hb.ne')
  have hs : Real.sinc (2*t) = Real.sinc t * Real.cos t := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) ht),
        Real.sinc_of_ne_zero ht, Real.sin_two_mul]
    field_simp [ht] <;> ring
  have hts : t * Real.sinc t = Real.sin t := by
    rw [Real.sinc_of_ne_zero ht]
    field_simp [ht]
  have hsc : (t * Real.sinc t)^2 = 1 - (Real.cos t)^2 := by
    rw [hts]
    linarith only [Real.sin_sq_add_cos_sq t]
  have hphase : t^2 * (Real.sinc t)^4 = (Real.sinc t)^2 - (Real.sinc (2*t))^2 := by
    rw [hs]
    calc
      _ = (Real.sinc t)^2 * (t * Real.sinc t)^2 := by ring
      _ = _ := by rw [hsc]; ring
  rw [show Real.pi*(x*(2*b)) = 2*t by dsimp [t]; ring]
  change x^2 * Real.sinc t^4 = ((Real.pi*b)^2)⁻¹ * (Real.sinc t^2 - Real.sinc (2*t)^2)
  rw [← hphase]
  dsimp only [t]
  field_simp [Real.pi_ne_zero, hb.ne'] <;> ring

/-- Exact second moment of an actual positive Fourier probe. The scale b is
one half of the usual two-sided Fourier support radius B. -/
theorem sincFourth_secondMoment {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x^2 * Real.sinc (Real.pi*(x*b))^4) ∧
      (∫ x : ℝ, x^2 * Real.sinc (Real.pi*(x*b))^4) = 1/(2*Real.pi^2*b^3) := by
  have hb2 : 0 < 2*b := by positivity
  have h1 := scaled_sincSq_integrable hb
  have h2 := scaled_sincSq_integrable hb2
  constructor
  · simp_rw [sincFourth_second_integrand hb]
    exact (h1.sub h2).const_mul _
  · simp_rw [sincFourth_second_integrand hb]
    rw [integral_const_mul, integral_sub h1 h2, scaled_sincSq_mass hb,
        scaled_sincSq_mass hb2]
    field_simp [Real.pi_ne_zero, hb.ne'] <;> ring

/-- Unconditional finite-window sine Campbell mass for the sinc-fourth probe,
with full Fourier radius B. -/
theorem sineWindowSincFourth_le {L B : ℝ} (hL : 0 ≤ L) (hB : 0 < B) :
    sineWindowPairMass L (fun x => Real.sinc (Real.pi*(x*(B/2)))^4) ≤
      (4/3:ℝ)*L/B^3 := by
  obtain ⟨hi, hm⟩ := sincFourth_secondMoment (half_pos hB)
  apply (sineWindowPairMass_le_secondMoment hL (fun x => by positivity) hi).trans_eq
  rw [hm]
  field_simp [Real.pi_ne_zero, hB.ne'] <;> ring

/-- Applies in particular to windows L_j = 2^j and Fourier radii satisfying
B_j^3 = L_j(j+1)^2. It uses the actual space-side probe at every j and the
process's ordered two-point expectation. -/
theorem ae_sineWindowSincFourth_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {L B : ℕ → ℝ}
    (hB : ∀ j, 0 < B j) (hL : ∀ j, 0 ≤ L j)
    (hwidth : ∀ j, L j * ((j:ℝ)+1)^2 ≤ (B j)^3)
    (hi : ∀ j, Integrable (Z j) μ) (hn : ∀ j ω, 0 ≤ Z j ω)
    (hpair : ∀ j, (∫ ω, Z j ω ∂μ) =
      sineWindowPairMass (L j) (fun x => Real.sinc (Real.pi*(x*(B j/2)))^4)) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => Z j ω) atTop (𝓝 0) := by
  apply ae_sineProbeTotal_tendsto_zero hi hn
    (b := fun j => (4/3:ℝ) * (((j:ℝ)+1)^2)⁻¹)
  · intro j
    rw [hpair j]
    apply (sineWindowSincFourth_le (hL j) (hB j)).trans
    have hp : 0 < (B j)^3 := pow_pos (hB j) _
    have hp' : 0 < ((j:ℝ) + 1)^2 := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hp hp']
    nlinarith only [hwidth j]
  · have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using h.mul_left (4/3:ℝ)

end RiemannResearch.Analysis.GaussianGapTests
