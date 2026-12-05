import RiemannResearch.Analysis.ReciprocalMellinBottomEdge
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! # The centered moving horizontal kernel
The two marked frequencies are symmetrized and the unmarked endpoint is
subtracted with its cosine weight. The Abel history is a separate term.
-/
noncomputable section
open MeasureTheory Set Zeta23
namespace RiemannResearch.Analysis.DyadicReciprocalMellin
open ActualZeroOrdinate ZeroOrdinate

theorem horizontal_even_centered_im (z F : ℂ) :
    ((Complex.exp z * F).im + (Complex.exp (-z) * F).im) / 2 -
        Real.cos z.im * F.im =
      (Real.cosh z.re - 1) * Real.cos z.im * F.im +
        Real.sinh z.re * Real.sin z.im * F.re := by
  simp only [Complex.mul_im, Complex.exp_re, Complex.exp_im,
    Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.sin_neg,
    Real.cosh_eq, Real.sinh_eq]
  ring

private theorem centered_horizontal_integral (a b c : ℝ) (z F : ℝ → ℂ)
    (hz : Continuous z) (hF : Continuous F) (hc : ∀ x, (z x).im = c) :
    (((∫ x in a..b, Complex.exp (z x) * F x).im +
        (∫ x in a..b, Complex.exp (-(z x)) * F x).im) / 2 -
        Real.cos c * (∫ x in a..b, F x).im) =
      ∫ x in a..b, ((Real.cosh (z x).re - 1) * Real.cos c * (F x).im +
        Real.sinh (z x).re * Real.sin c * (F x).re) := by
  let P := fun x => Complex.exp (z x) * F x
  let N := fun x => Complex.exp (-(z x)) * F x
  have hP : Continuous P := (Complex.continuous_exp.comp hz).mul hF
  have hN : Continuous N := (Complex.continuous_exp.comp hz.neg).mul hF
  have ip (G : ℝ → ℂ) (hG : Continuous G) : (∫ x in a..b, G x).im =
      ∫ x in a..b, (G x).im :=
    (Complex.imCLM.intervalIntegral_comp_comm (hG.intervalIntegrable a b)).symm
  change ((∫ x in a..b, P x).im + (∫ x in a..b, N x).im) / 2 -
    Real.cos c * (∫ x in a..b, F x).im = _
  have hp : Continuous (fun x => (P x).im) := Complex.continuous_im.comp hP
  have hn : Continuous (fun x => (N x).im) := Complex.continuous_im.comp hN
  have hf : Continuous (fun x => (F x).im) := Complex.continuous_im.comp hF
  have hpn : IntervalIntegrable (fun x => ((P x).im + (N x).im)/2) volume a b :=
    ((hp.add hn).div_const 2).intervalIntegrable _ _
  have hcf : IntervalIntegrable (fun x => Real.cos c * (F x).im) volume a b :=
    (hf.const_mul _).intervalIntegrable _ _
  rw [ip P hP, ip N hN, ip F hF]
  calc
    _ = ∫ x in a..b, (((P x).im + (N x).im)/2 - Real.cos c*(F x).im) := by
      rw [intervalIntegral.integral_sub hpn hcf, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, intervalIntegral.integral_add
        (hp.intervalIntegrable (μ := volume) a b) (hn.intervalIntegrable (μ := volume) a b)]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      simpa only [P, N, hc x] using horizontal_even_centered_im (z x) (F x)

private theorem horScale_re (r : ℂ) :
    (2*Real.pi) * ((1/(2*(Real.pi : ℂ)*Complex.I))*r).re = r.im := by
  let p : ℝ := 2 * Real.pi
  have hq : (p : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast
    (show p ≠ 0 by dsimp [p]; positivity)) Complex.I_ne_zero
  have aux (v : ℂ) : (((p : ℂ)*Complex.I)*v).im = p*v.re := by
    simp [Complex.mul_im, Complex.mul_re]
  change p * _ = r.im
  rw [← aux]
  have hp : (p : ℂ) = 2*(Real.pi : ℂ) := by dsimp [p]; push_cast <;> rfl
  rw [← hp, ← mul_assoc, one_div, mul_inv_cancel₀ hq, one_mul]

/-- Rightward sign convention of horizontalReading. The contour uses the
negative of this expression on its moving upper side. -/
theorem horizontalReading_centered {T : ℝ} (hT : 0 < T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    (2*Real.pi) * (((horizontalReading T u).re + (horizontalReading T (-u)).re)/2 -
      Real.cos (u*T) * (horizontalReading T 0).re) =
      ∫ σ in (-1 : ℝ)..2,
        ((Real.cosh (u*(σ-1/2)) - 1) * Real.cos (u*T) *
          (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ)*Complex.I)).im +
          Real.sinh (u*(σ-1/2)) * Real.sin (u*T) *
          (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ)*Complex.I)).re) := by
  let S := fun σ : ℝ => (σ : ℂ) + (T : ℂ)*Complex.I
  let F := fun σ : ℝ => logDeriv riemannZeta (S σ)
  let z := fun σ : ℝ => (u : ℂ) * (S σ - 1/2)
  have hi (σ : ℝ) : (S σ).im = T := by simp [S]
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro σ
    have hp : 0 < (S σ).im := by rwa [hi]
    have ha := XiPrime.Hardy.analyticAt_riemannZeta (show S σ ≠ 1 by
      intro he; simp [he] at hp)
    have hz : riemannZeta (S σ) ≠ 0 := by
      intro he
      exact hr _ (positive_zero_in_strip he hp) (hi σ)
    exact (XiPrime.ZeroCount.continuousAt_logDeriv_of_analyticAt ha hz).comp
      (f := S) (x := σ) (by dsimp [S]; fun_prop)
  have hz : Continuous z := by dsimp [z,S]; fun_prop
  have hzr (σ : ℝ) : (z σ).re = u*(σ-1/2) := by simp [z,S,Complex.mul_re,Complex.mul_im]
  have hzi (σ : ℝ) : (z σ).im = u*T := by simp [z,S,Complex.mul_re,Complex.mul_im]
  have h := centered_horizontal_integral (-1) 2 (u*T) z F hz hF hzi
  simp_rw [hzr] at h
  have he (v : ℝ) : (2*Real.pi) * (horizontalReading T v).re =
      (∫ σ in (-1 : ℝ)..2, Complex.exp ((v : ℂ)*(S σ-1/2)) * F σ).im :=
    horScale_re _
  rw [show (2*Real.pi) * (((horizontalReading T u).re + (horizontalReading T (-u)).re)/2 -
      Real.cos (u*T) * (horizontalReading T 0).re) =
      ((2*Real.pi)*(horizontalReading T u).re + (2*Real.pi)*(horizontalReading T (-u)).re)/2 -
      Real.cos (u*T)*((2*Real.pi)*(horizontalReading T 0).re) by ring, he u, he (-u), he 0]
  simpa only [z, S, F, Complex.ofReal_neg, neg_mul, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul] using h

/-- The real logarithm of the modulus on the horizontal line of height T. -/
def horizontalLogModulus (T σ : ℝ) := Real.log ‖riemannZeta ((σ : ℂ)+(T : ℂ)*Complex.I)‖

private theorem hasDerivAt_real_log_norm {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hd : HasDerivAt f d (x : ℂ)) (hn : f (x : ℂ) ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log ‖f (y : ℂ)‖) (d / f (x : ℂ)).re x := by
  have aux (g : ℂ → ℂ) (v : ℂ) (hg : HasDerivAt g v (x : ℂ))
      (hs : g (x : ℂ) ∈ Complex.slitPlane) :
      HasDerivAt (fun y : ℝ => Real.log ‖g (y : ℂ)‖) (v / g (x : ℂ)).re x := by
    have h := ((Complex.hasDerivAt_log hs).comp (x : ℂ) hg).real_of_complex
    simpa only [Function.comp_apply, Complex.log_re, div_eq_mul_inv, mul_comm] using h
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hn with hp | hm
  · exact aux f d hd hp
  · simpa only [norm_neg, neg_div_neg_eq] using (aux (fun z : ℂ => -f z) (-d) hd.neg hm)

theorem horizontalLogModulus_hasDerivAt {T : ℝ} (hT : 0 < T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (σ : ℝ) :
    HasDerivAt (horizontalLogModulus T)
      (logDeriv riemannZeta ((σ : ℂ)+(T : ℂ)*Complex.I)).re σ := by
  let q := (σ : ℂ)+(T : ℂ)*Complex.I
  have hi : q.im = T := by simp [q]
  have hp : 0 < q.im := by rwa [hi]
  have hA := XiPrime.Hardy.analyticAt_riemannZeta (show q ≠ 1 by intro he; simp [he] at hp)
  have hz : riemannZeta q ≠ 0 := fun he => hr q (positive_zero_in_strip he hp) hi
  have hshift : HasDerivAt (fun z : ℂ => riemannZeta (z + (T : ℂ)*Complex.I))
      (deriv riemannZeta q) (σ : ℂ) := by
    simpa [Function.comp_def, q] using hA.differentiableAt.hasDerivAt.comp (σ : ℂ)
      ((hasDerivAt_id (σ : ℂ)).add_const ((T : ℂ)*Complex.I))
  exact hasDerivAt_real_log_norm hshift hz

private theorem sinh_horizontal_ibp (u : ℝ) (v d : ℝ → ℝ)
    (hd : ∀ σ, HasDerivAt v (d σ) σ) (hcd : Continuous d) :
    (∫ σ in (-1:ℝ)..2, Real.sinh (u * (σ - 1/2)) * d σ) =
      Real.sinh (3*u/2) * (v 2 + v (-1)) -
        u * ∫ σ in (-1:ℝ)..2, Real.cosh (u * (σ - 1/2)) * v σ := by
  let k := fun σ : ℝ => Real.sinh (u * (σ - 1/2))
  let dk := fun σ : ℝ => u * Real.cosh (u * (σ - 1/2))
  have hk (σ : ℝ) : HasDerivAt k (dk σ) σ := by
    have h := ((hasDerivAt_id σ).sub_const (1/2 : ℝ)).const_mul u
    simpa [k, dk, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sinh (u*(σ - 1/2))).comp σ h
  have hck : Continuous dk := by dsimp [dk]; fun_prop
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1:ℝ)) (b := 2)
    (fun σ _ => hk σ) (fun σ _ => hd σ)
    (hck.intervalIntegrable _ _) (hcd.intervalIntegrable _ _)
  have hk2 : k 2 = Real.sinh (3*u/2) := by dsimp [k]; congr 1; ring
  have hk1 : k (-1) = -Real.sinh (3*u/2) := by
    dsimp [k]; rw [← Real.sinh_neg]; congr 1; ring
  have hc : (∫ σ in (-1:ℝ)..2, dk σ * v σ) =
      u * ∫ σ in (-1:ℝ)..2, Real.cosh (u*(σ-1/2)) * v σ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro σ _; dsimp [dk]; ring
  change (∫ σ in (-1:ℝ)..2, k σ*d σ) = _
  rw [hi, hk2, hk1, hc]
  ring

/-- In the real logarithmic derivative term of the centered upper horizontal,
both endpoint moduli occur with the same sign. This is an identity at a
regular top and does not drop its separate zero-frequency Abel history. -/
theorem horizontal_sinh_logDeriv_eq {T : ℝ} (hT : 0 < T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    (∫ σ in (-1:ℝ)..2, Real.sinh (u*(σ-1/2)) *
      (logDeriv riemannZeta ((σ : ℂ)+(T : ℂ)*Complex.I)).re) =
      Real.sinh (3*u/2) * (horizontalLogModulus T 2 + horizontalLogModulus T (-1)) -
        u * ∫ σ in (-1:ℝ)..2, Real.cosh (u*(σ-1/2)) * horizontalLogModulus T σ := by
  apply sinh_horizontal_ibp _ _ _ (horizontalLogModulus_hasDerivAt hT hr)
  apply Complex.continuous_re.comp
  rw [continuous_iff_continuousAt]
  intro σ
  let q := (σ : ℂ)+(T : ℂ)*Complex.I
  have hi : q.im = T := by simp [q]
  have hp : 0 < q.im := by rwa [hi]
  have ha := XiPrime.Hardy.analyticAt_riemannZeta (show q ≠ 1 by intro he; simp [he] at hp)
  have hz : riemannZeta q ≠ 0 := fun he => hr q (positive_zero_in_strip he hp) hi
  exact (XiPrime.ZeroCount.continuousAt_logDeriv_of_analyticAt ha hz).comp
    (f := fun r : ℝ => (r : ℂ)+(T : ℂ)*Complex.I) (x := σ) (by fun_prop)

#print axioms horizontalLogModulus_hasDerivAt
#print axioms horizontal_sinh_logDeriv_eq

#print axioms horizontalReading_centered
end RiemannResearch.Analysis.DyadicReciprocalMellin
