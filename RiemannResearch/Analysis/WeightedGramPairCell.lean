import RiemannResearch.Analysis.MellinPairRepulsion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Sharp integration of the shrinking-window Gram wedge bound

A common envelope vanishing to order m yields an exact integration
constant. For m=1 the constant is 1/120. Passing to order m+1 gives the
regularized-Palm improvement whenever the projected row has that order.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval
namespace RiemannResearch.Analysis.ComplexKernel

private def powerMass (r : ℝ) (k : ℕ) : ℝ := ∫ x in 0..r, x^k

private theorem powerMass_eq (r : ℝ) (k : ℕ) : powerMass r k = r^(k+1)/(k+1:ℝ) := by
  simp [powerMass, integral_pow]

private theorem three_power_integral (r : ℝ) (k : ℕ) (a b c : ℝ) :
    (∫ x in 0..r, a*x^(k+2) + b*x^(k+1) + c*x^k) =
      a*powerMass r (k+2) + b*powerMass r (k+1) + c*powerMass r k := by
  have hi (q : ℝ) (m : ℕ) : IntervalIntegrable (fun x : ℝ => q*x^m) volume 0 r :=
    (by fun_prop : Continuous (fun x : ℝ => q*x^m)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hi a (k+2)).add (hi b (k+1))) (hi c k),
    intervalIntegral.integral_add (hi a (k+2)) (hi b (k+1))]
  simp only [intervalIntegral.integral_const_mul,powerMass]

/-- Exact weighted integral. Two endpoint vanishing factors are retained. -/
theorem weighted_quadratic_cell (r : ℝ) (k : ℕ) :
    (∫ x in 0..r, ∫ y in 0..r, x^k*y^k*(x-y)^2) =
      2*r^(2*k+4)/((k+1:ℝ)*(k+2:ℝ)^2*(k+3:ℝ)) := by
  have hi (x : ℝ) : (∫ y in 0..r, x^k*y^k*(x-y)^2) =
      (powerMass r k)*x^(k+2) + (-2*powerMass r (k+1))*x^(k+1) + (powerMass r (k+2))*x^k := by
    have he (y : ℝ) : x^k*y^k*(x-y)^2 = x^k*y^(k+2) + (-2*x^(k+1))*y^(k+1) + x^(k+2)*y^k := by
      simp only [pow_add,pow_one]
      ring
    simp_rw [he]
    rw [three_power_integral]
    ring
  simp_rw [hi]
  rw [three_power_integral]
  simp only [powerMass_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw [show 2*k+4=k+k+4 by omega]
  simp only [pow_add,pow_one]
  field_simp <;> ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem gram_pair_cell_bound {r M L : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (m : ℕ) (Z : ℝ → ℂ) (F : ℝ → E) (hzc : Continuous Z) (hfc : Continuous F)
    (hz : ∀ x ∈ Icc 0 r, ‖Z x‖ ≤ x^m) (hf : ∀ x ∈ Icc 0 r, ‖F x‖ ≤ M)
    (hl : ∀ x ∈ Icc 0 r, ∀ y ∈ Icc 0 r, ‖F y-F x‖ ≤ L*|y-x|) :
    (∫ x in 0..r, ∫ y in 0..r,
      pairDensity (envelopeKernel Z (fun a b => inner ℂ (F a) (F b))) x y) ≤
      M^2*L^2 * (2*r^(2*(2*m)+4) / ((2*m+1:ℝ)*(2*m+2:ℝ)^2*(2*m+3:ℝ))) := by
  let P := fun x y : ℝ => pairDensity (envelopeKernel Z (fun a b => inner ℂ (F a) (F b))) x y
  let Q := fun x y : ℝ => M^2*L^2 * (x^(2*m)*y^(2*m)*(x-y)^2)
  have hcP : Continuous P.uncurry := by dsimp [P,Function.uncurry,pairDensity,envelopeKernel]; fun_prop
  have hcQ : Continuous Q.uncurry := by dsimp [Q,Function.uncurry]; fun_prop
  have hp (x : ℝ) (hx : x ∈ Icc 0 r) (y : ℝ) (hy : y ∈ Icc 0 r) : P x y ≤ Q x y := by
    apply (envelope_gramPairDensity_le Z F x y).trans
    have hB : (‖Z x‖^2*‖Z y‖^2)*(‖F x‖^2*‖F y-F x‖^2) ≤
        ((x^m)^2*(y^m)^2)*(M^2*(L*|y-x|)^2) := by
      gcongr
      · exact hz x hx
      · exact hz y hy
      · exact hf x hx
      · exact hl x hx y hy
    apply hB.trans_eq
    simp only [Q,mul_pow,sq_abs,show 2*m=m*2 by omega,pow_mul]
    ring
  have hi (x : ℝ) (hx : x ∈ Icc 0 r) : (∫ y in 0..r, P x y) ≤ ∫ y in 0..r, Q x y := by
    apply intervalIntegral.integral_mono_on hr
    · exact (hcP.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (hcQ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact hp x hx
  apply (intervalIntegral.integral_mono_on (μ := volume) hr
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcP 0 r).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcQ 0 r).intervalIntegrable _ _) hi).trans_eq
  simp only [Q,intervalIntegral.integral_const_mul, weighted_quadratic_cell,Nat.cast_mul,Nat.cast_ofNat]

end RiemannResearch.Analysis.ComplexKernel
