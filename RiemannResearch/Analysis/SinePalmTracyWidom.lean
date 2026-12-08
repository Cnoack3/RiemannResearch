import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tracy–Widom data for the two-sided sine-Palm gap kernel

The position commutator has two explicit boundary vectors. The same pair
solves the traceless first-order system even at the Palm root, in its
multiplied form. The integral identity uses the whole window from -a to b.

The integrable-kernel form follows Tracy and Widom,
https://arxiv.org/abs/hep-th/9306042. Its reduced-sine application to two
consecutive bulk gaps is Nishigaki, https://arxiv.org/abs/2407.15704.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.SinePalmTracyWidom
open RiemannResearch.RH.Pareto.ResidueMellin

def phi (x : ℝ) : ℝ := Real.sin (Real.pi * x)
def psi (x : ℝ) : ℝ := Real.cos (Real.pi * x) - Real.sinc (Real.pi * x)

private theorem mul_sinc_eq (x : ℝ) :
    (Real.pi * x) * Real.sinc (Real.pi * x) = phi x := by
  by_cases h : Real.pi * x = 0
  · simp [phi, h]
  · rw [Real.sinc_of_ne_zero h, phi]
    rw [mul_comm, div_mul_cancel₀ _ h]

/-- Division-free on the diagonal and at either occurrence of the Palm root. -/
theorem reduced_kernel_commutator (x y : ℝ) :
    Real.pi * (x - y) * reducedSineKernel x y = phi x * psi y - psi x * phi y := by
  have ht : phi (x - y) = phi x * Real.cos (Real.pi * y) - Real.cos (Real.pi * x) * phi y := by
    simp only [phi, mul_sub, Real.sin_sub]
  unfold reducedSineKernel psi
  calc
    _ = ((Real.pi * (x - y)) * Real.sinc (Real.pi * (x - y))) -
        ((Real.pi * x) * Real.sinc (Real.pi * x)) * Real.sinc (Real.pi * y) +
        Real.sinc (Real.pi * x) * ((Real.pi * y) * Real.sinc (Real.pi * y)) := by ring
    _ = _ := by rw [mul_sinc_eq, mul_sinc_eq, mul_sinc_eq, ht]; ring

/-- The multiplied differential system applies at every real position. -/
theorem palm_first_order_system (x : ℝ) :
    x * deriv phi x = phi x + Real.pi * x * psi x ∧
    x * deriv psi x = -(Real.pi * x) * phi x - psi x := by
  have hlin (t : ℝ) : HasDerivAt (fun u : ℝ => Real.pi * u) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hs : HasDerivAt phi (Real.cos (Real.pi * x) * Real.pi) x := (hlin x).sin
  constructor
  · rw [hs.deriv, psi, ← mul_sinc_eq x]
    ring
  · by_cases hx : x = 0
    · subst x
      simp [phi, psi]
    have hp : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    have hcos := (hlin x).cos
    have hd := hcos.sub ((hlin x).sin.div (hlin x) hp)
    have he : psi =ᶠ[𝓝 x] (fun t : ℝ =>
        Real.cos (Real.pi * t) - Real.sin (Real.pi * t) / (Real.pi * t)) := by
      filter_upwards [eventually_ne_nhds hx] with t ht
      simp [psi, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)]
    rw [(hd.congr_of_eventuallyEq he).deriv, psi, phi, Real.sinc_of_ne_zero hp]
    field_simp [Real.pi_ne_zero, hx]

/-- Wronskian at the coincident endpoint, including x = 0. -/
theorem palm_diagonal_wronskian (x : ℝ) :
    deriv phi x * psi x - deriv psi x * phi x = Real.pi * reducedSineKernel x x := by
  by_cases hx : x = 0
  · subst x
    simp [phi, psi, reducedSineKernel]
  have h := palm_first_order_system x
  apply mul_left_cancel₀ hx
  calc
    x * (deriv phi x * psi x - deriv psi x * phi x) =
        (phi x + Real.pi * x * psi x) * psi x -
        (-(Real.pi * x) * phi x - psi x) * phi x := by
          rw [← h.1, ← h.2]; ring
    _ = _ := by
      rw [reducedSineKernel_diag, psi]
      have ht := Real.sin_sq_add_cos_sq (Real.pi * x)
      have hm := mul_sinc_eq x
      unfold phi at hm ⊢
      linear_combination (Real.pi * x) * ht +
        (2 * Real.sinc (Real.pi * x) - 2 * Real.cos (Real.pi * x)) * hm

/-- The diagonal is the Wronskian limit of the off-diagonal quotient. -/
def integrableEntry (x y : ℝ) : ℝ :=
  if x = y then (deriv phi x * psi x - deriv psi x * phi x) / Real.pi
  else (phi x * psi y - psi x * phi y) / (Real.pi * (x - y))

theorem integrableEntry_eq_reduced (x y : ℝ) : integrableEntry x y = reducedSineKernel x y := by
  by_cases h : x = y
  · subst y
    simp [integrableEntry, palm_diagonal_wronskian, Real.pi_ne_zero]
  · rw [integrableEntry, if_neg h, ← reduced_kernel_commutator]
    field_simp [Real.pi_ne_zero, sub_ne_zero.mpr h]

/-- Fredholm representation of the two-sided survival using the
Tracy–Widom pair in every factorial order. -/
theorem palmTwoGapVoid_eq_integrable_series (a b : ℝ) :
    PrimeCountingWindow.palmTwoGapVoid a b =
      ∑' k : ℕ, (-1 : ℝ)^k * ((∫ z in (Set.univ.pi fun _ : Fin k => Ioc (-a) b),
        (Matrix.of (fun i j => integrableEntry (z i) (z j))).det) / k.factorial) := by
  simp only [integrableEntry_eq_reduced, PrimeCountingWindow.palmTwoGapVoid,
    PrimeCountingWindow.palmWindowMoment]

/-- Action of the actual reduced kernel of the two-sided gap determinant. -/
def windowAction (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-a)..b, reducedSineKernel x y * f y

/-- On continuous tests the commutator of position with the window kernel
has image in the span of phi and psi, with both coefficients explicit. -/
theorem window_position_commutator (a b x : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Real.pi * (x * windowAction a b f x - windowAction a b (fun y => y * f y) x) =
      phi x * (∫ y in (-a)..b, psi y * f y) - psi x * (∫ y in (-a)..b, phi y * f y) := by
  have hk : Continuous (fun y => reducedSineKernel x y) := by
    unfold reducedSineKernel
    fun_prop
  have hφ : Continuous phi := by unfold phi; fun_prop
  have hψ : Continuous psi := by unfold psi; fun_prop
  have h₁ : IntervalIntegrable (fun y => x * (reducedSineKernel x y * f y)) volume (-a) b :=
    (continuous_const.mul (hk.mul hf)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun y => reducedSineKernel x y * (y * f y)) volume (-a) b :=
    (hk.mul (continuous_id.mul hf)).intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun y => phi x * (psi y * f y)) volume (-a) b :=
    (continuous_const.mul (hψ.mul hf)).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun y => psi x * (phi y * f y)) volume (-a) b :=
    (continuous_const.mul (hφ.mul hf)).intervalIntegrable _ _
  unfold windowAction
  rw [← intervalIntegral.integral_const_mul x, ← intervalIntegral.integral_sub h₁ h₂,
      ← intervalIntegral.integral_const_mul Real.pi, ← intervalIntegral.integral_const_mul (phi x),
      ← intervalIntegral.integral_const_mul (psi x), ← intervalIntegral.integral_sub h₃ h₄]
  apply intervalIntegral.integral_congr
  intro y _
  have h := reduced_kernel_commutator x y
  linear_combination f y * h

#print axioms reduced_kernel_commutator
#print axioms palm_first_order_system
#print axioms window_position_commutator
#print axioms palmTwoGapVoid_eq_integrable_series

end RiemannResearch.Analysis.SinePalmTracyWidom
