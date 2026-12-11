import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Primitive discrepancy against a differentiable kernel

Source: user-provided quantitative logarithmic prime-pair package, §4.
The starting point is 1a5a96f186f07b78bc77028684293029daf8b9bd.

This is the general integration-by-parts transfer underlying the quantitative
Fejer argument. It extends the proof pattern of
`RadialCosineMass.cosine_integral_by_parts` from that commit. The kernel
variation bound and the actual arithmetic primitive-discrepancy estimate are
separate inputs, explicitly retained as hypotheses.
-/

noncomputable section
open Set MeasureTheory

namespace RiemannResearch.Analysis.PrimitiveDiscrepancyTransfer

/-- An absolute integrand bound implies the corresponding interval integral
bound. The proof uses two order comparisons, so no norm-integral API is needed. -/
theorem abs_intervalIntegral_le_of_abs_le
    (g m : ℝ → ℝ) (hg : Continuous g) (hm : Continuous m)
    {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ t ∈ Icc (0 : ℝ) R, |g t| ≤ m t) :
    |∫ t in (0 : ℝ)..R, g t| ≤ ∫ t in (0 : ℝ)..R, m t := by
  have hUpper : (∫ t in (0 : ℝ)..R, g t) ≤ ∫ t in (0 : ℝ)..R, m t := by
    apply intervalIntegral.integral_mono_on hR
      (hg.intervalIntegrable _ _) (hm.intervalIntegrable _ _)
    intro t ht
    exact (abs_le.mp (hbound t ht)).2
  have hLower : -(∫ t in (0 : ℝ)..R, m t) ≤ ∫ t in (0 : ℝ)..R, g t := by
    calc
      -(∫ t in (0 : ℝ)..R, m t) = ∫ t in (0 : ℝ)..R, -m t := by
        rw [intervalIntegral.integral_neg]
      _ ≤ ∫ t in (0 : ℝ)..R, g t := by
        apply intervalIntegral.integral_mono_on hR
          ((hm.neg).intervalIntegrable _ _) (hg.intervalIntegrable _ _)
        intro t ht
        exact (abs_le.mp (hbound t ht)).1
  exact abs_le.mpr ⟨hLower, hUpper⟩

/-- Exact integration by parts against the primitive starting at zero.
The lower endpoint vanishes because the primitive is zero there. -/
theorem kernel_integral_by_parts
    (f q qPrime : ℝ → ℝ) (hf : Continuous f) (hqPrime : Continuous qPrime)
    (hq : ∀ t : ℝ, HasDerivAt q (qPrime t) t) (R : ℝ) :
    (∫ t in (0 : ℝ)..R, q t * f t) =
      q R * (∫ t in (0 : ℝ)..R, f t) -
        ∫ t in (0 : ℝ)..R, qPrime t * (∫ y in (0 : ℝ)..t, f y) := by
  let P (t : ℝ) := ∫ y in (0 : ℝ)..t, f y
  have hp (t : ℝ) : HasDerivAt P (f t) t :=
    (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := R)
    (fun t _ => hq t) (fun t _ => hp t)
    (hqPrime.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hz : P 0 = 0 := by simp [P]
  simpa only [hz, mul_zero, sub_zero, P] using h

/-- A continuous envelope for the primitive gives an integrated, radius-
dependent discrepancy estimate. No constancy or monotonicity of p is assumed. -/
theorem abs_kernel_integral_le_primitive_envelope
    (f q qPrime p : ℝ → ℝ) (hf : Continuous f) (hqPrime : Continuous qPrime)
    (hp : Continuous p) (hq : ∀ t : ℝ, HasDerivAt q (qPrime t) t)
    {R : ℝ} (hR : 0 ≤ R)
    (hP : ∀ t ∈ Icc (0 : ℝ) R, |∫ y in (0 : ℝ)..t, f y| ≤ p t) :
    |∫ t in (0 : ℝ)..R, q t * f t| ≤
      |q R| * p R + ∫ t in (0 : ℝ)..R, |qPrime t| * p t := by
  let P (t : ℝ) := ∫ y in (0 : ℝ)..t, f y
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t =>
    ((hf.integral_hasStrictDerivAt 0 t).hasDerivAt).continuousAt
  have hB : |q R * P R| ≤ |q R| * p R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hP R ⟨hR, le_rfl⟩) (abs_nonneg _)
  have hI : |∫ t in (0 : ℝ)..R, qPrime t * P t| ≤
      ∫ t in (0 : ℝ)..R, |qPrime t| * p t := by
    apply abs_intervalIntegral_le_of_abs_le
      (fun t => qPrime t * P t) (fun t => |qPrime t| * p t)
      (hqPrime.mul hPc) (hqPrime.abs.mul hp) hR
    intro t ht
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hP t ht) (abs_nonneg _)
  rw [kernel_integral_by_parts f q qPrime hf hqPrime hq]
  change |q R * P R - (∫ t in (0 : ℝ)..R, qPrime t * P t)| ≤ _
  exact (abs_sub _ _).trans (add_le_add hB hI)

/-- A uniform primitive bound is multiplied only by the endpoint value and
the integral of the absolute derivative of the kernel. -/
theorem abs_kernel_integral_le_primitive_bound
    (f q qPrime : ℝ → ℝ) (hf : Continuous f) (hqPrime : Continuous qPrime)
    (hq : ∀ t : ℝ, HasDerivAt q (qPrime t) t)
    {R e : ℝ} (hR : 0 ≤ R)
    (hP : ∀ t ∈ Icc (0 : ℝ) R, |∫ y in (0 : ℝ)..t, f y| ≤ e) :
    |∫ t in (0 : ℝ)..R, q t * f t| ≤
      |q R| * e + e * (∫ t in (0 : ℝ)..R, |qPrime t|) := by
  calc
    |∫ t in (0 : ℝ)..R, q t * f t| ≤
        |q R| * e + ∫ t in (0 : ℝ)..R, |qPrime t| * e :=
      abs_kernel_integral_le_primitive_envelope f q qPrime (fun _ => e)
        hf hqPrime continuous_const hq hR hP
    _ = |q R| * e + e * (∫ t in (0 : ℝ)..R, |qPrime t|) := by
      rw [intervalIntegral.integral_mul_const, mul_comm e]

/-- A separately proved variation bound V gives the final quantitative
transfer |integral q f| <= V e. This theorem supplies no arithmetic estimate. -/
theorem abs_kernel_integral_le_variation_mul_primitive_bound
    (f q qPrime : ℝ → ℝ) (hf : Continuous f) (hqPrime : Continuous qPrime)
    (hq : ∀ t : ℝ, HasDerivAt q (qPrime t) t)
    {R e V : ℝ} (hR : 0 ≤ R)
    (hP : ∀ t ∈ Icc (0 : ℝ) R, |∫ y in (0 : ℝ)..t, f y| ≤ e)
    (hV : |q R| + (∫ t in (0 : ℝ)..R, |qPrime t|) ≤ V) :
    |∫ t in (0 : ℝ)..R, q t * f t| ≤ V * e := by
  have he : 0 ≤ e := by simpa using hP 0 ⟨le_rfl, hR⟩
  calc
    |∫ t in (0 : ℝ)..R, q t * f t| ≤
        |q R| * e + e * (∫ t in (0 : ℝ)..R, |qPrime t|) :=
      abs_kernel_integral_le_primitive_bound f q qPrime hf hqPrime hq hR hP
    _ = (|q R| + (∫ t in (0 : ℝ)..R, |qPrime t|)) * e := by ring
    _ ≤ V * e := mul_le_mul_of_nonneg_right hV he

end RiemannResearch.Analysis.PrimitiveDiscrepancyTransfer
