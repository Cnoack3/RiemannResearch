import RiemannResearch.Analysis.JacobiClassGRH
import RiemannResearch.Analysis.JacobiFourierModel
import RiemannResearch.Analysis.JacobiFixedCapture
import RiemannResearch.Analysis.JacobiMinorEnergy
import RiemannResearch.RH.RamanujanOrdinatePhases
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# Rescaling the signed Fourier model

Source: JacobiFixedCapture.md. The two substitutions retain the padded
endpoint, the sign of the lag phase and the two logarithmic factors.
-/
noncomputable section
open MeasureTheory FourierTransform Finset
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.JacobiGap

/-- The unnormalized negative-frequency integral, including both padding sites. -/
def continuousWave (X : ℕ) (t β : ℝ) : ℂ :=
  ∫ x in Set.Ioc (X : ℝ) (2*X+2), negTone β x * bandWeight X t x

private theorem rescale_Ioc (f : ℝ → ℂ) {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    (∫ u in Set.Ioc a b, f (c*u)) =
      ((c : ℂ)⁻¹) * (∫ x in Set.Ioc (c*a) (c*b), f x) := by
  rw [← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hc.le),
    intervalIntegral.integral_comp_mul_left f hc.ne', Complex.real_smul, Complex.ofReal_inv]

theorem spatial_rescaling {X : ℕ} (hx : 0 < X) (t v : ℝ) :
    𝓕 (spatial X t) v =
      ((Real.log X / X : ℝ) : ℂ) * continuousWave X t (v/X) := by
  have hX : 0 < (X : ℝ) := by exact_mod_cast hx
  let f := fun x : ℝ => negTone (v/X) x * bandWeight X t x
  have hb : (1:ℝ) ≤ 2 + 2/X := by linarith [show (0:ℝ) ≤ 2/X by positivity]
  have he : (X:ℝ) * (2 + 2/X) = 2*X+2 := by field_simp
  have hr := rescale_Ioc f hb hX
  rw [mul_one, he] at hr
  calc
    _ = ∫ u in Set.Icc (1:ℝ) (2+2/X), (Real.log X : ℂ) * f (X*u) := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      by_cases hu : u ∈ Set.Icc (1:ℝ) (2 + 2/X)
      · have hu0 : 0 < u := lt_of_lt_of_le one_pos hu.1
        have hn : -2 * Real.pi * ((X:ℝ)*u) * (v/X) = -2 * Real.pi * u * v := by
          field_simp
        have hl : (Real.log ((X:ℝ)*u) : ℂ) - Real.log X = (Real.log u : ℂ) := by
          rw [Real.log_mul hX.ne' hu0.ne', Complex.ofReal_add, add_sub_cancel_left]
        simp only [spatial, Set.indicator_of_mem hu, smul_eq_mul, f, bandWeight, negTone,
          bandPhase, hn, hl, Complex.ofReal_div, Complex.ofReal_inv]
        simp only [div_eq_mul_inv]
        ring
      · simp [spatial,hu]
    _ = _ := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc, hr, Complex.ofReal_div,
        Complex.ofReal_natCast, div_eq_mul_inv, mul_assoc]
      rfl

theorem spatial_rescaling_mul {X : ℕ} (hx : 0 < X) (t β : ℝ) :
    𝓕 (spatial X t) (X*β) = ((Real.log X / X : ℝ) : ℂ) * continuousWave X t β := by
  rw [spatial_rescaling hx, mul_div_cancel_left₀ _ (by positivity : (X:ℝ) ≠ 0)]

/-- One denominator's continuous contribution in the original arc coordinates. -/
def modelArcIntegral (X q : ℕ) (t : ℝ) : ℂ :=
  let B := (quarterCut X : ℝ) / (q * (X:ℝ))
  ∫ β in Set.Icc (-B) B,
    negTone β 2 * continuousWave X t β * conj (continuousWave X 0 β)

theorem modelFactor_rescaling {X q : ℕ} (hx : 0 < X) (hq : 1 ≤ q) (hQ : q ≤ quarterCut X)
    (t : ℝ) : modelFactor t X q = (massScale X : ℂ) * modelArcIntegral X q t := by
  have hX : 0 < (X:ℝ) := by exact_mod_cast hx
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  let B := (quarterCut X : ℝ) / (q * (X:ℝ))
  let F := fun v : ℝ =>
    Complex.exp (((-4*Real.pi*v / X : ℝ) : ℂ) * Complex.I) *
      𝓕 (spatial X t) v * conj (𝓕 (spatial X 0) v)
  have hb : 0 ≤ B := by unfold B; positivity
  have he : (X:ℝ)*B = (quarterCut X:ℝ)/q := by unfold B; field_simp
  have hi : modelFactor t X q = ∫ v in arcBand X q, F v := by
    rw [modelFactor_integral, ← integral_indicator (show MeasurableSet (arcBand X q)
      from measurableSet_Icc)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ arcBand X q <;> simp [multiplier,hQ,hv,F]
  have hs : (∫ β in Set.Icc (-B) B, F (X*β)) = (X:ℂ)⁻¹ * modelFactor t X q := by
    rw [hi, arcBand, max_eq_left hq, integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioc, rescale_Ioc F (by linarith) hX, mul_neg, he,
      Complex.ofReal_natCast]
  have hr : (∫ β in Set.Icc (-B) B, F (X*β)) =
      ((Real.log X / X : ℝ) : ℂ)^2 * modelArcIntegral X q t := by
    unfold modelArcIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun β => ?_)
    have hc : -4 * Real.pi * ((X:ℝ)*β) / X = -2 * Real.pi * 2 * β := by field_simp; ring
    dsimp only [F, negTone]
    rw [hc, spatial_rescaling_mul hx, spatial_rescaling_mul hx, map_mul, Complex.conj_ofReal]
    ring
  have hXc : (X:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  rw [hs] at hr
  rw [show modelFactor t X q = (X:ℂ) *
    (((Real.log X / X : ℝ) : ℂ)^2 * modelArcIntegral X q t) by
      rw [← hr, mul_inv_cancel_left₀ hXc]]
  rw [massScale, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  field_simp

theorem signedModel_rescaling {X : ℕ} (hx : 0 < X) (t : ℝ) :
    signedModel X t = (massScale X : ℂ) *
      ∑ q ∈ Icc 1 (quarterCut X), (lagCoefficient q : ℂ) * modelArcIntegral X q t := by
  unfold signedModel
  rw [tsum_eq_sum (s := Icc 1 (quarterCut X)) ?_, mul_sum]
  · refine sum_congr rfl fun q hq => ?_
    rw [modelFactor_rescaling hx (mem_Icc.mp hq).1 (mem_Icc.mp hq).2]
    ring
  · intro q hq
    by_cases hz : q = 0
    · simp [hz,lagCoefficient]
    have h : ¬q ≤ quarterCut X := fun h => hq (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz,h⟩)
    simp [modelFactor_integral,multiplier,h]


/-- Includes the Möbius value and the density on one reduced class. -/
def centerWave (X q : ℕ) (t v : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) *
    ∫ x in Set.Ioc (X : ℝ) (2*X+2), negTone v x * (bandWeight X t x * (q.totient : ℂ)⁻¹)

theorem centerWave_eq (X q : ℕ) (t v : ℝ) :
    centerWave X q t v =
      ((ArithmeticFunction.moebius q : ℂ) / q.totient) * continuousWave X t v := by
  unfold centerWave continuousWave
  simp_rw [← mul_assoc]
  rw [integral_mul_const, div_eq_mul_inv]
  ring

theorem rescale_center_product {X q : ℕ} (hx : 0 < X) (hq : 1 ≤ q) (hQ : q ≤ quarterCut X)
    (t : ℝ) :
    let B := (quarterCut X : ℝ) / (q * (X:ℝ))
    (massScale X : ℂ) * (∫ β in Set.Icc (-B) B,
      negTone β 2 * centerWave X q t β * conj (centerWave X q 0 β)) =
      ((ArithmeticFunction.moebius q : ℂ) / q.totient)^2 * modelFactor t X q := by
  dsimp only
  rw [modelFactor_rescaling hx hq hQ]
  dsimp only [modelArcIntegral]
  rw [mul_left_comm _ (massScale X : ℂ)]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun β => ?_)
  simp only [centerWave_eq, map_mul, map_div₀, map_intCast, map_natCast]
  ring

open AddCircle RiemannResearch.RH.Pareto ActualZeroOrdinate Zeta23

local notation "𝕋₁" => AddCircle (1 : ℝ)

theorem shift_split (q a : ℕ) (β : ℝ) :
    fourier (-((2 : ℕ) : ℤ)) ((((a : ℝ)/q : ℝ) : 𝕋₁) + (β : 𝕋₁)) =
      conj (ZeroOrdinate.phase (2 : ℕ) (residueAngle q a)) * negTone β 2 := by
  rw [← AddCircle.coe_add, fourier_coe_apply, ZeroOrdinate.phase, ← Complex.exp_conj,
    negTone, ← Complex.exp_add]
  congr 1
  unfold residueAngle
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The continuous model has exactly the numerator sum and local coordinates
used when splitting the union of rational arcs. -/
theorem signedModel_centers {X : ℕ} (hx : 0 < X) (t : ℝ) :
    signedModel X t = (massScale X : ℂ) *
      ∑ q ∈ Icc 1 (quarterCut X), ∑ a ∈ reducedResidues q,
        ∫ β in Set.Icc (-((quarterCut X : ℝ)/(q*(X:ℝ)))) ((quarterCut X : ℝ)/(q*(X:ℝ))),
          fourier (-((2 : ℕ) : ℤ)) ((((a : ℝ)/q : ℝ) : 𝕋₁) + (β : 𝕋₁)) *
            (centerWave X q t β * conj (centerWave X q 0 β)) := by
  rw [signedModel_rescaling hx]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  let k := (ArithmeticFunction.moebius q : ℂ) / q.totient
  have he : (lagCoefficient q : ℂ) =
      (∑ a ∈ reducedResidues q, conj (ZeroOrdinate.phase (2 : ℕ) (residueAngle q a))) *
        k^2 := by
    rw [signed_centers q hq0, lagCoefficient]
    unfold k
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, div_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast]
    ring
  rw [he, sum_mul, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  unfold modelArcIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun β => ?_)
  simp only [shift_split,centerWave_eq,map_mul,map_div₀,map_intCast,map_natCast,k]
  ring

run_cmd do
  for decl in [``spatial_rescaling, ``modelFactor_rescaling, ``signedModel_rescaling,
      ``rescale_center_product, ``signedModel_centers] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
