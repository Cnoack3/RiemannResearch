import RiemannResearch.Analysis.RunPrimeReading
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import RiemannResearch.Analysis.HeatPrimeInversion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Direct signed integration of the finite prime reading
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Section 7.
Keep the cumulative prime sum constant after the finite cutoff and integrate
on the full line. This absorbs both endpoint corrections exactly.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

def heatSlope (t a u : ℝ) : ℝ := (-2/a) * (u-t) * heatWeight t a u

theorem heatWeight_hasDeriv (t a u : ℝ) :
    HasDerivAt (heatWeight t a) (heatSlope t a u) u := by
  have hd := ((((hasDerivAt_id' u).sub_const t).pow 2).neg.div_const a).exp.div_const
    (Real.sqrt (Real.pi * a))
  change HasDerivAt (heatWeight t a) _ u at hd
  convert! hd using 1
  simp only [heatSlope, heatWeight, Pi.neg_apply, Pi.pow_apply]
  ring

private theorem gaussian_integrable (t : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (heatWeight t a) ∧ Integrable (heatSlope t a) := by
  have he : heatWeight t a = fun u =>
      Real.exp (-(1/a) * (u-t)^2) / Real.sqrt (Real.pi * a) := by
    ext u
    rw [heatWeight]
    congr 2
    ring
  constructor
  · rw [he]
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1/a)).comp_sub_right t).div_const _
  · have hg := (((integrable_mul_exp_neg_mul_sq
        (by positivity : 0 < 1/a)).comp_sub_right t).div_const
          (Real.sqrt (Real.pi*a))).const_mul (-2/a)
    unfold heatSlope
    rw [he]
    refine hg.congr (Eventually.of_forall fun u => ?_)
    change (-2/a) * ((u-t) * Real.exp (-(1/a) * (u-t)^2) / _) = _
    ring

private theorem tilted_weight (t : ℝ) {a : ℝ} (ha : 0 < a) :
    Real.exp * heatWeight t a = fun u =>
      Real.exp (t + a/4) * heatWeight (t+a/2) a u := by
  ext u
  simp only [Pi.mul_apply,heatWeight,← mul_div_assoc,← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem tilted_integrable (t : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (Real.exp * heatWeight t a) ∧ Integrable (Real.exp * heatSlope t a) := by
  have hg := gaussian_integrable (t+a/2) ha
  constructor
  · rw [tilted_weight t ha]
    exact hg.1.const_mul _
  · refine ((hg.2.sub hg.1).const_mul (Real.exp (t+a/4))).congr
      (Eventually.of_forall fun u => ?_)
    have he := congrFun (tilted_weight t ha) u
    simp only [heatSlope,Pi.mul_apply,Pi.sub_apply] at he ⊢
    have he' : (-2/a) * (u-(t+a/2)) - 1 = (-2/a) * (u-t) := by field_simp; ring
    rw [show Real.exp u * (-2/a * (u-t) * heatWeight t a u) =
      (-2/a * (u-t)) * (Real.exp u * heatWeight t a u) by ring, he, ← he']
    ring

theorem integral_tilted_heat (t : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ u, Real.exp u * heatWeight t a u) = Real.exp (t + a/4) := by
  change (∫ u, (Real.exp * heatWeight t a) u) = _
  rw [tilted_weight t ha,integral_const_mul]
  have he : (∫ u, heatWeight (t+a/2) a u) = 1 := by
    have hg := integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1/a) * x^2))
      (t+a/2) (μ := volume)
    rw [integral_gaussian,one_div, div_inv_eq_mul] at hg
    unfold heatWeight
    rw [integral_div]
    apply (div_eq_iff (by positivity : Real.sqrt (Real.pi*a) ≠ 0)).mpr
    rw [one_mul, ← hg]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    ring
  rw [he, mul_one]

theorem integral_exp_heatSlope (t : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ u, Real.exp u * heatSlope t a u) = -Real.exp (t+a/4) := by
  obtain ⟨hw,hs⟩ := tilted_integrable t ha
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (u := Real.exp) (v := heatWeight t a)
    (fun u _ => Real.hasDerivAt_exp u) (fun u _ => heatWeight_hasDeriv t a u) hs hw hw,
    integral_tilted_heat t ha]

/-- θ at exp u, frozen at the last allowed prime once u reaches 2t.
We use the left-continuous version at jumps, immaterial to integration. -/
def frozenTheta (t u : ℝ) :=
  ∑ p ∈ heatPrimes t, (Ioi (Real.log p)).indicator (fun _ => Real.log p) u

def signedThetaIntegral (j : ℕ) (t : ℝ) : ℝ :=
  ∫ u : ℝ, (frozenTheta t u - Real.exp u) * heatSlope t (t/j) u

private theorem frozen_product (t a : ℝ) :
    (fun u => frozenTheta t u * heatSlope t a u) =
      fun u => ∑ p ∈ heatPrimes t,
        (Ioi (Real.log p)).indicator (fun x => Real.log p * heatSlope t a x) u := by
  funext u
  rw [frozenTheta,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : u ∈ Ioi (Real.log p) <;> simp [h]

theorem signedThetaIntegral_eq {j : ℕ} {t : ℝ} (hj : 0 < j) (ht : 0 < t) :
    signedThetaIntegral j t = runMain j t - runPrimeSum j t := by
  let a := t / (j:ℝ)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨hi,hs⟩ := gaussian_integrable t ha
  have hz : Tendsto (heatWeight t a) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun u _ => heatWeight_hasDeriv t a u) hs.integrableOn hi.integrableOn
  have hsum (p : ℕ) (_ : p ∈ heatPrimes t) :
      Integrable ((Ioi (Real.log p)).indicator (fun x => Real.log p * heatSlope t a x)) :=
    (hs.const_mul _).indicator measurableSet_Ioi
  have hf : Integrable (fun u => frozenTheta t u * heatSlope t a u) := by
    rw [frozen_product]
    exact integrable_finsetSum _ hsum
  have he : (∫ u, frozenTheta t u * heatSlope t a u) = -runPrimeSum j t := by
    rw [frozen_product, integral_finsetSum _ hsum, runPrimeSum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => heatWeight_hasDeriv t a u)
        hs.integrableOn hz,zero_sub,mul_neg]
  unfold signedThetaIntegral
  simp only [sub_mul]
  have he' : Integrable (fun u => Real.exp u * heatSlope t a u) := (tilted_integrable t ha).2
  rw [integral_sub hf he',he,integral_exp_heatSlope t ha]
  unfold runMain a
  ring

/-- Exact endpoint form. The left-continuous integrand on the lower
half-line is paired with the inclusive prime mass in the boundary term. -/
theorem signedTheta_boundary {j : ℕ} {t : ℝ} (hj : 0 < j) (ht : 0 < t) :
    let a := t / (j:ℝ)
    let M := ∑ p ∈ heatPrimes t, Real.log p
    runMain j t - runPrimeSum j t =
      (∫ u in Iic (2*t), (frozenTheta t u - Real.exp u) * heatSlope t a u)
      - heatWeight t a (2*t) * (M - Real.exp (2*t))
      + ∫ u in Ioi (2*t), Real.exp u * heatWeight t a u := by
  intro a M
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨hi,hs⟩ := gaussian_integrable t ha
  obtain ⟨hw,hp⟩ := tilted_integrable t ha
  have hz : Tendsto (heatWeight t a) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun u _ => heatWeight_hasDeriv t a u) hs.integrableOn hi.integrableOn
  have hp' : Integrable (fun u => Real.exp u * heatSlope t a u) := hp
  have hd (u : ℝ) : HasDerivAt (Real.exp * heatWeight t a)
      ((Real.exp * heatWeight t a + Real.exp * heatSlope t a) u) u :=
    (Real.hasDerivAt_exp u).mul (heatWeight_hasDeriv t a u)
  have hz' : Tendsto (Real.exp * heatWeight t a) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun u _ => hd u) (hw.add hp).integrableOn hw.integrableOn
  have htop : ∀ u ∈ Ioi (2*t), frozenTheta t u = M := by
    intro u hu
    refine Finset.sum_congr rfl fun p h => ?_
    have hpp := (Finset.mem_filter.mp h).2
    have he : (p:ℝ) ≤ Real.exp (2*t) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp
        (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    have hlt : Real.log p < u := lt_of_le_of_lt
      ((Real.log_le_iff_le_exp (by exact_mod_cast hpp.pos : 0 < (p:ℝ))).mpr he) hu
    exact indicator_of_mem (show u ∈ Ioi (Real.log p) from hlt) _
  have hf : Integrable (fun u => frozenTheta t u * heatSlope t a u) := by
    rw [frozen_product]
    exact integrable_finsetSum _ fun p _ => (hs.const_mul _).indicator measurableSet_Ioi
  have hint : Integrable (fun u => (frozenTheta t u - Real.exp u) * heatSlope t a u) := by
    simp only [sub_mul]
    exact hf.sub hp
  rw [← signedThetaIntegral_eq hj ht,signedThetaIntegral,
    ← integral_add_compl measurableSet_Iic hint, compl_Iic]
  have he := integral_Ioi_mul_deriv_eq_deriv_mul (a := 2*t)
    (u := Real.exp) (v := heatWeight t a) (u' := Real.exp) (v' := heatSlope t a)
    (fun u _ => Real.hasDerivAt_exp u) (fun u _ => heatWeight_hasDeriv t a u)
    hp.integrableOn hw.integrableOn (hd _).continuousAt.continuousWithinAt hz'
  rw [Pi.mul_apply,zero_sub] at he
  have hi' : (∫ u in Ioi (2*t), (frozenTheta t u-Real.exp u) * heatSlope t a u) =
      -M * heatWeight t a (2*t) + Real.exp (2*t) * heatWeight t a (2*t) +
      ∫ u in Ioi (2*t), Real.exp u * heatWeight t a u := by
    rw [setIntegral_congr_fun measurableSet_Ioi (show EqOn
      (fun u => (frozenTheta t u - Real.exp u)*heatSlope t a u)
      (fun u => M*heatSlope t a u - Real.exp u*heatSlope t a u) (Ioi (2*t)) from
        fun u hu => by simp only [htop u hu,sub_mul])]
    rw [integral_sub (hs.const_mul M).integrableOn hp'.integrableOn,integral_const_mul,he,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => heatWeight_hasDeriv t a u)
        hs.integrableOn hz]
    ring
  rw [hi']
  ring
#print axioms signedTheta_boundary

#print axioms integral_tilted_heat
#print axioms signedThetaIntegral_eq
end RiemannResearch.Analysis.PrimeRuns
