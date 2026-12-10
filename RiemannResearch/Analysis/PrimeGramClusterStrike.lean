import RiemannResearch.Analysis.PrimeGramInterlacingIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The signed single-strike reduction at every cluster rank

Integrate the ordered-simplex estimate (13) from
`PRIME_ORDINATE_GRAM_CURVATURE.md` before applying the secant to the actual
dyadic scan. Both sides use the same width and keep occurrence labels at ties.
-/
noncomputable section
open MeasureTheory Finset Set Filter
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature
open DyadicAnchoredSinePairs

def integratedClusterModel (n : ℕ) (T s : ℝ) := ∫ r in (0:ℝ)..s, anchoredClusterIntegral n T r

def clusterErrorCoefficient (n : ℕ) (T s : ℝ) : ℝ :=
  let k := n+1
  phaseScale k * k.factorial * ((k:ℝ)*(2/Real.log T) + 2*Real.pi^2*k^2*s^2) *
    (hilbertMoment 3 n).det

private theorem anchoredCluster_continuous (n : ℕ) (T : ℝ) : Continuous (anchoredClusterIntegral n T) := by
  let ν := (cubeVolume n).restrict (orderChamber n)
  let f := fun q (x : Fin n → ℝ) ↦ (primeGram T (anchoredNodes q x)).det.re
  have hf : Continuous f.uncurry := continuous_anchored_primeGram n T
  letI : IsFiniteMeasure (cubeVolume n) := by unfold cubeVolume; infer_instance
  letI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  let S := Set.Icc (fun _ : Fin n ↦ (0:ℝ)) (fun _ ↦ 1)
  have hS : ∀ᵐ x ∂ν, x ∈ S := by
    exact ((cube_coordinates n).filter_mono (ae_mono Measure.restrict_le_self)).mono
      fun _ hx ↦ ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩
  have hg := continuous_parametric_integral_of_continuous (μ:=ν) hf (show IsCompact S from isCompact_Icc)
  simp only [Measure.restrict_eq_self_of_ae_mem hS] at hg
  exact (continuous_id.pow n).mul hg

private theorem integrate_cluster_upper (n : ℕ) (T : ℝ) {s K : ℝ} {p : ℕ} (hs : 0 ≤ s)
    (hpt : ∀ r ∈ Icc (0 : ℝ) s, anchoredClusterIntegral n T r ≤ K * r ^ p) :
    integratedClusterModel n T s ≤ K * s ^ (p + 1) / ((p + 1 : ℕ) : ℝ) := by
  calc
    integratedClusterModel n T s ≤ ∫ r in (0:ℝ)..s, K*r^p :=
      intervalIntegral.integral_mono_on hs ((anchoredCluster_continuous n T).intervalIntegrable _ _)
        ((show Continuous (fun r : ℝ ↦ K*r^p) by fun_prop).intervalIntegrable _ _) hpt
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _),sub_zero]
      push_cast
      ring

theorem integratedClusterModel_upper (n : ℕ) {T s : ℝ} (ht : 1 < T) (hs : 0 ≤ s) :
    integratedClusterModel n T s ≤ (orderedCoefficient n + clusterErrorCoefficient n T s) *
      s^(clusterExponent n + 1) / ((clusterExponent n + 1 : ℕ):ℝ) := by
  let p := clusterExponent n
  let K := orderedCoefficient n + clusterErrorCoefficient n T s
  have hpt (r : ℝ) (hr : r ∈ Icc (0:ℝ) s) : anchoredClusterIntegral n T r ≤ K*r^p := by
    have H := (abs_le.mp (integrated_cluster_error n ht hr.1)).2
    have hlo : 0 ≤ phaseScale (n+1) := by unfold phaseScale squaredInverseFactorials; positivity
    have hm : clusterErrorCoefficient n T r ≤ clusterErrorCoefficient n T s := by
      dsimp only [clusterErrorCoefficient]
      apply mul_le_mul_of_nonneg_right _ (hilbert_det_pos n (by norm_num : 0 < (3 : ℝ))).le
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlo (by positivity))
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) (by positivity)
    have ha := mul_le_mul_of_nonneg_right hm (pow_nonneg hr.1 p)
    change anchoredClusterIntegral n T r - orderedCoefficient n*r^p ≤ clusterErrorCoefficient n T r*r^p at H
    dsimp only [K]
    linarith only [H,ha]
  exact integrate_cluster_upper n T hs hpt

private theorem cluster_strike_of_integral_bound (n : ℕ) {p : ℕ} {T q α e K : ℝ}
    (hq : 0 < q) (hα : 1 < α) (hm : 0 < mass (block T))
    (hscan : dyadicLabelScan T (n+1) (α*q) ≤ integratedClusterModel n T (α*q) + e)
    (hmodel : integratedClusterModel n T (α*q) ≤ K*(α*q)^(p+1)/((p+1:ℕ):ℝ)) :
    dyadicInclusiveClusters T (n+1) q ≤ K*α^(p+1)/(((p+1:ℕ):ℝ)*(α-1))*q^p +
      e/((α-1)*q) := by
  have hp : ((p+1:ℕ):ℝ) ≠ 0 := by positivity
  have hbound : dyadicLabelScan T (n+1) (α*q) ≤ (K/((p+1:ℕ):ℝ))*(α*q)^(p+1)+e := by
    apply hscan.trans
    exact add_le_add (hmodel.trans_eq (by ring)) (le_refl e)
  apply (dyadic_cluster_single_strike T (n+1) p hq hα hm hbound).trans_eq
  rw [mul_pow, pow_succ q]
  field_simp [hq.ne', (sub_pos.mpr hα).ne', hp]
  <;> ring

theorem signed_cluster_strike (n : ℕ) {T q α e : ℝ} (ht : 1 < T) (hq : 0 < q)
    (hα : 1 < α) (hm : 0 < mass (block T))
    (hscan : dyadicLabelScan T (n+1) (α*q) ≤ integratedClusterModel n T (α*q) + e) :
    dyadicInclusiveClusters T (n+1) q ≤ (orderedCoefficient n + clusterErrorCoefficient n T (α*q)) *
      α^(clusterExponent n+1) / (((clusterExponent n+1:ℕ):ℝ)*(α-1)) * q^clusterExponent n +
      e/((α-1)*q) := by
  exact cluster_strike_of_integral_bound n hq hα hm hscan
    (integratedClusterModel_upper n ht (show 0 ≤ α*q by positivity))

/-- The finite coalescent coefficient gives a one-sided model bound at every width. -/
theorem integrated_coalescent_upper (n : ℕ) {T s : ℝ} (ht : 1 < T) (hs : 0 ≤ s) :
    integratedClusterModel n T s ≤ orderedCoalescent n T * s ^ (clusterExponent n + 1) /
      ((clusterExponent n + 1 : ℕ) : ℝ) := by
  apply integrate_cluster_upper n T hs
  intro r hr
  exact sub_nonneg.mp (integrated_signed_interlacing n ht hr.1).1

theorem signed_coalescent_strike (n : ℕ) {T q α e : ℝ} (ht : 1 < T) (hq : 0 < q)
    (hα : 1 < α) (hm : 0 < mass (block T))
    (hscan : dyadicLabelScan T (n+1) (α*q) ≤ integratedClusterModel n T (α*q) + e) :
    dyadicInclusiveClusters T (n+1) q ≤ orderedCoalescent n T *
      α^(clusterExponent n+1) / (((clusterExponent n+1:ℕ):ℝ)*(α-1)) * q^clusterExponent n +
      e/((α-1)*q) := by
  exact cluster_strike_of_integral_bound n hq hα hm hscan
    (integrated_coalescent_upper n ht (show 0 ≤ α*q by positivity))

/-- For exponent p > 0, the strike 1+1/p minimizes the coefficient in the
single-strike estimate over all strikes greater than one. -/
theorem optimal_cluster_strike {p : ℕ} (hp : 0 < p) {α : ℝ} (hα : 1 < α) :
    let b := 1 + 1 / (p : ℝ)
    b^p ≤ α^(p+1) / (((p : ℝ)+1)*(α-1)) ∧
      b^(p+1) / (((p : ℝ)+1)*(b-1)) = b^p := by
  let b := 1 + 1 / (p : ℝ)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hb : 0 < b := by dsimp [b]; positivity
  have hbp : b * p = (p : ℝ)+1 := by dsimp [b]; field_simp
  have hden : 0 < ((p : ℝ)+1)*(α-1) := mul_pos (by positivity) (sub_pos.mpr hα)
  have hα' : 0 < α := zero_lt_one.trans hα
  have ht := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg hα'.le hb.le)) (p+1)
  push_cast at ht
  have hmul := mul_le_mul_of_nonneg_left ht (pow_nonneg hb.le (p+1))
  have hright : b^(p+1)*(α/b)^(p+1) = α^(p+1) := by
    rw [← mul_pow, show b*(α/b) = α by field_simp]
  have hleft : b^(p+1)*(1+((p:ℝ)+1)*(α/b-1)) = b^p*(((p:ℝ)+1)*(α-1)) := by
    calc
      _ = b^p*(b+((p:ℝ)+1)*(α-b)) := by rw [pow_succ]; field_simp
      _ = _ := by congr 1; nlinarith only [hbp]
  change b^p ≤ _ ∧ _ = b^p
  constructor
  · apply (le_div_iff₀ hden).mpr
    simpa only [hleft, hright] using hmul
  · change b^(p+1) / (((p:ℝ)+1)*(b-1)) = b^p
    have h : ((p:ℝ)+1)*(b-1) = b := by dsimp [b]; field_simp <;> ring
    rw [h]
    exact (div_eq_iff hb.ne').mpr (pow_succ b p)

end RiemannResearch.Analysis.PrimeGramCurvature
