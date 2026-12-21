import RiemannResearch.Analysis.HankelMobiusEnergy
import RiemannResearch.Analysis.HankelDistinctCount
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ResidualZeroSensors
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# From a uniform residue estimate to the continuous peak law

Source: user-provided argument. The local estimate `UniformProfile` is a paper
input. This file integrates its actual translated Gaussians, including their
constants. The largest order defaults to one on an empty interval.
-/

noncomputable section
open MeasureTheory Filter Zeta23 LiCriterion
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HankelWindow.MobiusGrid
open ActualZeroOrdinate

def Regular (H : ℝ) : Prop := 0 < H ∧ ∀ z ∈ cutoff H, z.im < H

def maxOrder (H : ℝ) : ℕ := max 1 ((cutoff H).sup zeroMult)

def exponent (H : ℝ) : ℕ := 4 * (maxOrder H - 1)

def leaders (H : ℝ) := (cutoff H).filter fun z => zeroMult z = maxOrder H

def residueSq (z : ℂ) : ℝ :=
  ‖(zeroMult z : ℂ) / iteratedDeriv (zeroMult z) riemannZeta z‖ ^ 2

def gauss (x : ℝ) := Real.exp (-(1 / 16 : ℝ) * x ^ 2)

def profile (H : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ z ∈ leaders H, (Real.pi / 8 * residueSq z) * gauss (k * t - k * z.im)

def leading (H : ℝ) : ℝ :=
  Real.pi * Real.sqrt Real.pi / 2 * ∑ z ∈ leaders H, residueSq z

/-- The contour and local polynomial calculation. The error is uniform in t. -/
def UniformProfile (H : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ t ∈ Set.Icc 0 H,
    |density k t / (k : ℝ) ^ exponent H - profile H k t| ≤ C / (k : ℝ)^2

theorem gauss_mass {H y : ℝ} (hy : 0 < y) (hyH : y < H) :
    Tendsto (fun k : ℕ => (k : ℝ) * ∫ t in (0 : ℝ)..H, gauss (k * t - k * y))
      atTop (𝓝 (4 * Real.sqrt Real.pi)) := by
  have hl : Tendsto (fun k : ℕ => (k : ℝ) * 0 - k * y) atTop atBot := by
    simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hy)
  have hr : Tendsto (fun k : ℕ => (k : ℝ) * H - k * y) atTop atTop := by
    simp_rw [← mul_sub]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hyH)
  have hg : Integrable gauss := integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 16 : ℝ))
  have hv : (∫ x : ℝ, gauss x) = 4 * Real.sqrt Real.pi := by
    unfold gauss
    rw [integral_gaussian, show Real.pi / (1/16) = 4^2 * Real.pi by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  simp_rw [intervalIntegral.mul_integral_comp_mul_sub]
  rw [← hv]
  exact intervalIntegral_tendsto_integral hg hl hr

theorem profile_mass {H : ℝ} (hH : Regular H) :
    Tendsto (fun k : ℕ => (k : ℝ) * ∫ t in (0 : ℝ)..H, profile H k t)
      atTop (𝓝 (leading H)) := by
  have he (k : ℕ) : (k : ℝ) * (∫ t in (0 : ℝ)..H, profile H k t) =
      ∑ z ∈ leaders H, (Real.pi / 8 * residueSq z) *
        (k * ∫ t in (0 : ℝ)..H, gauss (k * t - k * z.im)) := by
    unfold profile
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [intervalIntegral.integral_const_mul, mul_left_comm]
    · intro z _
      unfold gauss
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [he]
  unfold leading
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun z hz => ?_
  have hz' := (Finset.mem_filter.mp hz).1
  have hm := gauss_mass (mem_cutoff.mp hz').2.1 (hH.2 z hz')
  convert hm.const_mul (Real.pi / 8 * residueSq z) using 2
  ring

theorem energy_limit {H : ℝ} (hH : Regular H) (hp : UniformProfile H) :
    Tendsto (fun k : ℕ => energy H k / (k : ℝ) ^ exponent H)
      atTop (𝓝 (leading H)) := by
  obtain ⟨C,hC⟩ := hp
  have hlim : Tendsto (fun k : ℕ => C * H / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun k : ℕ => energy H k / (k : ℝ) ^ exponent H -
      k * ∫ t in (0 : ℝ)..H, profile H k t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hC, eventually_gt_atTop (0 : ℕ)] with k hk hk0
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hi : IntervalIntegrable (fun t => density k t / (k : ℝ) ^ exponent H)
        volume 0 H := ((density_continuous k).div_const _).intervalIntegrable _ _
    have hj : IntervalIntegrable (profile H k) volume 0 H := by
      unfold profile gauss
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [energy, mul_div_assoc, ← mul_sub, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_sub hi hj, norm_mul, Real.norm_of_nonneg hk'.le]
    calc
      _ ≤ (k : ℝ) * (C / (k : ℝ)^2 * |H - 0|) := by
        apply mul_le_mul_of_nonneg_left _ hk'.le
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [Real.norm_eq_abs]
        rw [Set.uIoc_of_le hH.1.le] at ht
        exact hk t ⟨ht.1.le,ht.2⟩
      _ = C * H / (k : ℝ) := by
        rw [sub_zero, abs_of_pos hH.1]
        field_simp
  simpa only [sub_add_cancel, zero_add] using hdiff.add (profile_mass hH)

theorem leading_pos {H : ℝ} (hne : (cutoff H).Nonempty) : 0 < leading H := by
  have hmem : (leaders H).Nonempty := by
    obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_sup (cutoff H) hne zeroMult
    refine ⟨z,Finset.mem_filter.mpr ⟨hz,?_⟩⟩
    rw [maxOrder, he, max_eq_right (multiplicity_pos hz)]
  unfold leading
  apply mul_pos (by positivity)
  apply Finset.sum_pos _ hmem
  intro z hz
  have hm := (Finset.mem_filter.mp hz).1
  have hn : (zeroMult z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiplicity_pos hm).ne'
  have hd := ResidualZeroSensors.zeta_multiplicity_derivative_ne_zero z (mem_cutoff.mp hm).1
  exact pow_pos (norm_pos_iff.mpr (div_ne_zero hn hd)) _

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.energy_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_limit

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.leading_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leading_pos

end RiemannResearch.Analysis.HankelWindow.MobiusGrid
