import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.FMZRealLandauBand
import RiemannResearch.Analysis.ActualSimonicSelbergQuarter
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The critical Sobolev test on a general frequency vector

We restrict the Fourier series to the actual ordinate orbit. A character
constant on this orbit is removed before summing the zero occurrences. For
the other characters the formula is the signed Fourier bias of Ford, Meng
and Zaharescu, https://arxiv.org/abs/1511.06814, Theorem 1 and Lemma 1.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ZeroOrdinate ActualZeroOrdinate

/-- Angular frequency on the line t ↦ tα in the standard torus. -/
def angularFrequency {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  (2 * Real.pi) * ∑ i, (k i : ℝ) * α i

theorem angularFrequency_bound {d : ℕ} (α : Fin d → ℝ) (k : Fin d → ℤ) :
    |angularFrequency α k| ≤ ((2 * Real.pi) * ∑ i, |α i|) * ‖k‖ := by
  unfold angularFrequency
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hs := Finset.abs_sum_le_sum_abs (fun i => (k i : ℝ) * α i) Finset.univ
  simp only [abs_mul] at hs
  have hm := ActualPrimeTorusFMZ.weighted_logheight_le_norm (fun i => |α i|)
    (fun i => abs_nonneg _) k
  calc
    _ ≤ (2 * Real.pi) * (‖k‖ * ∑ i, |α i|) :=
      mul_le_mul_of_nonneg_left (hs.trans hm) (by positivity)
    _ = _ := by ring

/-- Fourier series of the orbit test after subtracting every character constant
on the orbit. On a dense orbit only the usual constant Fourier mode is removed. -/
def centeredOrbitTest {ι : Type*} (a : ι → ℂ) (u : ι → ℝ) (t : ℝ) : ℂ :=
  ∑' k, if u k = 0 then 0 else a k * phase (u k) t

/-- Exact exchange of the Fourier series with the multiplicity-weighted zero sum. -/
theorem centeredOrbitTest_exchange {ι : Type*} (a : ι → ℂ) (u : ι → ℝ)
    (ha : Summable fun k => ‖a k‖) (T : ℝ) :
    (ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a u ρ.im)) / (T : ℂ) =
      ∑' k, a k * ordinateMode T (u k) := by
  classical
  let f := fun (c : Copies T) k => if u k = 0 then (0 : ℂ) else a k * phase (u k) c.1.1.im
  have hf (c : Copies T) : Summable (f c) := by
    refine ha.of_norm_bounded fun k => ?_
    dsimp [f]
    split_ifs <;> simp
  rw [sum_eq_copies]
  change (∑ c, ∑' k, f c k) / (T : ℂ) = _
  rw [← Summable.tsum_finsetSum (fun c _ => hf c), div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro k
  rw [ordinateMode_eq]
  by_cases hk : u k = 0
  · simp [f, hk]
  · simp only [f, if_neg hk, sub_zero, ordinateSum, sum_eq_copies, div_eq_mul_inv,
      ← Finset.mul_sum, mul_assoc]

/-- Critical Sobolev endpoint for a general real vector with an exponential
lower bound on its active nonzero frequencies. The centering and normalization
are part of the statement, and the sum counts actual analytic multiplicity. -/
theorem criticalSobolev_ordinate_limit {d : ℕ} (α : Fin d → ℝ) (a : (Fin d → ℤ) → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (henergy : Summable (FMZCriticalSobolev.energy a))
    (hfloor : ∀ k, a k ≠ 0 → angularFrequency α k ≠ 0 →
      Real.exp (-(A * (1 + ‖k‖))) ≤ |angularFrequency α k|)
    (hlandau : RealLandauBand) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    Tendsto (fun T : ℝ =>
      (ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  have ha := FMZCriticalSobolev.summable_norm_of_energy henergy
  have ht := FMZCriticalSobolev.tendsto_radius_mul_tail henergy
  simp_rw [centeredOrbitTest_exchange _ _ ha]
  exact actual_FMZ_of_weak_tail a _ _ hA
    (show 0 ≤ (2 * Real.pi) * ∑ i, |α i| by positivity) norm_nonneg ha ht
    (fun k _ => angularFrequency_bound α k) hfloor hlandau hslope hD

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.criticalSobolev_ordinate_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms criticalSobolev_ordinate_limit

/-- Absorb a positive prefactor into the exponential floor used in the
small-frequency estimate. -/
theorem rescale_exponential_floor {B c r y : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hr : 0 ≤ r) (h : c * Real.exp (-(B * r)) ≤ y) :
    Real.exp (-((B + |Real.log c|) * (1 + r))) ≤ y := by
  calc
    _ ≤ Real.exp (Real.log c - B * r) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hB, neg_abs_le (Real.log c), mul_nonneg (abs_nonneg (Real.log c)) hr]
    _ = c * Real.exp (-(B * r)) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hc]
    _ ≤ _ := h

/-- The signed one-point law from the precise published analytic inputs
(Ford–Meng–Zaharescu, Lemma 1, and Simonič, equation (5)). Only active
nonconstant orbit characters must satisfy the Diophantine bound. -/
theorem criticalSobolev_FMZ_of_published_inputs {d : ℕ} (α : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (henergy : Summable (FMZCriticalSobolev.energy a))
    (hfloor : ∀ k, a k ≠ 0 → angularFrequency α k ≠ 0 →
      c * Real.exp (-(B * ‖k‖)) ≤ |angularFrequency α k|)
    (hFMZ : FMZRealLandauFormula) (hSim : SimonicDyadicSource) :
    Tendsto (fun T : ℝ =>
      (ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  refine criticalSobolev_ordinate_limit α a (A := B + |Real.log c|)
    (add_nonneg hB (abs_nonneg _)) henergy ?_
    (realLandauBand_of_FMZ_formula hFMZ) (by norm_num : (0 : ℝ) < 1 / 4)
    (uniformSelbergDensity_quarter_of_simonic hSim)
  intro k hk hu
  exact rescale_exponential_floor hB hc (norm_nonneg k) (hfloor k hk hu)

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.criticalSobolev_FMZ_of_published_inputs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms criticalSobolev_FMZ_of_published_inputs

end RiemannResearch.Analysis.GeneralFrequencyFMZ
