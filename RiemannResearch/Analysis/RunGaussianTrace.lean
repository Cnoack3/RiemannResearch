import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroGaussianLaplace
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full and discarded Gaussian traces with variable slope

Source: HeatPrimeTest.md §3 and the user-provided Gaussian domination.
Each summand pairs both signs of the ordinate and retains analytic
multiplicity. A single summable sequence controls the full trace after
a half-exponential damping, and controls the discarded trace with the
stronger factor exp(−h/4) for slope k² and cutoff 2k.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate ActualZeroGaussianLaplace

def gaussianZeroWeight (z : PositiveZero) : ℝ :=
  2 * (zeroMult z.1 : ℝ) * Real.exp (-(z.1.im ^ 2) * (1 / 64))

theorem gaussianZeroWeight_summable : Summable gaussianZeroWeight := by
  let ι : PositiveZero → ActualZero :=
    fun z => ⟨z.1, positive_zero_in_strip z.2.1 z.2.2⟩
  have hi : Function.Injective ι := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : ActualZero => (z : ℂ)) h)
  have hs := (ordinateHeatTrace_summable (by norm_num : (0 : ℝ) < 1 / 64)).norm
  refine ((hs.comp_injective hi).mul_left 2).congr ?_
  intro z
  simp [ι, gaussianZeroWeight, Complex.norm_exp, Complex.mul_re, mul_assoc]
  left
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

def gaussianZeroCost : ℝ := ∑' z, gaussianZeroWeight z

theorem gaussianZeroCost_nonneg : 0 ≤ gaussianZeroCost :=
  tsum_nonneg fun z => by unfold gaussianZeroWeight; positivity

/-- One conjugate pair, counted with multiplicity. -/
def heatPair (j : ℕ) (h : ℝ) (z : ℂ) : ℝ :=
  Real.exp (h * rate j z) * wave j h z

def fullRunTrace (j : ℕ) (h : ℝ) : ℝ := ∑' z : PositiveZero, heatPair j h z.1

private theorem pair_bound {j : ℕ} (hj : 0 < j) {h b : ℝ} (hh : (j : ℝ) ≤ h)
    (z : PositiveZero) (hr : rate j z.1 ≤ b - z.1.im ^ 2 / (64 * (j : ℝ))) :
    ‖heatPair j h z.1‖ ≤ gaussianZeroWeight z * Real.exp (b * h) := by
  have hp : 0 < (j : ℝ) := by exact_mod_cast hj
  have hx : z.1.im ^ 2 * (1 / 64) ≤ h * (z.1.im ^ 2 / (64 * (j : ℝ))) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg z.1.im)]
  have he : Real.exp (h * rate j z.1) ≤
      Real.exp (-(z.1.im ^ 2) * (1 / 64)) * Real.exp (b * h) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hx, mul_le_mul_of_nonneg_left hr (hp.le.trans hh)]
  have hw : |wave j h z.1| ≤ 2 * (zeroMult z.1 : ℝ) := by
    rw [wave, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (zeroMult z.1 : ℝ))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs, heatPair, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul he hw (abs_nonneg _) (by positivity)).trans ?_
  unfold gaussianZeroWeight
  exact le_of_eq (by ring)

private theorem pair_bound_full {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h)
    (z : PositiveZero) :
    ‖heatPair j h z.1‖ ≤ gaussianZeroWeight z * Real.exp (1 / 2 * h) := by
  have hz := positive_zero_in_strip z.2.1 z.2.2
  have ht := one_lt_im_of_positive_zero hz z.2.2
  refine pair_bound hj hh z ?_
  have hr : z.1.re ^ 2 ≤ 1 := by nlinarith [hz.2.1, hz.2.2]
  have hi : 1 ≤ z.1.im ^ 2 := by nlinarith
  have hp : 0 < (j : ℝ) := by exact_mod_cast hj
  unfold rate
  field_simp
  linarith only [hr, hi, mul_le_mul_of_nonneg_right hz.2.2.le hp.le]

theorem heatPair_summable {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    Summable (fun z : PositiveZero => heatPair j h z.1) :=
  (gaussianZeroWeight_summable.mul_right _).of_norm_bounded (pair_bound_full hj hh)

theorem fullRunTrace_bound {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    |fullRunTrace j h| ≤ gaussianZeroCost * Real.exp (1 / 2 * h) := by
  rw [fullRunTrace, ← Real.norm_eq_abs, gaussianZeroCost, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (heatPair_summable hj hh).norm).trans
    ((heatPair_summable hj hh).norm.tsum_le_tsum (pair_bound_full hj hh)
      (gaussianZeroWeight_summable.mul_right _))

/-- Positive zeros below the upper edge, transported into the carrier of
the absolutely summable series. -/
def positiveWindow (T : ℝ) : Finset PositiveZero := by
  classical
  exact (cutoff T).subtype (fun z => riemannZeta z = 0 ∧ 0 < z.im)

@[simp] theorem mem_positiveWindow (T : ℝ) (z : PositiveZero) :
    z ∈ positiveWindow T ↔ z.1.im ≤ T := by
  classical
  rw [positiveWindow, Finset.mem_subtype, mem_cutoff_iff_zeta]
  exact ⟨fun h => h.2.2, fun h => ⟨z.2.1, z.2.2, h⟩⟩

theorem positiveWindow_sum (T : ℝ) (f : ℂ → ℝ) :
    (∑ z ∈ positiveWindow T, f z.1) = ∑ z ∈ cutoff T, f z := by
  classical
  unfold positiveWindow
  rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem]
  intro z hz
  exact ⟨(mem_cutoff_iff_zeta.mp hz).1, (mem_cutoff_iff_zeta.mp hz).2.1⟩

theorem fullRunTrace_limit {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h)
    {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) :
    Tendsto (fun i => ∑ z ∈ cutoff (R i), heatPair j h z) atTop (𝓝 (fullRunTrace j h)) := by
  have he : Tendsto (fun i => positiveWindow (R i)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro S
    filter_upwards [hr.eventually_ge_atTop (∑ z ∈ S, |z.1.im|)] with i hi
    intro z hz
    exact (mem_positiveWindow _ _).mpr ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun x : PositiveZero => |x.1.im|)
        (fun _ _ => abs_nonneg _) hz).trans hi))
  have hs : Tendsto (fun S : Finset PositiveZero => ∑ z ∈ S, heatPair j h z.1)
      atTop (𝓝 (fullRunTrace j h)) := (heatPair_summable hj hh).hasSum
  exact (hs.comp he).congr (fun i => positiveWindow_sum (R i) (heatPair j h))

/-- Exponent estimate on the entire discarded portion of either half-plane. -/
theorem discarded_rate {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : IsNontrivialZero z)
    (ht : 2 * (k : ℝ) ≤ |z.im|) :
    rate (k ^ 2) z ≤ -(1 / 4 : ℝ) - z.im ^ 2 / (64 * (k : ℝ) ^ 2) := by
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (k : ℝ)) ht 2
  rw [sq_abs] at hsq
  have hz2 : z.re ^ 2 ≤ 1 := by nlinarith [hz.2.1, hz.2.2]
  rw [rate, Nat.cast_pow]
  field_simp
  linarith only [hsq, hz2, show (1 : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith,
    mul_le_mul_of_nonneg_right hz.2.2.le (sq_nonneg (k : ℝ))]

def discardedPair (k : ℕ) (h : ℝ) (z : PositiveZero) : ℝ :=
  if 2 * (k : ℝ) < z.1.im then heatPair (k ^ 2) h z.1 else 0

def discardedTrace (k : ℕ) (h : ℝ) : ℝ := ∑' z, discardedPair k h z

theorem discardedPair_bound {k : ℕ} (hk : 0 < k) {h : ℝ} (hh : ((k ^ 2 : ℕ) : ℝ) ≤ h)
    (z : PositiveZero) :
    ‖discardedPair k h z‖ ≤ gaussianZeroWeight z * Real.exp (-(1 / 4) * h) := by
  unfold discardedPair
  split
  · rename_i ht
    refine pair_bound (by positivity) hh z ?_
    rw [Nat.cast_pow]
    exact discarded_rate hk (positive_zero_in_strip z.2.1 z.2.2)
      (ht.le.trans (le_abs_self _))
  · rw [norm_zero]
    unfold gaussianZeroWeight
    positivity

theorem discardedPair_summable {k : ℕ} (hk : 0 < k) {h : ℝ} (hh : ((k ^ 2 : ℕ) : ℝ) ≤ h) :
    Summable (discardedPair k h) :=
  (gaussianZeroWeight_summable.mul_right _).of_norm_bounded (discardedPair_bound hk hh)

theorem fullRunTrace_split {k : ℕ} (hk : 0 < k) {h : ℝ} (hh : ((k ^ 2 : ℕ) : ℝ) ≤ h) :
    fullRunTrace (k ^ 2) h =
      (∑ z ∈ cutoff (2 * (k : ℝ)), heatPair (k ^ 2) h z) + discardedTrace k h := by
  classical
  let f := fun z : PositiveZero => heatPair (k ^ 2) h z.1
  have hs : Summable f := heatPair_summable (by positivity) hh
  have ht : (∑' z, (f - discardedPair k h) z) =
      ∑ z ∈ cutoff (2 * (k : ℝ)), heatPair (k ^ 2) h z := by
    rw [tsum_eq_sum (s := positiveWindow (2 * (k : ℝ))),
      ← positiveWindow_sum (2 * (k : ℝ)) (heatPair (k ^ 2) h)]
    · refine Finset.sum_congr rfl (fun z hz => ?_)
      simp [f, discardedPair, not_lt.mpr ((mem_positiveWindow _ _).mp hz)]
    · intro z hz
      rw [mem_positiveWindow] at hz
      simp [f, discardedPair, lt_of_not_ge hz]
  rw [← ht, discardedTrace]
  change (∑' z, f z) = _
  rw [show (∑' z, (f - discardedPair k h) z) =
    (∑' z, f z) - ∑' z, discardedPair k h z from hs.tsum_sub (discardedPair_summable hk hh)]
  exact (sub_add_cancel _ _).symm

theorem discardedTrace_bound {k : ℕ} (hk : 0 < k) {h : ℝ} (hh : ((k ^ 2 : ℕ) : ℝ) ≤ h) :
    |discardedTrace k h| ≤ gaussianZeroCost * Real.exp (-(1 / 4) * h) := by
  rw [discardedTrace, ← Real.norm_eq_abs, gaussianZeroCost, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (discardedPair_summable hk hh).norm).trans
    ((discardedPair_summable hk hh).norm.tsum_le_tsum (discardedPair_bound hk hh)
      (gaussianZeroWeight_summable.mul_right _))

#print axioms gaussianZeroWeight_summable
#print axioms fullRunTrace_split
#print axioms discardedTrace_bound

end RiemannResearch.Analysis.PrimeRuns
