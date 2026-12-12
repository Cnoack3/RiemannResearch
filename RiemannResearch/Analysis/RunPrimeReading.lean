import RiemannResearch.Analysis.HeatPrimeInversion
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite prime reading at arbitrary center and integral slope

The right-line inversions below are exact. A fixed slope and the changing
slopes of PrimeRuns.md use the same reduction. The zero trace is an argument,
so no contour shift or zero-sum estimate is implicit in these identities.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ArithmeticFunction Topology

namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

def runPrimeSum (j : ℕ) (h : ℝ) : ℝ :=
  ∑ p ∈ heatPrimes h, Real.log p * heatWeight h (h / (j : ℝ)) (Real.log p)

def runMain (j : ℕ) (h : ℝ) : ℝ :=
  Real.exp (h + (h / (j : ℝ)) / 4)

def runReading (j : ℕ) (h : ℝ) : ℝ :=
  (runMain j h - runPrimeSum j h) / Real.exp (h / 2 + (h / (j : ℝ)) / 16)

theorem runReading_nonneg_iff (j : ℕ) (h : ℝ) :
    0 ≤ runReading j h ↔ runPrimeSum j h ≤ runMain j h := by
  rw [runReading, le_div_iff₀ (Real.exp_pos _), zero_mul, sub_nonneg]

def runScale (j : ℕ) (h : ℝ) : ℝ :=
  Real.exp (h / 2 + (h / (j : ℝ)) / 16)

theorem runScale_pos (j : ℕ) (h : ℝ) : 0 < runScale j h := Real.exp_pos _

theorem runReading_heat_split {j : ℕ} {h : ℝ} (hj : 0 < j) (hh : 0 < h) :
    runReading j h =
      (runMain j h - heatMangoldt h (h / j) + heatOmitted h (h / j)) / runScale j h := by
  have ha : 0 < h / (j : ℝ) := by positivity
  have he : heatMangoldt h (h / j) = runPrimeSum j h + heatOmitted h (h / j) := by
    rw [heatMangoldt, ← (summable_heatMangoldt h ha).sum_add_tsum_compl (s := heatPrimes h)]
    unfold runPrimeSum heatOmitted
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
  rw [he, runReading, runScale]
  ring

/-- Real part of the vertical integral divided by 2π, parametrized by dt. -/
def runRight (h a : ℝ) : ℝ :=
  (∫ t : ℝ, heatTransform h a (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
    (-logDeriv riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re / (2 * Real.pi)

theorem runRight_eq (h : ℝ) {a : ℝ} (ha : 0 < a) :
    runRight h a = heatMangoldt h a := by
  rw [runRight, heat_logDeriv_inversion h ha (by norm_num : (1 : ℝ) < 2),
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact (div_eq_iff (by positivity : (2 : ℝ) * Real.pi ≠ 0)).mpr (mul_comm _ _)

/-- The second integral accounts for the full square series, including
even powers of exponent four and higher. -/
theorem runRight_square (h : ℝ) {a : ℝ} (ha : 0 < a) :
    runRight (h / 2) (a / 4) =
      2 * ∑' r : ℕ, (Λ r : ℝ) * heatWeight h a (2 * Real.log r) := by
  rw [runRight_eq _ (by positivity : 0 < a / 4), heatMangoldt_square h ha]

def runPrimeTailTerm (j : ℕ) (h : ℝ) (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 * h < Real.log p then (Λ p : ℝ) * heatWeight h (h / j) (Real.log p)
  else 0

def runPrimeTail (j : ℕ) (h : ℝ) : ℝ :=
  ∑' p : ℕ, runPrimeTailTerm j h p

/-- The complement after subtracting both the prime tail and the full
square series. Its smallness is a separate higher-power estimate. -/
def runPowerError (j : ℕ) (h : ℝ) : ℝ :=
  (heatOmitted h (h / j) - runPrimeTail j h -
    (∑' r : ℕ, (Λ r : ℝ) * heatWeight h (h / j) (2 * Real.log r))) / runScale j h

/-- At the original scale subtract the proposed normalized zero trace z. -/
def runContourError (j : ℕ) (h z : ℝ) : ℝ :=
  (runMain j h - runRight h (h / j)) / runScale j h - z

/-- At the square scale subtract only the normalized pole. -/
def runSquareError (j : ℕ) (h : ℝ) : ℝ :=
  (runRight (h / 2) (h / j / 4) / runScale j h - 1) / 2

theorem runReading_remainder {j : ℕ} {h : ℝ} (hj : 0 < j) (hh : 0 < h) (z : ℝ) :
    runReading j h - (1 / 2 + z) =
      runContourError j h z + runSquareError j h + runPowerError j h +
        runPrimeTail j h / runScale j h := by
  have ha : 0 < h / (j : ℝ) := by positivity
  rw [runReading_heat_split hj hh, runContourError, runSquareError, runPowerError,
    runRight_eq h ha, runRight_square h ha]
  ring

/-- A single absolute Dirichlet-series majorant for all cutoffs. -/
def runMajorant (p : ℕ) : ℝ :=
  ‖LSeries.term (fun r => (Λ r : ℂ)) 2 p‖

theorem summable_runMajorant : Summable runMajorant := by
  have hs : LSeriesSummable (fun r => (Λ r : ℂ)) 2 :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num : 1 < (2 : ℂ).re)
  exact hs.norm

private theorem runMajorant_prime {p : ℕ} (hp : p.Prime) :
    runMajorant p = (Λ p : ℝ) * Real.exp (-(2 * Real.log p)) := by
  rw [runMajorant, LSeries.term_of_ne_zero hp.ne_zero, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos hp.pos,
    Real.rpow_def_of_pos (by exact_mod_cast hp.pos : 0 < (p : ℝ)),
    Real.exp_neg, div_eq_mul_inv]
  norm_num [mul_comm]

private theorem runPrimeTailTerm_nonneg (j : ℕ) (h : ℝ) (p : ℕ) :
    0 ≤ runPrimeTailTerm j h p := by
  unfold runPrimeTailTerm
  split
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (heatWeight_nonneg _ _ _)
  · exact le_rfl

private theorem runPrimeTailTerm_bound {j : ℕ} {h : ℝ} (hj : 4 ≤ j) (hh : 0 < h)
    (p : ℕ) : runPrimeTailTerm j h p ≤
      runMajorant p * (Real.sqrt (Real.pi * (h / j)))⁻¹ := by
  unfold runPrimeTailTerm
  split
  next hp =>
    have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
    have hjp : 0 < (j : ℝ) := by linarith
    have ha : h / (j : ℝ) ≤ h / 4 := div_le_div_of_nonneg_left hh.le (by norm_num) hj'
    have hv : 2 * h ≤ Real.log p := hp.2.le
    have he : -((Real.log p - h)^2) / (h / j) ≤ -(2 * Real.log p) := by
      rw [div_le_iff₀ (by positivity : 0 < h / (j : ℝ))]
      calc
        _ ≤ -(2 * Real.log p) * (h / 4) := by
          nlinarith [sq_nonneg (Real.log p - 2 * h), mul_nonneg hh.le (sub_nonneg.mpr hv)]
        _ ≤ _ := mul_le_mul_of_nonpos_left ha (by linarith)
    rw [runMajorant_prime hp.1, heatWeight, div_eq_mul_inv (Real.exp _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) ArithmeticFunction.vonMangoldt_nonneg)
      (by positivity)
  next =>
    exact mul_nonneg (norm_nonneg _) (by positivity)

/-- No zero estimate is needed for the omitted primes. Even before
normalization their total tends to zero as the bandwidth grows. -/
theorem runPrimeTail_bound {j : ℕ} {h : ℝ} (hj : 4 ≤ j) (hh : 0 < h) :
    0 ≤ runPrimeTail j h ∧ runPrimeTail j h ≤
      (∑' p : ℕ, runMajorant p) / Real.sqrt (Real.pi * (h / j)) := by
  have hs := summable_runMajorant.mul_right (Real.sqrt (Real.pi * (h / j)))⁻¹
  have ht := hs.of_nonneg_of_le (runPrimeTailTerm_nonneg j h) (runPrimeTailTerm_bound hj hh)
  rw [runPrimeTail, div_eq_mul_inv, ← tsum_mul_right]
  exact ⟨tsum_nonneg (runPrimeTailTerm_nonneg j h),
    ht.tsum_le_tsum (runPrimeTailTerm_bound hj hh) hs⟩

theorem runPrimeTail_vanishes {ι : Type*} {l : Filter ι} {j : ι → ℕ} {h : ι → ℝ}
    (hj : ∀ᶠ n in l, 4 ≤ j n) (hh : ∀ᶠ n in l, 0 < h n)
    (hw : Tendsto (fun n => h n / (j n : ℝ)) l atTop) :
    Tendsto (fun n => runPrimeTail (j n) (h n) / runScale (j n) (h n)) l (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (hw.const_mul_atTop Real.pi_pos)
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := ∑' p : ℕ, runMajorant p)).div_atTop hs)
  · filter_upwards [hj, hh] with n h₁ h₂
    exact div_nonneg (runPrimeTail_bound h₁ h₂).1 (runScale_pos _ _).le
  · filter_upwards [hj, hh] with n h₁ h₂
    obtain ⟨hn, hb⟩ := runPrimeTail_bound h₁ h₂
    refine (div_le_self hn ?_).trans hb
    rw [runScale, Real.one_le_exp_iff]
    positivity

/-- Three remaining analytic limits suffice for the run comparison. The
finite prime cutoff costs nothing in this limit, even with moving slopes. -/
theorem runReading_reduction {ι : Type*} {l : Filter ι} {j : ι → ℕ} {h z : ι → ℝ}
    (hj : ∀ᶠ n in l, 4 ≤ j n) (hh : ∀ᶠ n in l, 0 < h n)
    (hw : Tendsto (fun n => h n / (j n : ℝ)) l atTop)
    (hc : Tendsto (fun n => runContourError (j n) (h n) (z n)) l (𝓝 0))
    (hs : Tendsto (fun n => runSquareError (j n) (h n)) l (𝓝 0))
    (hp : Tendsto (fun n => runPowerError (j n) (h n)) l (𝓝 0)) :
    Tendsto (fun n => runReading (j n) (h n) - (1 / 2 + z n)) l (𝓝 0) := by
  have ht := ((hc.add hs).add hp).add (runPrimeTail_vanishes hj hh hw)
  simp only [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hj, hh] with n h₁ h₂
  exact (runReading_remainder (by omega : 0 < j n) h₂ (z n)).symm

/-- Fixed-slope version with the pole contribution left in the limit. -/
theorem runReading_fixed_comparison {j : ℕ} (hj : 4 ≤ j) (z : ℝ → ℝ)
    (hc : Tendsto (fun t => runContourError j t (z t)) atTop (𝓝 0))
    (hs : Tendsto (runSquareError j) atTop (𝓝 0))
    (hp : Tendsto (runPowerError j) atTop (𝓝 0)) :
    Tendsto (fun t => runReading j t - z t) atTop (𝓝 (1 / 2)) := by
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hw : Tendsto (fun t : ℝ => t / (j : ℝ)) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_id.atTop_mul_const (inv_pos.mpr hjp)
  have ht := runReading_reduction (j := fun _ => j) (h := fun t : ℝ => t) (z := z)
    (Eventually.of_forall fun _ => hj) (eventually_gt_atTop 0) hw hc hs hp
  have hr := ht.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  rw [zero_add] at hr
  apply hr.congr'
  exact Eventually.of_forall fun t => by dsimp; ring

#print axioms runReading_heat_split
#print axioms runReading_remainder
#print axioms runPrimeTail_vanishes
#print axioms runReading_reduction
#print axioms runReading_fixed_comparison

end RiemannResearch.Analysis.PrimeRuns
