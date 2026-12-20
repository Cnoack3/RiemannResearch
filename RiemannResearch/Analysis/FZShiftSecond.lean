import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.FZDyadicInterior
import RiemannResearch.Analysis.FZDyadicEndpoint
import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Tactic

/-!
# Second differences and the full low translated limit

The triangular limit now includes both endpoints. Absolute values
keep track of the atom at zero even for a hat crossing the origin.
The elementary wave calculation uses the argument of FZDyadicInterior.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open ActualZeroCollisionCertificate OrdinateCollisionCertificate DyadicAnchoredSinePairs

private theorem sinc_wave (a v : ℝ) :
    a^2 * sincSquared a v * v^2 = 2 * (1 - Real.cos (a*v)) := by
  rw [show a*v = 2*(a*v/2) by ring,Real.cos_two_mul,
    show Real.cos (a*v/2)^2 = 1 - Real.sin (a*v/2)^2 by
      linarith only [Real.sin_sq_add_cos_sq (a*v/2)]]
  unfold sincSquared
  by_cases h : a*v/2 = 0
  · rw [h,Real.sin_zero]
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num)) with ha|hv
    · norm_num [ha]
    · norm_num [hv]
  have ha : a ≠ 0 := by intro he; simp [he] at h
  have hv : v ≠ 0 := by intro he; simp [he] at h
  rw [Real.sinc_of_ne_zero h]
  field_simp
  ring

private theorem abs_wave (a v : ℝ) :
    |a|^2 * sincSquared |a| v * v^2 = 2 * (1 - Real.cos (a*v)) := by
  rw [sinc_wave]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_mul,Real.cos_neg]

private theorem second_wave (c r v : ℝ) :
    2*r^2*(Real.cos (v*c)*sincSquared r v) =
      |c+r|^2*sincSquared |c+r| v - 2*(|c|^2*sincSquared |c| v) +
      |c-r|^2*sincSquared |c-r| v := by
  by_cases h : v = 0
  · simp only [h,sincSquared_zero,sq_abs,zero_mul,Real.cos_zero]
    ring
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [show 2*r^2*(Real.cos (v*c)*sincSquared r v)*v^2 =
        2*Real.cos (c*v)*(r^2*sincSquared r v*v^2) by ring,
    add_mul,sub_mul,mul_assoc (2 : ℝ) (|c|^2*sincSquared |c| v),
    abs_wave,abs_wave,abs_wave,sinc_wave,add_mul c r,sub_mul c r,Real.cos_add,Real.cos_sub]
  ring

theorem shifted_second (T r c : ℝ) :
    2*r^2*shiftedPairs T r c =
      tentPower T |c+r| - 2*tentPower T |c| + tentPower T |c-r| := by
  unfold shiftedPairs tentPower fejerPairs pairMean
  simp only [← mul_div_assoc,← add_div,← sub_div,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact second_wave c r _

def lowModel (x : ℝ) := |x| + |x|^3/3

def shiftModel (r c : ℝ) :=
  (lowModel (c+r) - 2*lowModel c + lowModel (c-r))/(2*r^2)

theorem shifted_limit (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hc : |c| + r ≤ 1) :
    Tendsto (fun T => shiftedPairs T r c) atTop (𝓝 (shiftModel r c)) := by
  have h (x : ℝ) (hx : |x| ≤ 1) :
      Tendsto (fun T => tentPower T |x|) atTop (𝓝 (lowModel x)) :=
    tent_limit_closed hRH (abs_nonneg _) hx
  have h₁ := h (c+r) ((abs_add_le _ _).trans (by rwa [abs_of_pos hr]))
  have h₂ := h c (by linarith)
  have h₃ := h (c-r) (by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rwa [abs_neg,abs_of_pos hr]))
  have he : (fun T => shiftedPairs T r c) =
      (fun T => (tentPower T |c+r| - 2*tentPower T |c| + tentPower T |c-r|)/(2*r^2)) := by
    funext T
    rw [← shifted_second,mul_div_cancel_left₀ _ (by positivity)]
  rw [he]
  exact ((h₁.sub (h₂.const_mul 2)).add h₃).div_const _

theorem shiftModel_ramp {r c : ℝ} (hr : 0 < r) (hl : r ≤ c) : shiftModel r c = c := by
  have hc := hr.trans_le hl
  unfold shiftModel lowModel
  rw [abs_of_pos (add_pos hc hr),abs_of_pos hc,abs_of_nonneg (sub_nonneg.mpr hl)]
  field_simp
  ring

theorem shifted_ramp (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hl : r ≤ c) (hu : c + r ≤ 1) :
    Tendsto (fun T => shiftedPairs T r c) atTop (𝓝 c) := by
  have hc := hr.trans_le hl
  have h := shifted_limit hRH hr (c:=c) (by rwa [abs_of_pos hc])
  have he := shiftModel_ramp hr hl
  rwa [he] at h

theorem shifted_center (hRH : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    Tendsto (fun T => shiftedPairs T r 0) atTop (𝓝 (1/r+r/3)) := by
  have h := shifted_limit hRH hr (c:=0) (by simpa using hu)
  have he : shiftModel r 0 = 1/r+r/3 := by
    unfold shiftModel lowModel
    rw [zero_add,zero_sub,abs_neg,abs_of_pos hr,abs_zero]
    field_simp
    ring
  rwa [he] at h

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_second

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_ramp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_ramp

end RiemannResearch.Analysis.AnnularPairs
