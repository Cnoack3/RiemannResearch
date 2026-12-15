import RiemannResearch.Analysis.MicroscopicRankWindows
import RiemannResearch.Analysis.MicroscopicRankDilation
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# How much of the rank bound is saved by adjacent window populations?

The integrated loss consists of two nonnegative parts, one from each
population tested against its linear majorant and the other from the
midpoint inequality. No restriction on ties or the positions of the
endpoints of the zero list is needed.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicRankCover

def singleLoss (J : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  c*k - (retained J (k+k) - 3/2*retained J k)

def pairedLoss (J : ℕ) (c : ℝ) (a b : ℕ) : ℝ :=
  c/2 * (a+b:ℕ) - (retained J (a+b) - 3/4*(retained J a + retained J b))

theorem pairedLoss_split (J : ℕ) (c : ℝ) (a b : ℕ) :
    pairedLoss J c a b = (singleLoss J c a + singleLoss J c b)/2 +
      (retained J (a+a) + retained J (b+b) - 2*retained J (a+b))/2 := by
  unfold pairedLoss singleLoss
  push_cast
  ring

theorem pairedLoss_nonneg {J : ℕ} {c : ℝ} (hc : ProfileCap J c) (a b : ℕ) :
    0 ≤ pairedLoss J c a b :=
  sub_nonneg.mpr (adjacent_profile_bound hc a b)

theorem pairedLoss_integral {x : ℕ → ℝ} (hx : Monotone x) (n J : ℕ) (c : ℝ)
    {h : ℝ} (hh : 0 ≤ h) :
    (∫ t : ℝ, pairedLoss J c (population n x h t) (population n x h (t+h))) =
      c*(n:ℝ)*h - ((∫ t : ℝ, retained J (population n x (2*h) t)) -
        3/2 * ∫ t : ℝ, retained J (population n x h t)) := by
  have hi := retained_integrable hx n J h
  have hj : Integrable (fun t => retained J (population n x h (t+h))) := hi.comp_add_right h
  have hk := retained_integrable hx n J (2*h)
  have hl := population_integrable n x (2*h)
  have hab : Integrable (fun t => 3/4 * (retained J (population n x h t) +
      retained J (population n x h (t+h)))) := (hi.add hj).const_mul _
  have hd : Integrable (fun t => retained J (population n x (2*h) t) -
      3/4 * (retained J (population n x h t) + retained J (population n x h (t+h)))) :=
    hk.sub hab
  simp_rw [pairedLoss, ← population_double n x hh]
  rw [integral_sub (hl.const_mul (c/2)) hd,
    integral_sub hk hab, integral_const_mul, integral_const_mul,
    integral_add hi hj, integral_add_right_eq_self (fun t => retained J (population n x h t)) h,
    population_integral n x (show 0 ≤ 2*h by positivity)]
  ring

end RiemannResearch.Analysis.MicroscopicRankCover

namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap MicroscopicRankCover

def rankReserve (T r : ℝ) (J : ℕ) (c : ℝ) : ℝ :=
  let h := r / (Real.log T / (2*Real.pi))
  let k := population (Ncount 0 T) (cutoffOrdinate T) h
  (∫ t : ℝ, pairedLoss J c (k t) (k (t+h))) / T

theorem rankReserve_nonneg {T : ℝ} (ht : 0 ≤ T) (r : ℝ) {J : ℕ} {c : ℝ}
    (hc : ProfileCap J c) : 0 ≤ rankReserve T r J c :=
  div_nonneg (integral_nonneg fun _ => pairedLoss_nonneg hc _ _) ht

theorem rankDilation_add_reserve {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) (J : ℕ) (c : ℝ) :
    rankDilation T r J + rankReserve T r J c =
      c * unfoldedWindowMean T r - sineDilation r := by
  let h := r / (Real.log T / (2*Real.pi))
  have hh : 0 ≤ h := div_nonneg hr (div_nonneg (Real.log_pos ht).le (by positivity))
  have hv := pairedLoss_integral (cutoffOrdinate_monotone T) (Ncount 0 T) J c hh
  rw [retained_integral (cutoffOrdinate_monotone T),
    retained_integral (cutoffOrdinate_monotone T)] at hv
  have hw (x : ℕ → ℝ) (i j : ℕ) :
      (if j ≤ i+J ∧ i ≤ j+J then max (2*h-|x i-x j|) 0 else 0) -
      3/2 * (if j ≤ i+J ∧ i ≤ j+J then max (h-|x i-x j|) 0 else 0) =
      (if j ≤ i+J ∧ i ≤ j+J then pairWeight h (x i) (x j) else 0) := by
    unfold pairWeight
    split <;> ring
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, hw] at hv
  unfold rankReserve rankDilation unfoldedWindowMean
  dsimp only
  unfold h at hv
  rw [hv]
  ring

theorem rankDilation_le_profile {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r)
    {J : ℕ} {c : ℝ} (hc : ProfileCap J c) :
    rankDilation T r J ≤ c * unfoldedWindowMean T r - sineDilation r := by
  rw [← rankDilation_add_reserve ht hr]
  exact le_add_of_nonneg_right (rankReserve_nonneg (by linarith) r hc)

theorem fixedRankUpper_of_profile {r : ℝ} (hr : 0 < r) {J : ℕ} {c : ℝ}
    (hc : ProfileCap J c) (hmodel : c * r ≤ sineDilation r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, rankDilation T r J ≤ ε := by
  have h := ((unfoldedWindowMean_tendsto r).const_mul c).sub_const (sineDilation r)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    h.eventually_le_const (by linarith : c*r-sineDilation r < ε)]
    with T ht hb
  exact (rankDilation_le_profile ht hr.le hc).trans hb

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.rankDilation_add_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rankDilation_add_reserve
/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.fixedRankUpper_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRankUpper_of_profile

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
