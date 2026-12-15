import RiemannResearch.Analysis.MicroscopicAdjacentProfile
import RiemannResearch.Analysis.MicroscopicRankWindows
import RiemannResearch.Analysis.MicroscopicRankDilation
import RiemannResearch.Analysis.MicroscopicExponentialRanks
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# Cross pairs at a common boundary

Use twice the count of cross pairs, so both orientations occur.
Each equal-height term is identically zero before any averaging.
Truncation is by chronological rank, with no deletion of tied labels.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open MontgomeryPositiveGap MicroscopicRankCover ActualZeroOrdinate ActualZeroWindowVariance

def crossWeight (h x y : ℝ) :=
  max (2*h - |x-y|) 0 - 2 * max (h - |x-y|) 0

theorem crossWeight_self {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : crossWeight h x x = 0 := by
  simp [crossWeight,max_eq_left hh,max_eq_left (show 0 ≤ 2*h by positivity)]

theorem crossWeight_bounds {h : ℝ} (hh : 0 ≤ h) (x y : ℝ) :
    0 ≤ crossWeight h x y ∧ crossWeight h x y ≤ pairWeight h x y := by
  unfold crossWeight pairWeight
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (x-y)]

def crossWindow (n J : ℕ) (x : ℕ → ℝ) (h t : ℝ) :=
  let a := population n x h t
  let b := population n x h (t+h)
  retained J (a+b) - (retained J a + retained J b)

theorem crossWindow_integral {x : ℕ → ℝ} (hx : Monotone x) (n J : ℕ)
    {h : ℝ} (hh : 0 ≤ h) :
    Integrable (crossWindow n J x h) ∧
    (∫ t : ℝ, crossWindow n J x h t) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j ≤ i+J ∧ i ≤ j+J then
        crossWeight h (x i) (x j) else 0 := by
  have hi := retained_integrable hx n J h
  have hj : Integrable (fun t => retained J (population n x h (t+h))) := hi.comp_add_right h
  have hk := retained_integrable hx n J (2*h)
  have hab : Integrable (fun t => retained J (population n x h t) +
      retained J (population n x h (t+h))) := hi.add hj
  have hform (t : ℝ) : crossWindow n J x h t = retained J (population n x (2*h) t) -
      (retained J (population n x h t) + retained J (population n x h (t+h))) := by
    rw [population_double n x hh]
    rfl
  rw [show crossWindow n J x h = _ from funext hform]
  refine ⟨hk.sub hab,?_⟩
  rw [integral_sub hk hab, integral_add hi hj,
    integral_add_right_eq_self (fun t => retained J (population n x h t)) h, ← two_mul,
    retained_integral hx, retained_integral hx]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold crossWeight
  split <;> ring

def crossRank (T r : ℝ) (J : ℕ) :=
  (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
    if j ≤ i+J ∧ i ≤ j+J then
      crossWeight (r / (Real.log T / (2*Real.pi))) (cutoffOrdinate T i) (cutoffOrdinate T j)
    else 0) / T

def crossAll (T r : ℝ) := unfoldedWindowEnergy T (2*r) - 2*unfoldedWindowEnergy T r

def crossModel (r : ℝ) := sineWindowEnergy (2*r) - 2*sineWindowEnergy r

theorem crossRank_integral {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) (J : ℕ) :
    crossRank T r J =
    (∫ t : ℝ, crossWindow (Ncount 0 T) J (cutoffOrdinate T)
      (r / (Real.log T / (2*Real.pi))) t) / T := by
  have hh := div_nonneg hr (div_nonneg (Real.log_pos ht).le (show 0 ≤ 2*Real.pi by positivity))
  rw [(crossWindow_integral (cutoffOrdinate_monotone T) (Ncount 0 T) J hh).2]
  rfl

theorem crossRank_upper {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) (J : ℕ) :
    crossRank T r J ≤ crossCap J * unfoldedWindowMean T r := by
  let h := r / (Real.log T / (2*Real.pi))
  let x := cutoffOrdinate T
  let n := Ncount 0 T
  have hh : 0 ≤ h := div_nonneg hr (div_nonneg (Real.log_pos ht).le (by positivity))
  have ha := (crossWindow_integral (cutoffOrdinate_monotone T) n J hh).1
  have hb := (population_integrable n x (2*h)).const_mul (crossCap J / 2)
  rw [crossRank_integral ht hr]
  calc
    _ ≤ (∫ t : ℝ, crossCap J / 2 * (population n x (2*h) t:ℝ)) / T := by
      refine div_le_div_of_nonneg_right (integral_mono ha hb ?_) (by linarith)
      intro t
      change crossWindow n J x h t ≤ crossCap J / 2 * (population n x (2*h) t:ℝ)
      rw [population_double n x hh]
      exact cross_profile_bound J _ _
    _ = _ := by
      rw [integral_const_mul,population_integral n x (show 0 ≤ 2*h by positivity)]
      unfold unfoldedWindowMean n h
      ring

theorem crossAll_sorted (T r : ℝ) :
    crossAll T r =
    (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
      crossWeight (r / (Real.log T / (2*Real.pi))) (cutoffOrdinate T i) (cutoffOrdinate T j)) /
      T := by
  let w := crossWeight (r / (Real.log T / (2*Real.pi)))
  have hs :
      (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
        w (cutoffOrdinate T i) (cutoffOrdinate T j)) =
      (∑ i : Copies T, ∑ j : Copies T, w i.1.1.im j.1.1.im) := by
    calc
      _ = ∑ i ∈ Finset.range (Ncount 0 T), ∑ d : Copies T,
            w (cutoffOrdinate T i) (copyOrdinate T d) :=
        Finset.sum_congr rfl fun i _ => cutoffOrdinate_sum T (w (cutoffOrdinate T i))
      _ = _ := cutoffOrdinate_sum T (fun x => ∑ d : Copies T, w x (copyOrdinate T d))
  rw [hs]
  unfold crossAll unfoldedWindowEnergy actualPhysicalTriangleEnergy w crossWeight
  rw [← mul_div_assoc (2:ℝ) _ T, ← sub_div]
  simp only [mul_div_assoc 2 r, Finset.mul_sum, Finset.sum_sub_distrib]

theorem crossRank_omission {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) (J : ℕ) :
    0 ≤ crossAll T r - crossRank T r J ∧
    crossAll T r - crossRank T r J ≤ observedDilation T r - rankDilation T r J := by
  have hh := div_nonneg hr (div_nonneg (Real.log_pos ht).le (show 0 ≤ 2*Real.pi by positivity))
  have ht0 := zero_lt_one.trans ht
  rw [crossAll_sorted, observed_sorted, crossRank, rankDilation, sub_sub_sub_cancel_right,
    ← sub_div, ← sub_div]
  simp only [← Finset.sum_sub_distrib]
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) ht0.le
    split
    · exact sub_nonneg.mpr le_rfl
    · rw [sub_zero]; exact (crossWeight_bounds hh _ _).1
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => ?_) ht0.le
    split
    · simp
    · simp only [sub_zero]; exact (crossWeight_bounds hh _ _).2

theorem crossRank_exponential :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℝ, 0 < Q → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop,
      ∀ r : ℝ, 0 ≤ r → r ≤ Q → ∀ J : ℕ,
        0 ≤ crossAll T r - crossRank T r J ∧
        crossAll T r - crossRank T r J ≤ A*r*Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := dilation_rank_tail_exponential
  refine ⟨c,hc,?_⟩
  intro Q hQ
  obtain ⟨A,hA,ha⟩ := h Q hQ
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_gt_atTop (1:ℝ)] with T hu ht
  intro r hr hq J
  exact ⟨(crossRank_omission ht hr J).1,(crossRank_omission ht hr J).2.trans (hu r hr hq J).2⟩

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.crossRank_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossRank_upper
/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.crossRank_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossRank_exponential

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
