import RiemannResearch.Analysis.FixedRankContour
import RiemannResearch.Analysis.SignedCoverageRanks
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
import RiemannResearch.Analysis.PrimeMellinSlidingEnergy
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Dyadic parity tests for occupation of a zero window

Use the parity of the number of occurrences in each of the subwindows of a
dyadic partition. A positive test witnesses occupation. Its only possible
misses are nonempty windows with even population in every cell. Reflection
makes the tests depend only on the parity of the critical-line prefix counts.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FixedRankContour
open ActualZeroOrdinate ZeroOrdinate SignedCoverageRanks SignedOccurrenceSlidingDetector
open PrimeMellinSlidingEnergy MontgomeryPositiveGap

/-- The physical count with both clipping boundaries retained. -/
def population (T h t : ℝ) := count 1 T (2 * T) h t

theorem population_nat {T : ℝ} (ht : 0 ≤ T) (h t : ℝ) :
    ∃ n : ℕ, population T h t = (n : ℝ) := by
  let a := max t T
  let b := max a (min (t+h) (2 * T))
  refine ⟨Ncount 0 b - Ncount 0 a, ?_⟩
  rw [population, count_eq_clipped_counts zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty ht,
    Nat.cast_sub (Ncount_mono le_rfl (show a ≤ b from le_max_left _ _))]

theorem population_split (T t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    population T h t = population T (h / 2) t + population T (h / 2) (t+h / 2) := by
  simp only [population, count, slidingJump_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> first | exact (add_zero _).symm | exact (zero_add _).symm | (exfalso; grind)

def criticalPrefix (u : ℝ) : ℕ :=
  ∑ ρ ∈ cutoff u, if ρ.re = 1/2 then zeroMult ρ else 0

theorem prefix_split (u : ℝ) :
    Ncount 0 u = criticalPrefix u +
      2 * ∑ ρ ∈ cutoff u, if 1/2 < ρ.re then zeroMult ρ else 0 := by
  classical
  let f (ρ : ℂ) := if 1/2 < ρ.re then zeroMult ρ else 0
  have h : (∑ ρ ∈ cutoff u, f (reflect ρ)) = ∑ ρ ∈ cutoff u, f ρ := by
    apply Finset.sum_bij (fun ρ _ => reflect ρ)
    · exact fun _ hρ => reflect_mem hρ
    · intro a ha b hb hab
      simpa only [reflect_reflect] using congrArg reflect hab
    · intro ρ hρ
      exact ⟨reflect ρ, reflect_mem hρ, reflect_reflect ρ⟩
    · intro ρ _
      rfl
  change Ncount 0 u = criticalPrefix u + 2 * ∑ ρ ∈ cutoff u, f ρ
  rw [count_eq_sum, criticalPrefix, two_mul, ← h]
  conv_rhs => rhs; rhs; rw [h]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  simp only [f, reflect_re, zetaSeam.mult_reflect ρ (mem_cutoff.mp hρ).1]
  rcases lt_trichotomy ρ.re (1/2) with hl|he|hr
  · rw [if_neg hl.ne, if_pos (by linarith : 1/2 < 1 - ρ.re), if_neg (not_lt.mpr hl.le)]
    simp
  · rw [if_pos he, if_neg (by linarith : ¬ 1/2 < 1 - ρ.re), if_neg (not_lt.mpr he.le)]
    simp
  · rw [if_neg hr.ne', if_neg (by linarith : ¬ 1/2 < 1 - ρ.re), if_pos hr]
    simp

/-- Half the defect of the cosine at frequency π. -/
def parityPulse (x : ℝ) : ℝ := (1 - Real.cos (x * Real.pi)) / 2

def criticalSign (u : ℝ) := (-1 : ℝ) ^ criticalPrefix u

theorem parityPulse_eq_sign {T : ℝ} (ht : 0 ≤ T) (h t : ℝ) :
    let a := max t T
    let b := max a (min (t+h) (2 * T))
    parityPulse (population T h t) = (1 - criticalSign b * criticalSign a) / 2 := by
  have hs (u : ℝ) : Real.cos ((Ncount 0 u : ℝ) * Real.pi) = criticalSign u := by
    rw [Real.cos_nat_mul_pi, prefix_split, pow_add, pow_mul]
    norm_num [criticalSign]
  unfold parityPulse population
  rw [count_eq_clipped_counts zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty ht]
  simp only [sub_mul, Real.cos_sub, Real.sin_nat_mul_pi, hs, zero_mul, add_zero]

/-- Each refinement requires a sign difference in at least one subwindow. -/
def grid : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, T, h, t => parityPulse (population T h t)
  | n+1, T, h, t => max (grid n T (h / 2) t) (grid n T (h / 2) (t+h / 2))

def hit (T h t : ℝ) : ℝ := if 0 < population T h t then 1 else 0

private theorem grid_zero_or_one (n : ℕ) {T : ℝ} (ht : 0 ≤ T) (h t : ℝ) :
    grid n T h t = 0 ∨ grid n T h t = 1 := by
  induction n generalizing h t with
  | zero =>
    obtain ⟨k,hk⟩ := population_nat ht h t
    rw [grid, hk, parityPulse, Real.cos_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ k with e | e <;> norm_num [e]
  | succ n ih =>
    rw [grid]
    rcases ih (h / 2) t with e | e <;> rcases ih (h / 2) (t+h / 2) with f | f <;> norm_num [e,f]

private theorem hit_split {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) (t : ℝ) :
    hit T h t = max (hit T (h / 2) t) (hit T (h / 2) (t+h / 2)) := by
  obtain ⟨a,ha⟩ := population_nat ht (h / 2) t
  obtain ⟨b,hb⟩ := population_nat ht (h / 2) (t+h / 2)
  simp only [hit, population_split T t hh, ha, hb]
  have h₁ : (0 : ℝ) ≤ a := by positivity
  have h₂ : (0 : ℝ) ≤ b := by positivity
  split_ifs <;> first | (solve | norm_num) | (exfalso; linarith)

theorem grid_bounds (n : ℕ) {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) (t : ℝ) :
    0 ≤ grid n T h t ∧ grid n T h t ≤ hit T h t := by
  induction n generalizing h t with
  | zero =>
    rcases grid_zero_or_one 0 ht h t with hz|ho
    · rw [hz,hit]
      split <;> norm_num
    · obtain ⟨m,hm⟩ := population_nat ht h t
      have hpos : 0 < population T h t := by
        cases m with
        | zero => norm_num [grid,hm,parityPulse] at ho
        | succ m => rw [hm]; positivity
      rw [ho, hit, if_pos hpos]
      norm_num
  | succ n ih =>
    rw [grid, hit_split ht hh]
    have ha := ih (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2)) t
    have hb := ih (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2)) (t+h / 2)
    exact ⟨ha.1.trans (le_max_left _ _), max_le_max ha.2 hb.2⟩

theorem integrable_population (T h : ℝ) : Integrable (population T h) :=
  slidingJump_integrable _ _ _

theorem hit_bounds {T : ℝ} (ht : 0 ≤ T) (h t : ℝ) :
    0 ≤ hit T h t ∧ hit T h t ≤ population T h t := by
  obtain ⟨n,hn⟩ := population_nat ht h t
  cases n with
  | zero => simp [hit, hn]
  | succ n =>
    have hp : 1 ≤ population T h t := by rw [hn]; exact_mod_cast Nat.succ_pos n
    rw [hit, if_pos (zero_lt_one.trans_le hp)]
    exact ⟨zero_le_one, hp⟩

theorem integrable_hit {T : ℝ} (ht : 0 ≤ T) (h : ℝ) : Integrable (hit T h) := by
  have hm : AEStronglyMeasurable (hit T h) volume := by
    have he : hit T h = (fun x : ℝ => min x 1) ∘ population T h := by
      funext t
      obtain ⟨m,hm⟩ := population_nat ht h t
      cases m with
      | zero => simp [hit, hm]
      | succ m =>
        have hp : 1 ≤ population T h t := by rw [hm]; exact_mod_cast Nat.succ_pos m
        rw [Function.comp_apply, hit, if_pos (zero_lt_one.trans_le hp), min_eq_right hp]
    rw [he]
    exact (show Continuous (fun x : ℝ => min x 1) by fun_prop).comp_aestronglyMeasurable
      (integrable_population T h).aestronglyMeasurable
  apply (integrable_population T h).mono' hm
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (hit_bounds ht h t).1]
  exact (hit_bounds ht h t).2

private theorem integrable_grid (n : ℕ) {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    Integrable (grid n T h) := by
  induction n generalizing h with
  | zero =>
    have hc : Continuous parityPulse := by unfold parityPulse; fun_prop
    apply (integrable_hit ht h).mono'
      (hc.comp_aestronglyMeasurable (integrable_population T h).aestronglyMeasurable)
    apply ae_of_all
    intro t
    change ‖grid 0 T h t‖ ≤ hit T h t
    rw [Real.norm_eq_abs, abs_of_nonneg (grid_bounds 0 ht hh t).1]
    exact (grid_bounds 0 ht hh t).2
  | succ n ih =>
    have hi := ih (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2))
    exact hi.sup (hi.comp_add_right (h / 2))

private theorem initial_miss {T : ℝ} (ht : 0 ≤ T) (h t : ℝ) :
    hit T h t - grid 0 T h t ≤ max (population T h t - 1) 0 := by
  obtain ⟨m,hm⟩ := population_nat ht h t
  rcases m with _ | m
  · norm_num [hit, grid, hm, parityPulse]
  rcases m with _ | m
  · norm_num [hit, grid, hm, parityPulse]
  · have h₁ : 2 ≤ population T h t := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h₂ : hit T h t ≤ 1 := by unfold hit; split <;> norm_num
    have hz : 0 ≤ grid 0 T h t := by
      rcases grid_zero_or_one 0 ht h t with e|e <;> norm_num [e]
    linarith [le_max_left (population T h t - 1) 0]

/-- Unfolded measure of starts where at least one of the 2^n cells has odd count. -/
def parityMass (T q : ℝ) (n : ℕ) : ℝ :=
  unfoldingScale T * (∫ t, grid n T (q / unfoldingScale T) t) / (Ncount T (2 * T) : ℝ)

def occupiedMass (T q : ℝ) : ℝ := potential 1 T 0 q - potential 1 T 1 q

theorem occupiedMass_eq {T : ℝ} (ht : 0 ≤ T) (q : ℝ) :
    occupiedMass T q =
      unfoldingScale T * (∫ t, hit T (q / unfoldingScale T) t) / (Ncount T (2 * T) : ℝ) := by
  have e := layer_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty ht 0 q
  rw [Nat.cast_zero, Nat.zero_add] at e
  exact e

private theorem miss_le (n : ℕ) {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    (∫ t, hit T h t) - (∫ t, grid n T h t) ≤
      (2 : ℝ)^n * ∫ t, max (population T (h / 2^n) t - 1) 0 := by
  induction n generalizing h with
  | zero =>
    have he : Integrable (fun t => max (population T h t - 1) 0) := by
      have hrew : (fun t => max (population T h t - 1) 0) = population T h - hit T h := by
        funext t
        obtain ⟨m,hm⟩ := population_nat ht h t
        cases m with
        | zero => simp [hit, hm]
        | succ m =>
          have hp : 1 ≤ population T h t := by rw [hm]; exact_mod_cast Nat.succ_pos m
          rw [Pi.sub_apply, hit, if_pos (zero_lt_one.trans_le hp), max_eq_left (sub_nonneg.mpr hp)]
      rw [hrew]
      exact (integrable_population T h).sub (integrable_hit ht h)
    rw [pow_zero, div_one, one_mul, ← integral_sub (integrable_hit ht h) (integrable_grid _ ht hh)]
    exact integral_mono ((integrable_hit ht h).sub (integrable_grid _ ht hh)) he (initial_miss ht h)
  | succ n ih =>
    have hi := integrable_hit ht (h / 2)
    have hj := integrable_grid n ht (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2))
    let f (t : ℝ) := hit T (h / 2) t - grid n T (h / 2) t
    have hf : Integrable f := hi.sub hj
    have hl (t : ℝ) : hit T h t - grid (n+1) T h t ≤ f t + f (t+h / 2) := by
      rw [hit_split ht hh, grid]
      unfold f
      have e := (grid_bounds n ht (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2)) t).2
      have g := (grid_bounds n ht (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2)) (t+h / 2)).2
      have a := le_max_left (grid n T (h / 2) t) (grid n T (h / 2) (t+h / 2))
      have b := le_max_right (grid n T (h / 2) t) (grid n T (h / 2) (t+h / 2))
      rcases le_total (hit T (h / 2) t) (hit T (h / 2) (t+h / 2)) with l|l
      · rw [max_eq_right l]; linarith
      · rw [max_eq_left l]; linarith
    rw [← integral_sub (integrable_hit ht h) (integrable_grid _ ht hh)]
    refine (integral_mono ((integrable_hit ht h).sub (integrable_grid _ ht hh))
      (hf.add (hf.comp_add_right (h / 2))) hl).trans ?_
    change (∫ t, f t + f (t+h / 2)) ≤ _
    rw [integral_add hf (hf.comp_add_right (h / 2)), integral_add_right_eq_self f (h / 2)]
    have hsub : (∫ t, f t) = (∫ t, hit T (h / 2) t) - (∫ t, grid n T (h / 2) t) :=
      integral_sub hi hj
    rw [hsub, pow_succ', ← div_div]
    linarith only [ih (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2))]

/-- Finite, unconditional error estimate. An even, nonempty cell costs
at least one unit of its own strike-one stop-loss. -/
theorem parity_sandwich {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) (n : ℕ) :
    parityMass T q n ≤ occupiedMass T q ∧
    occupiedMass T q - parityMass T q n ≤ (2 : ℝ)^n * potential 1 T 1 (q / 2 ^ n) := by
  have ht0 := (zero_lt_one.trans ht).le
  have hs := DyadicAnchoredSinePairs.scale_pos ht
  have hh := div_nonneg hq hs.le
  rw [occupiedMass_eq ht0, parityMass]
  constructor
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (integral_mono (integrable_grid n ht0 hh) (integrable_hit ht0 _)
        (fun t => (grid_bounds n ht0 hh t).2)) hs.le) (Nat.cast_nonneg _)
  · rw [← sub_div, ← mul_sub, potential, ← mul_div_assoc, mul_left_comm,
      Nat.cast_one, div_right_comm q ((2 : ℝ)^n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (miss_le n ht0 hh) hs.le) (Nat.cast_nonneg _)

/-- info: 'RiemannResearch.Analysis.FixedRankContour.parityPulse_eq_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parityPulse_eq_sign

/-- info: 'RiemannResearch.Analysis.FixedRankContour.parity_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parity_sandwich

end RiemannResearch.Analysis.FixedRankContour
