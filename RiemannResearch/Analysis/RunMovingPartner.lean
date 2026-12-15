import RiemannResearch.Analysis.RunLogTail
import RiemannResearch.Analysis.RunLogTailExcess
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunCubeTest
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSmallValues
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump rates at moving pairs of positions

The second index can vary with the first. A quadratic choice gives
a fixed test without any independent search for small common divisors.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

/-- The second position can be chosen adaptively and need not stay at
a bounded distance. The common-divisor ceiling is fixed. -/
def movingPartner (f : ℕ → ℕ) (B : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ r : ℕ in atTop,
    r < f r ∧ (∀ d : ℕ, d ∣ 2 * r + 1 → d ∣ 2 * f r + 1 → d ≤ B) ∧
      oddLog (f r) ≤ c * r

theorem movingPartner.excess {f : ℕ → ℕ} {B : ℕ} (hf : movingPartner f B)
    {P : ℕ → Prop} (h : ∃ᶠ r : ℕ in atTop, P r ∧ P (f r)) :
    logTailExcess P B := by
  apply logTailExcess_iff_pairs.mpr
  intro c hc
  apply (h.and_eventually (hf c hc)).mono
  rintro r ⟨⟨hr, hs⟩, hlt, hd, hl⟩
  exact ⟨hr, f r, hlt, hs, hd, hl⟩

/-- The identity 2(2r²+1) + (2r+1) = 2r(2r+1) + 3 keeps the
common divisor bounded even though the separation is quadratic. -/
theorem square_movingPartner : movingPartner (fun r => r ^ 2) 3 := by
  intro c hc
  filter_upwards [eventually_gt_atTop 1, odd_index_le_exp (show 0 < c / 2 by positivity)]
    with r hr he
  change r < r ^ 2 ∧ (∀ d : ℕ, d ∣ 2 * r + 1 → d ∣ 2 * r ^ 2 + 1 → d ≤ 3) ∧
    oddLog (r ^ 2) ≤ c * r
  refine ⟨by simpa only [pow_two, mul_one] using Nat.mul_lt_mul_of_pos_left hr (Nat.zero_lt_of_lt hr), ?_, ?_⟩
  · intro d h1 h2
    have ha : d ∣ 2 * (2 * r ^ 2 + 1) + (2 * r + 1) :=
      dvd_add (dvd_mul_of_dvd_right h2 2) h1
    rw [show 2 * (2 * r ^ 2 + 1) + (2 * r + 1) =
        2 * r * (2 * r + 1) + 3 by ring] at ha
    have hb : d ∣ 2 * r * (2 * r + 1) := dvd_mul_of_dvd_right h1 _
    have ht := Nat.dvd_sub ha hb
    rw [Nat.add_sub_cancel_left] at ht
    exact Nat.le_of_dvd (by decide : 0 < 3) ht
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    push_cast
    rw [show c * (r : ℝ) = c / 2 * r + c / 2 * r by ring, Real.exp_add]
    have hs := mul_le_mul he he (by positivity) (Real.exp_pos _).le
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

theorem movingPartner.jump_limit {f : ℕ → ℕ} {B : ℕ} (hf : movingPartner f B)
    {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j) (k : ℕ) :
    Tendsto (fun r => max (jumpLog (runIndex (testValuation j k) r))
      (jumpLog (runIndex (testValuation j k) (f r)))) atTop (𝓝 (slopeRate j)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h₀ : 0 ≤ b
    · by_contra h
      let P := fun r => jumpLog (runIndex (testValuation j k) r) ≤ b
      have he : ∃ᶠ r : ℕ in atTop, P r ∧ P (f r) := by
        intro hh
        apply h
        filter_upwards [hh] with r hr
        exact lt_of_not_ge fun hle => hr (max_le_iff.mp hle)
      apply hb.not_ge
      apply (logTailExcess_rate_iff hj hn k h₀).mp
      intro u hu
      refine ⟨B, hf.excess ?_⟩
      exact he.mono fun r hh => ⟨le_trans hh.1 hu.le, le_trans hh.2 hu.le⟩
    · exact Eventually.of_forall fun r =>
        (lt_of_not_ge h₀).trans_le ((jumpLog_nonneg _).trans (le_max_left _ _))
  · intro b hb
    obtain ⟨hv, hs⟩ := testValuation_spec hj k
    obtain ⟨A, hA⟩ := eventually_atTop.mp (jumpLog_upper hv hs hb)
    filter_upwards [eventually_ge_atTop A, hf 1 one_pos] with r hr he
    exact max_lt (hA r hr) (hA (f r) (hr.trans he.1.le))

/-- A fixed progression and a fixed quadratic pairing suffice. -/
def squarePairPass (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ᶠ r : ℕ in atTop,
    jumpLog (runIndex (testValuation j 0) r) ≤ 0 ∧
    jumpLog (runIndex (testValuation j 0) (r ^ 2)) ≤ 0

theorem squarePairMass_iff_RH :
    (∀ C : ℝ, ∃ J, C < slopeMass squarePairPass (1 / 2) J) ↔ RiemannHypothesis := by
  classical
  constructor
  · intro h
    apply unitLogTailMass_iff_RH.mp
    intro C
    obtain ⟨J, hJ⟩ := h C
    refine ⟨J, hJ.trans_le ?_⟩
    unfold slopeMass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro j hj
    obtain ⟨hi, h4, hp⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hi, h4, 0, 3, square_movingPartner.excess hp⟩
  · intro h
    apply slopeMass_unbounded_of_eventually (by norm_num) le_rfl
    filter_upwards [eventually_ge_atTop 4] with j hj
    obtain ⟨hv, hs⟩ := testValuation_spec hj 0
    obtain ⟨A, hA⟩ := eventually_atTop.mp (unit_jump_eventually_of_RH h hj hv hs)
    refine ⟨hj, Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop A, square_movingPartner 1 one_pos] with r hr he
    exact ⟨hA r hr, hA _ (hr.trans he.1.le)⟩

#print axioms square_movingPartner
#print axioms movingPartner.jump_limit
#print axioms squarePairMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
