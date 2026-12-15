import RiemannResearch.Analysis.RunLogTail
import RiemannResearch.Analysis.RunWindowDivisor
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Recovering the jump rate from the excess over one observation

Subtract the largest possible single reciprocal-log contribution at N.
The rest is compared with C/N. The selected positions can reach arbitrarily
far, and their number, locations and separations can change with N.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

def logTailExcess (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, oddSeparated B S ∧
    (∀ r ∈ S, N ≤ r ∧ P r) ∧
    1 / oddLog N + C / N < ∑ r ∈ S, 1 / oddLog r

/-- Arbitrary finite selections reduce exactly to pairs, with the same
divisor bound. The later position need only be subexponential along
the selected pairs. No recurrence on every window is required. -/
theorem logTailExcess_iff_pairs {P : ℕ → Prop} {B : ℕ} :
    logTailExcess P B ↔ ∀ c : ℝ, 0 < c → ∃ᶠ r : ℕ in atTop,
      P r ∧ ∃ s : ℕ, r < s ∧ P s ∧
        (∀ d : ℕ, d ∣ 2 * r + 1 → d ∣ 2 * s + 1 → d ≤ B) ∧ oddLog s ≤ c * r := by
  constructor
  · intro h c hc
    by_contra hn
    have hw : ∀ᶠ r : ℕ in atTop, P r → ∀ s : ℕ, r < s → P s →
        (∀ d : ℕ, d ∣ 2 * r + 1 → d ∣ 2 * s + 1 → d ≤ B) → c * r < oddLog s := by
      filter_upwards [not_frequently.mp hn] with r hr
      intro hpr s hlt hps hsep
      exact lt_of_not_ge fun hb => hr ⟨hpr, s, hlt, hps, hsep, hb⟩
    obtain ⟨N, ⟨S, hs, ht, hl⟩, hN⟩ :=
      ((h (2 / c) (by positivity)).and_eventually (logTail_of_spacing hc hw)).exists
    rw [div_div] at hl
    exact hl.not_ge (hN S hs ht)
  · intro h C hC
    let c := 1 / (2 * C)
    have hc : 0 < c := by unfold c; positivity
    apply ((h c hc).and_eventually (eventually_gt_atTop 0)).mono
    rintro r ⟨⟨hpr, s, hrs, hps, hsep, hs⟩, hr⟩
    refine ⟨{r, s}, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      have hi' : i = r := by omega
      have hj' : j = s := by omega
      subst i j
      exact hsep
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨le_rfl, hpr⟩
      · exact ⟨hrs.le, hps⟩
    · rw [Finset.sum_insert (by simpa using hrs.ne), Finset.sum_singleton]
      refine add_lt_add_of_le_of_lt le_rfl ?_
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < r) (oddLog_pos (hr.trans hrs))]
      have hm := mul_le_mul_of_nonneg_left hs hC.le
      have he : C * (c * (r : ℝ)) = (r : ℝ) / 2 := by
        unfold c
        field_simp
      rw [he] at hm
      linarith [show (0 : ℝ) < r by positivity]

theorem logTailExcess.windows {P : ℕ → Prop} {B : ℕ} (h : logTailExcess P B)
    {c : ℝ} (hc : 0 < c) : ∃ᶠ N : ℕ in atTop, ∀ d : ℕ,
      (∀ r : ℕ, inJumpWindow c N r → P r → d ∣ 2 * r + 1) → d ≤ B := by
  by_contra hn
  have hw : ∀ᶠ N : ℕ in atTop, ∃ d : ℕ, B < d ∧
      ∀ r : ℕ, inJumpWindow c N r → P r → d ∣ 2 * r + 1 := by
    filter_upwards [not_frequently.mp hn] with N he
    by_contra ht
    exact he fun d hd => le_of_not_gt fun hb => ht ⟨d, hb, hd⟩
  obtain ⟨N, ⟨S, hs, ht, hl⟩, hN⟩ :=
    ((h (2 / c) (by positivity)).and_eventually (logTail_of_divisor hc hw)).exists
  rw [div_div] at hl
  exact hl.not_ge (hN S hs ht)

theorem logTailExcess_of_eventually {P : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P n) :
    logTailExcess P 2 := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp h
  intro C hC
  let c := 1 / (3 * C)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨D, hD⟩ := eventually_atTop.mp (odd_index_le_exp hc)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop D, eventually_ge_atTop 1]
    with N hN hd hn
  refine ⟨{N, N + 1}, ?_, ?_, ?_⟩
  · intro r hr s hs hlt d h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
    have he : 2 * s + 1 - (2 * r + 1) = 2 := by omega
    exact Nat.le_of_dvd (by decide : 0 < 2) (by have hdv := Nat.dvd_sub h2 h1; rw [he] at hdv; exact hdv)
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    exact ⟨by omega, hA _ (by omega)⟩
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    refine add_lt_add_of_le_of_lt le_rfl ?_
    have h1 : oddLog (N + 1) ≤ c * ((N + 1 : ℕ) : ℝ) :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (hD _ (by omega))
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    have he : C * (c * ((N + 1 : ℕ) : ℝ)) = ((N : ℝ) + 1) / 3 := by
      unfold c
      push_cast
      field_simp
    rw [he] at h2
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < N) (oddLog_pos (Nat.succ_pos _))]
    linarith [show (1 : ℝ) ≤ N by exact_mod_cast hn]

theorem logTailExcess_rate_iff {j : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (∀ u : ℝ, b < u → ∃ B : ℕ,
      logTailExcess (fun r => jumpLog (runIndex (testValuation j k) r) ≤ u) B) ↔
      slopeRate j ≤ b := by
  constructor
  · intro h
    by_contra! ht
    obtain ⟨u, hu, hp⟩ := exists_between ht
    obtain ⟨B, hB⟩ := h u hu
    obtain ⟨c, hc, hd⟩ := subcritical_window_divisor hj hn k (hb.trans hu.le) hp
    obtain ⟨N, hN, d, h1, h2⟩ := (hB.windows hc |>.and_eventually (hd B)).exists
    exact h1.not_ge (hN d h2)
  · intro h u hu
    obtain ⟨hv, hs⟩ := testValuation_spec hj k
    exact ⟨2, logTailExcess_of_eventually ((jumpLog_upper hv hs (h.trans_lt hu)).mono
      fun _ ht => ht.le)⟩

def unitLogTailPass (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ k B : ℕ, logTailExcess
    (fun r => jumpLog (runIndex (testValuation j k) r) ≤ 0) B

theorem unitLogTailMass_iff_RH :
    (∀ C : ℝ, ∃ J, C < slopeMass unitLogTailPass (1 / 2) J) ↔ RiemannHypothesis := by
  classical
  constructor
  · intro h
    apply boundedDivisorMass_iff_RH.mp
    intro C
    obtain ⟨J, hJ⟩ := h C
    refine ⟨J, hJ.trans_le ?_⟩
    unfold slopeMass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro j hj
    obtain ⟨hi, h4, k, B, hw⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hi, h4, k, B, fun _ hc => hw.windows hc⟩
  · intro h
    apply slopeMass_unbounded_of_eventually (by norm_num) le_rfl
    filter_upwards [eventually_ge_atTop 4] with j hj
    obtain ⟨hv, hs⟩ := testValuation_spec hj 0
    exact ⟨hj, 0, 2, logTailExcess_of_eventually (unit_jump_eventually_of_RH h hj hv hs)⟩

#print axioms logTailExcess_iff_pairs
#print axioms logTailExcess_rate_iff
#print axioms unitLogTailMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
