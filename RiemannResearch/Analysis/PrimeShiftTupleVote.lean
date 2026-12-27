import RiemannResearch.Analysis.PrimeShiftTupleCrossing
import RiemannResearch.Analysis.PrimeShiftTupleRecovery
import RiemannResearch.Analysis.PrimeShiftTupleBand
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftOrdinateSpacing
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# A polynomial test for a single crossing in the entire block

Source: user-provided reversible mask argument. Iterate the cubic
smoothstep after a fourth power to count hits without any primality
test at the right endpoint. The lower bound on large windows remains open.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open Zeta23 PrimeWordSampling ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate
  FMZQuantitativeEndpoint OrdinateSpacing

def vote : ℕ → ℝ → ℝ
  | 0, t => t ^ 4
  | m + 1, t => (vote m t) ^ 2 * (3 - 2 * vote m t)

def truth (n : ℕ) : ℝ := if n.Prime then 1 else 0

theorem seed {n : ℕ} (hn : 1 < n) {t : ℝ} (h : |t - score n| ≤ 1 / 64) :
    |vote 0 t - truth n| ≤ 1 / 8 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨h0,_,yes,no⟩ := score_range hn
  rw [vote,truth]
  by_cases hp : n.Prime
  · rw [if_pos hp,abs_le]
    have h1 : (63 / 64 : ℝ) ^ 4 ≤ t ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [yes hp]) 4
    have h2 : t ^ 4 ≤ (65 / 64 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by linarith [yes hp]) (by linarith [yes hp]) 4
    constructor <;> linarith
  · rw [if_neg hp,sub_zero,← pow_abs]
    have h1 : |t| ≤ 33 / 64 := by
      rw [abs_le]
      constructor <;> linarith [no hp]
    exact (pow_le_pow_left₀ (abs_nonneg t) h1 4).trans (by norm_num)

theorem cubic_error {u : ℝ} (n : ℕ) (h : |u - truth n| ≤ 1 / 4) :
    |u ^ 2 * (3 - 2 * u) - truth n| ≤ 4 * |u - truth n|^2 := by
  unfold truth at *
  by_cases hp : n.Prime
  · rw [if_pos hp] at h ⊢
    rw [show u ^ 2 * (3 - 2 * u) - 1 = (u - 1) ^ 2 * (-(1 + 2 * u)) by ring,
        abs_mul, abs_pow, mul_comm 4]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1,h.2]
  · rw [if_neg hp] at h ⊢
    rw [sub_zero] at h
    rw [sub_zero,sub_zero,abs_mul,abs_pow,mul_comm 4]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1,h.2]

theorem vote_error {n : ℕ} (hn : 1 < n) {t : ℝ} (h : |t - score n| ≤ 1 / 64)
    (m : ℕ) : 4 * |vote m t - truth n| ≤ (1 / 2 : ℝ) ^ (2 ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_one]
    linarith [seed hn h]
  | succ m ih =>
    have hu := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 ≤ 1) (n := 2 ^ m)
    have he := cubic_error (u := vote m t) n (by linarith)
    rw [vote, pow_succ (2 : ℕ), pow_mul]
    nlinarith only [he, pow_le_pow_left₀ (by positivity) ih 2]

def total (X k m : ℕ) :=
  ∑ p ∈ anchors X, vote m (mask (height X) k p)

theorem truth_count {X : ℕ} (hx : 3 ≤ X) :
    ∑ p ∈ anchors X, truth (p + 2) = (increment X : ℝ) := by
  have hf : (anchors X).filter (fun p => (p + 2).Prime) = (anchors X).filter Twin := by
    apply filter_congr
    intro p hp
    exact ⟨fun h => ⟨(mem_filter.mp hp).2.1,h⟩,fun h => h.2⟩
  unfold truth
  rw [← sum_filter, hf, anchors_eq hx, sum_const, nsmul_eq_mul, mul_one, increment_count]
  rfl

theorem total_error (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, good X k → ∀ m : ℕ,
      4 * |total X k m - increment X| ≤ (X : ℝ) * (1 / 2 : ℝ) ^ (2 ^ m) := by
  filter_upwards [uniform_mask rh (by norm_num : (0 : ℝ) < 1 / 64),
    eventually_ge_atTop 3] with X hX hx k hk m
  rw [total, ← truth_count hx, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [mul_sum]
  have hc : (anchors X).card ≤ X := by
    unfold anchors
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]
    omega
  calc
    _ ≤ ∑ _p ∈ anchors X, (1 / 2 : ℝ) ^ (2 ^ m) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hi,_,hr⟩ := mem_filter.mp hp
      exact vote_error (by omega : 1 < p + 2) (hX p hi hr k hk.1 hk.2) m
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem one_pair_test (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, good X k → ∀ m : ℕ, (X : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 ^ m) →
      |total X k m - increment X| ≤ 1 / (4 * (X : ℝ)) ∧
      (1 / (4 * (X : ℝ)) < total X k m ↔ (crossings X k).Nonempty) := by
  filter_upwards [total_error rh,crossing_count rh,eventually_ge_atTop 1]
    with X he hc hx k hk m hm
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have hb := he k hk m
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at hb
  have ha : |total X k m - increment X| ≤ 1 / (4 * (X : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hs := hb.trans (div_le_div_of_nonneg_left hx0.le (by positivity) hm)
    rw [le_div_iff₀ (by positivity)] at hs
    apply le_of_mul_le_mul_right _ hx0
    linarith only [hs]
  refine ⟨ha,?_⟩
  rw [← card_pos, hc k hk]
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  constructor
  · intro h
    by_contra! h0
    have hz : increment X = 0 := by omega
    rw [hz,Nat.cast_zero,sub_zero] at hu
    exact (not_lt.mpr hu) h
  · intro h
    have h1 : 1 ≤ (increment X : ℝ) := by exact_mod_cast h
    have h2 : 1 / (4 * (X : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

end RiemannResearch.Analysis.PrimeShift.Reversible
