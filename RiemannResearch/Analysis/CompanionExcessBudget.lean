import RiemannResearch.Analysis.CompanionCriticalScale
import RiemannResearch.Analysis.CompanionExpansion
import RiemannResearch.Analysis.CompanionMainTerm
import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.Analysis.CompanionLower

/-!
# Counting all excess copies at the critical coefficient

For each integer k, the cofinal inequality at the constant 7/4 - 2k
and coefficient 1/48 characterizes a total of at most k excess copies in
the upper half-plane. This theorem allows infinitely many multiple zeros
in its domain. It does not require a finite exceptional set in advance.
-/

noncomputable section
open Zeta23 LiCriterion
open scoped BigOperators
namespace RiemannResearch.Analysis.CompanionPoisson
open CompanionEndpoint

def extra (z : NontrivialZero) : ℕ :=
  if 0 < z.val.im then zeroMult z.val - 1 else 0

/-- At most k surplus positive copies in total. A triple zero counts twice. -/
def atMost (k : ℕ) : Prop :=
  ∀ S : Finset NontrivialZero, ∑ z ∈ S, extra z ≤ k

theorem extra_sum (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q) :
    HasSum (fun z => (extra z : ℝ) * pulse q z) ((full q - mass q) / 2) := by
  have hs : HasSum (CompanionEndpoint.posPart (miss q)) ((full q - mass q) / 2) := by
    refine posPart_sum (miss_sum rh hq) ?_
    intro z
    rw [miss, miss, bar_mult, pulse, pulse, bar_im, neg_sq]
  apply hs.congr_fun
  intro z
  by_cases hy : 0 < z.val.im
  · rw [CompanionEndpoint.posPart, extra, if_pos hy, if_pos hy, miss,
      Nat.cast_sub (zetaSeam.one_le_mult _ z.property), Nat.cast_one]
  · simp [CompanionEndpoint.posPart, extra, hy]

theorem gap_of_atMost (rh : RiemannHypothesis) {k : ℕ} (h : atMost k)
    {q : ℝ} (hq : 1 / 2 ≤ q) : full q - mass q ≤ 2 * k := by
  have hs := extra_sum rh hq
  suffices (full q - mass q) / 2 ≤ k by linarith
  rw [← hs.tsum_eq]
  apply hs.summable.tsum_le_of_sum_le
  intro S
  exact le_trans (Finset.sum_le_sum fun z _ =>
    mul_le_of_le_one_right (Nat.cast_nonneg (extra z)) (pulse_le_one hq z))
    (by exact_mod_cast h S)

def heightCost (S : Finset NontrivialZero) : ℝ :=
  ∑ z ∈ S, (extra z : ℝ) * z.val.im ^ 2

/-- Quantitative lower bound for the contribution of any finite set.
There is no dependence on its cardinality beyond the displayed sums. -/
theorem finite_cost (rh : RiemannHypothesis) (S : Finset NontrivialZero)
    {q : ℝ} (hq : 1 / 2 ≤ q) :
    q ^ 2 * (2 * (↑(∑ z ∈ S, extra z) : ℝ) - (full q - mass q)) ≤ 2 * heightCost S := by
  have hp : 0 < q := by linarith
  have hs := extra_sum rh hq
  have hu := hs.summable.sum_le_tsum S (fun z _ =>
    mul_nonneg (Nat.cast_nonneg _) (pulse_nonneg q z))
  rw [hs.tsum_eq] at hu
  have hrow (z : NontrivialZero) :
      q ^ 2 * ((extra z : ℝ) - extra z * pulse q z) ≤
      (extra z : ℝ) * z.val.im ^ 2 := by
    rw [← mul_one_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    unfold pulse
    field_simp
    linarith only [show 0 ≤ z.val.im ^ 4 by positivity]
  have ha := Finset.sum_le_sum (s := S) fun z _ => hrow z
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum] at ha
  unfold heightCost
  linarith only [ha, mul_le_mul_of_nonneg_left hu (sq_nonneg q)]

/-- At the critical coefficient, the desired additive level is governed by
an integer counting all extra occurrences up to infinite height. -/
theorem budget_iff (rh : RiemannHypothesis) (k : ℕ) :
    atMost k ↔ ∀ A : ℝ, ∃ n : ℕ, 4 ≤ n ∧ A ≤ node n ∧
      main (node n) + 7 / 4 - 2 * k + 1 / (48 * node n) ≤ mass (node n) := by
  constructor
  · intro h A
    obtain ⟨n, hn⟩ := exists_nat_gt (max A 24)
    have hq : max A 24 ≤ node (n + 4) := by
      rw [node_eq]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hp := (le_max_right _ _).trans hq
    have h4 : 4 ≤ n + 4 := by omega
    refine ⟨n + 4, h4, (le_max_left _ _).trans hq, ?_⟩
    have ht : 12 / node (n + 4) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < node (n + 4))]
      linarith
    have hb : 0 ≤ node (n + 4) ^ 2 *
        (mass (node (n + 4)) - main (node (n + 4)) - 7 / 4 + 2 * k -
          1 / (48 * node (n + 4))) := by
      have he := (abs_le.mp (score_estimate _ h4)).1
      unfold score at he
      have hg := gap_of_atMost rh h (q := node (n + 4)) (by linarith)
      linarith only [ht, he, mul_le_mul_of_nonneg_left hg (sq_nonneg (node (n + 4)))]
    have hp' : 0 < node (n + 4) := by linarith
    by_contra! hf
    exact hb.not_gt (mul_neg_of_pos_of_neg (sq_pos_of_pos hp') (by linarith only [hf]))
  · intro h S
    by_contra hf
    have hc : (k : ℝ) + 1 ≤ ↑(∑ z ∈ S, extra z) := by
      have hi : k + 1 ≤ ∑ z ∈ S, extra z := Nat.lt_of_not_ge hf
      exact_mod_cast hi
    obtain ⟨n, hn, ha, hm⟩ := h (heightCost S + 2)
    have hq := node_large hn
    have ht : 12 / node n ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < node n)]
      linarith
    have hs := (abs_le.mp (score_estimate n hn)).2
    unfold score at hs
    have hf' := finite_cost rh S (q := node n) (by linarith)
    have he : 2 * node n ^ 2 ≤ 2 * heightCost S + 3 := by
      linarith only [hs, ht, hf', mul_le_mul_of_nonneg_left hm (sq_nonneg (node n)),
        mul_le_mul_of_nonneg_left hc (sq_nonneg (node n))]
    nlinarith only [he, ha, hq, sq_nonneg (node n - 1)]

theorem critical_iff_one (rh : RiemannHypothesis) :
    cofinal_margin (1 / 48) ↔ atMost 1 := by
  rw [budget_iff rh]
  unfold cofinal_margin
  have he (q : ℝ) :
      main q - 1 / 4 + 1 / 48 / q =
      main q + 7 / 4 - 2 * (↑(1:ℕ) : ℝ) + 1 / (48 * q) := by
    push_cast
    ring
  simp_rw [he]

/-- When the boundary inequality holds and a positive multiple zero exists,
its ordinate is recoverable to second order. The final rational term keeps
the exact contribution of the omitted conjugate pair. -/
theorem read_exception (rh : RiemannHypothesis) (h : cofinal_margin (1 / 48))
    {z : NontrivialZero} (hz : 0 < z.val.im) (hm : zeroMult z.val ≠ 1) :
    zeroMult z.val = 2 ∧
    (∀ w : NontrivialZero, 0 < w.val.im → w ≠ z → zeroMult w.val = 1) ∧
    (∀ q : ℝ, 1 / 2 ≤ q → full q - mass q = 2 * pulse q z) ∧
    ∀ n : ℕ, 4 ≤ n →
      |score (node n) - (9 / 16 + 2 * z.val.im ^ 2 -
        2 * z.val.im ^ 4 / (node n ^ 2 + z.val.im ^ 2))| ≤ 12 / node n := by
  classical
  have hb := (critical_iff_one rh).mp h
  have h₁ := hb {z}
  rw [Finset.sum_singleton, extra, if_pos hz] at h₁
  have hn := zetaSeam.one_le_mult _ z.property
  have h2 : zeroMult z.val = 2 := by omega
  have hc : extra z = 1 := by simp [extra, hz, h2]
  have he (w : NontrivialZero) (hw : w ≠ z) : extra w = 0 := by
    have hu := hb {w, z}
    rw [Finset.sum_pair hw, hc] at hu
    omega
  have gap (q : ℝ) (hq : 1 / 2 ≤ q) : full q - mass q = 2 * pulse q z := by
    have hs := (extra_sum rh hq).tsum_eq
    rw [tsum_eq_single z (fun w hw => by rw [he w hw, Nat.cast_zero, zero_mul]),
      hc, Nat.cast_one, one_mul] at hs
    linarith
  refine ⟨h2, ?_, gap, ?_⟩
  · intro w hw hw'
    have hi := he w hw'
    rw [extra, if_pos hw] at hi
    have ht := zetaSeam.one_le_mult _ w.property
    omega
  · intro n hn'
    have hq := node_large hn'
    have hp : 0 < node n := by linarith
    have hs := score_estimate n hn'
    have ht := gap (node n) (by linarith)
    rw [show 2 + mass (node n) - full (node n) = 2 - 2 * pulse (node n) z by
      linarith only [ht]] at hs
    have hm' : node n ^ 2 * (2 - 2 * pulse (node n) z) + 9 / 16 =
        9 / 16 + 2 * z.val.im ^ 2 - 2 * z.val.im ^ 4 / (node n ^ 2 + z.val.im ^ 2) := by
      unfold pulse
      field_simp
      ring
    rwa [hm'] at hs

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.extra_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extra_sum

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.finite_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_cost

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budget_iff

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.critical_iff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_iff_one

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.read_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_exception

end RiemannResearch.Analysis.CompanionPoisson
