import RiemannResearch.Analysis.CompanionExpansion
import RiemannResearch.Analysis.CompanionMainTerm
import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.CompanionEndpoint

/-!
# The critical margin in the distinct-zero inequality

An extra positive copy and its conjugate cost almost two at high scales.
Keeping the second-order error gives finite height bounds and identifies the
critical coefficient 1/48. A fixed excess budget at that coefficient is
treated separately in CompanionExcessBudget.
-/

noncomputable section
open Zeta23 LiCriterion
open scoped BigOperators
namespace RiemannResearch.Analysis.CompanionPoisson
open CompanionEndpoint ActualZeroOrdinate SquarefreeXiCompanion

theorem node_large {n : ℕ} (hn : 4 ≤ n) : 9 ≤ node n := by
  rw [node_eq]
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The scale q² is essential since a fixed extra conjugate pair costs
2 minus a term of order q⁻². -/
def score (q : ℝ) : ℝ := q ^ 2 * (mass q - main q + 1 / 4 - 1 / (48 * q))

theorem score_estimate (n : ℕ) (hn : 4 ≤ n) :
    |score (node n) - (node n ^ 2 * (2 + mass (node n) - full (node n)) + 9 / 16)| ≤
    12 / node n := by
  have hp : 0 < node n := by linarith [node_large hn]
  have h := mul_le_mul_of_nonneg_left (full_cubic n hn) (sq_nonneg (node n))
  rw [show node n ^ 2 * (12 / node n ^ 3) = 12 / node n by field_simp] at h
  refine le_trans (le_of_eq ?_) h
  conv_rhs => lhs; rw [← abs_of_nonneg (sq_nonneg (node n))]
  rw [← abs_mul]
  congr 1
  unfold score
  field_simp
  ring

theorem sharp_multiple (rh : RiemannHypothesis) {n : ℕ} (hn : 4 ≤ n)
    {z : ℂ} (hz : IsNontrivialZero z) (hy : 0 < z.im) (hm : zeroMult z ≠ 1) :
    score (node n) < 2 * z.im ^ 2 + 9 / 16 + 12 / node n := by
  have hp : 0 < node n := by linarith [node_large hn]
  have h := multiple_cost rh (q := node n) (by linarith [node_large hn]) hz hy hm
  have ht : node n ^ 2 * (2 + mass (node n) - full (node n)) < 2 * z.im ^ 2 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show 2 + mass (node n) - full (node n) ≤
        2 - 2 * (node n ^ 2 / (node n ^ 2 + z.im ^ 2)) by linarith only [h]) (sq_nonneg _)) ?_
    field_simp
    linarith only [show 0 < z.im ^ 4 by positivity]
  linarith only [ht, (abs_le.mp (score_estimate n hn)).2]

/-- This improves the previous cutoff 4 y² ≤ q for the original test. -/
theorem sharp_cutoff (rh : RiemannHypothesis) (n : ℕ) (hn : 4 ≤ n)
    (hs : main (node n) - 1 / 4 + 1 / node n ≤ mass (node n))
    {z : ℂ} (hz : IsNontrivialZero z) (hy : 0 < z.im)
    (hu : z.im ^ 2 ≤ 47 * node n / 96 - 9 / 32 - 6 / node n) : zeroMult z = 1 := by
  by_contra hm
  have hp : 0 < node n := by linarith [node_large hn]
  have hl : 47 * node n / 48 ≤ score (node n) := by
    unfold score
    rw [show 47 * node n / 48 = node n ^ 2 * (1 / node n - 1 / (48 * node n)) by
      field_simp; ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs]) (sq_nonneg _)
  have hi : 12 / node n = 2 * (6 / node n) := by ring
  linarith only [hi, hl, hu, sharp_multiple rh hn hz hy hm]

theorem margin_iff_score {q c : ℝ} (hp : 0 < q) :
    main q - 1 / 4 + c / q ≤ mass q ↔ (c - 1 / 48) * q ≤ score q := by
  have he : (c - 1 / 48) * q = q ^ 2 * (c / q - 1 / (48 * q)) := by field_simp
  rw [score, he, mul_le_mul_iff_right₀ (sq_pos_of_pos hp)]
  constructor <;> intro h <;> linarith

theorem simple_score (rh : RiemannHypothesis)
    (h : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) {n : ℕ} (hn : 4 ≤ n) :
    node n ^ 2 ≤ score (node n) := by
  have hq := node_large hn
  have hs := (abs_le.mp (score_estimate n hn)).1
  rw [no_loss rh (lower_iff_simple.mpr h) (by linarith : 1 / 2 ≤ node n)] at hs
  have hi : 12 / node n ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < node n)]
    linarith
  nlinarith

/-- The smallest order of slack needed beyond 1/(48q) is characterized by
unboundedness after multiplication by q². The witnesses may be sparse. -/
theorem simple_iff_score (rh : RiemannHypothesis) :
    (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ↔
    ∀ B : ℝ, ∃ n : ℕ, 4 ≤ n ∧ B < score (node n) := by
  constructor
  · intro h B
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have h₁ := node_large (show 4 ≤ n + 4 by omega)
    refine ⟨n + 4, by omega, lt_of_lt_of_le ?_ (simple_score rh h (by omega))⟩
    have h₂ : B < node (n + 4) := by
      rw [node_eq]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    nlinarith
  · intro h
    rw [← lower_iff_simple, lower_iff_unbounded rh]
    intro M
    obtain ⟨n, hn, hb⟩ := h (M + 3)
    have hq := node_large hn
    refine ⟨node n, by linarith, ?_⟩
    have hi : 12 / node n ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < node n)]
      linarith
    linarith only [hi, hb, (abs_le.mp (score_estimate n hn)).2]

def cofinal_margin (c : ℝ) : Prop := ∀ A : ℝ, ∃ n : ℕ, 4 ≤ n ∧ A ≤ node n ∧
  main (node n) - 1 / 4 + c / node n ≤ mass (node n)

/-- The original test used c=1. Every c strictly above 1/48 suffices. -/
theorem simple_iff_margin (rh : RiemannHypothesis) {c : ℝ} (hc : 1 / 48 < c) :
    (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ↔ cofinal_margin c := by
  constructor
  · intro h A
    obtain ⟨n, hn⟩ := exists_nat_gt (max A c)
    have hq : max A c < node (n + 4) := by
      rw [node_eq]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hh := node_large (show 4 ≤ n + 4 by omega)
    refine ⟨n + 4, by omega, (le_max_left _ _).trans hq.le,
      (margin_iff_score (by linarith)).mpr ?_⟩
    refine le_trans ?_ (simple_score rh h (by omega))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith [(le_max_right _ _).trans hq.le])
      (by linarith)
  · intro h
    apply (simple_iff_score rh).mpr
    intro B
    obtain ⟨n, hn, ha, hm⟩ := h ((B + 1) / (c - 1 / 48))
    have hp : 0 < node n := by linarith [node_large hn]
    have ht := (div_le_iff₀ (sub_pos.mpr hc)).mp ha
    refine ⟨n, hn, lt_of_lt_of_le ?_ ((margin_iff_score hp).mp hm)⟩
    linarith only [ht]

/-- A concrete weakening, including the implication back to the requested
coefficient on a potentially different subsequence. -/
theorem original_iff_one_47 (rh : RiemannHypothesis) :
    cofinal_margin 1 ↔ cofinal_margin (1 / 47) :=
  (simple_iff_margin rh (by norm_num : (1:ℝ) / 48 < 1)).symm.trans
    (simple_iff_margin rh (by norm_num))

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.score_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms score_estimate

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.sharp_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_multiple

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.sharp_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_cutoff

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.simple_iff_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_score

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.simple_iff_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_margin

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.original_iff_one_47' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms original_iff_one_47

end RiemannResearch.Analysis.CompanionPoisson
