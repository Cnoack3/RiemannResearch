import RiemannResearch.Analysis.CompanionMainTerm
import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.CompanionCountBound
import RiemannResearch.Analysis.VerticalWindowCounts
import RiemannResearch.Analysis.VerticalWindowShells
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Where the additive distinct-zero test holds

The normalized loss is decreasing even though the loss is increasing.
This transfers the reciprocal-square estimate to many nodes at once.
The first four nodes use only RH. For the longer interval the external
inputs are exactly those in CompanionCountBound, from Platt–Trudgian
(DOI 10.1112/blms.12460) and Bellotti–Wong (arXiv:2412.15470v2, Thm 1.1).
-/

noncomputable section
open Zeta23 LiCriterion
open scoped BigOperators
namespace RiemannResearch.Analysis.CompanionPoisson
open CompanionEndpoint ActualZeroOrdinate VerticalWindows
open XiFirstOrdinateCertificate XiEvenGridZeroWindow

/-- The unnormalized gap is nondecreasing. After division by the square of
the scale it is nonincreasing. This estimate retains the same excess copies. -/
theorem gap_scaling (rh : RiemannHypothesis) {q r : ℝ}
    (hq : 1 / 2 ≤ q) (hr : q ≤ r) :
    q ^ 2 * (full r - mass r) ≤ r ^ 2 * (full q - mass q) := by
  have hp : 0 < q := by linarith
  have hp' : 0 < r := hp.trans_le hr
  have h := (miss_sum rh (hq.trans hr)).mul_left (q ^ 2)
  have k := (miss_sum rh hq).mul_left (r ^ 2)
  rw [← h.tsum_eq, ← k.tsum_eq]
  refine h.summable.tsum_le_tsum (fun z => ?_) k.summable
  have ha := sub_nonneg.mpr (mult_ge_one z)
  have hb := pow_le_pow_left₀ hp.le hr 2
  have hc := div_le_div_of_nonneg_left
    (show 0 ≤ ((zeroMult z.val : ℝ) - 1) * q ^ 2 * r ^ 2 by positivity)
    (show 0 < q ^ 2 + z.val.im ^ 2 by positivity) (add_le_add hb (le_refl (z.val.im ^ 2)))
  unfold miss pulse
  convert hc using 1 <;> ring

theorem gap_le_deficit (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q) :
    full q - mass q ≤ deficit * q ^ 2 := by
  have h := gap_scaling rh le_rfl hq
  rw [endpoint rh] at h
  linarith only [h]

theorem lower_with_error (rh : RiemannHypothesis) (n : ℕ) (hn : 4 ≤ n) :
    main (node n) + 7 / 4 - 1 / (2 * node n) - deficit * node n ^ 2 ≤ mass (node n) := by
  have hq : 1 / 2 ≤ node n := by rw [node_eq]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith only [gap_le_deficit rh hq, (abs_le.mp (full_estimate n hn)).1]

/-- Two certified distinct positive ordinates and their conjugates. -/
theorem mass_two (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q) :
    2 * (q ^ 2 / (q ^ 2 + (359 / 25) ^ 2) + q ^ 2 / (q ^ 2 + (221 / 10) ^ 2)) ≤ mass q := by
  classical
  obtain ⟨z, hz, _⟩ := unique_first_ordinate
  have hc : z ∈ cutoff 15 := by simp [hz]
  obtain ⟨hz₀, hz₁, _⟩ := mem_cutoff.mp hc
  have hlow := first_lt_359_div_25 hc
  obtain ⟨w, hw₁, hw₂⟩ := second_ordinate rh
  let r : NontrivialZero := ⟨z, hz₀⟩
  let s : NontrivialZero := ⟨w.val, w.property⟩
  have hne : r ≠ s := by
    intro he
    have hi : z.im = w.val.im := congrArg (fun u : NontrivialZero => u.val.im) he
    linarith
  have hs : HasSum (CompanionEndpoint.posPart (pulse q)) (mass q / 2) := by
    apply posPart_sum (mass_sum rh hq)
    intro ρ
    rw [pulse, pulse, bar_im, neg_sq]
  have hu := hs.summable.sum_le_tsum ({r, s} : Finset NontrivialZero)
    (fun i _ => by
      unfold CompanionEndpoint.posPart
      split_ifs <;> first | exact pulse_nonneg q i | exact le_rfl)
  rw [hs.tsum_eq, Finset.sum_pair hne, CompanionEndpoint.posPart, CompanionEndpoint.posPart,
    if_pos hz₁, if_pos (show 0 < s.val.im by change 0 < w.val.im; linarith)] at hu
  have hp : 0 < q := by linarith
  have h₁ : q ^ 2 / (q ^ 2 + (359 / 25) ^ 2) ≤ pulse q r := by
    change _ ≤ q ^ 2 / (q ^ 2 + z.im ^ 2)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have h₂ : q ^ 2 / (q ^ 2 + (221 / 10) ^ 2) ≤ pulse q s := by
    change _ ≤ q ^ 2 / (q ^ 2 + w.val.im ^ 2)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  linarith only [h₁, h₂, hu]

theorem initial_nodes (rh : RiemannHypothesis) (n : ℕ) (hn : n ≤ 3) :
    main (node n) - 1 / 4 + 1 / node n ≤ mass (node n) := by
  have hq : 1 / 2 ≤ node n := by rw [node_eq]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0 < node n := by linarith
  have hl : Real.log (node n / (2 * Real.pi)) ≤ node n / (2 * 3.14) - 1 := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    exact sub_le_sub (div_le_div_of_nonneg_left hp.le (by norm_num)
      (by linarith only [Real.pi_gt_d20])) le_rfl
  unfold main
  refine le_trans (add_le_add (sub_le_sub
    (mul_le_mul_of_nonneg_left hl (half_pos hp).le) le_rfl) le_rfl) ?_
  refine le_trans ?_ (mass_two rh hq)
  rw [node_eq]
  interval_cases n <;> norm_num

/-- A computable sufficient condition in terms of the endpoint deficit. -/
theorem test_of_budget (rh : RiemannHypothesis) (n : ℕ) (hn : 4 ≤ n)
    (h : deficit * node n ^ 2 + 3 / (2 * node n) ≤ 2) :
    main (node n) - 1 / 4 + 1 / node n ≤ mass (node n) := by
  have hi : 3 / (2 * node n) = 1 / (2 * node n) + 1 / node n := by ring
  linarith only [hi, h, lower_with_error rh n hn]

private theorem finite_budget {q : ℝ} (hq : 9 ≤ q) (hu : q ≤ 1703223 / 2)
    (hd : deficit / 2 ≤ 1378846 / 10 ^ 18) :
    deficit * q ^ 2 + 3 / (2 * q) ≤ 2 := by
  have h (a b : ℝ) (ha : 0 < a) (hl : a ≤ q) (hr : q ≤ b) :
      deficit * q ^ 2 + 3 / (2 * q) ≤
      (2 * (1378846 / 10 ^ 18)) * b ^ 2 + 3 / (2 * a) := by
    have hp := ha.trans_le hl
    exact add_le_add
      (mul_le_mul (by linarith only [hd]) (pow_le_pow_left₀ hp.le hr 2)
        (sq_nonneg _) (by norm_num))
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  rcases le_total q 500000 with hh|hh
  · exact (h _ _ (by norm_num) hq hh).trans (by norm_num)
  · exact (h _ _ (by norm_num) hh hu).trans (by norm_num)

/-- The same inequality as the global target on an explicit initial segment.
Both published inputs are hypotheses, as in CompanionCountBound. -/
theorem published_nodes (rh : RiemannHypothesis) (pt : PlattTrudgianInput)
    (bw : BellottiWongInput) (n : ℕ) (hn : n ≤ 425805) :
    main (node n) - 1 / 4 + 1 / node n ≤ mass (node n) := by
  rcases le_or_gt n 3 with h|h
  · exact initial_nodes rh n h
  apply test_of_budget rh n h
  have hl : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hu : (n:ℝ) ≤ 425805 := by exact_mod_cast hn
  obtain ⟨ha, hb, hc⟩ := tail_bounds
  exact finite_budget (by rw [node_eq]; linarith) (by rw [node_eq]; linarith)
    (by linarith only [deficit_of_counts rh pt bw, ha, hb, hc])

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.gap_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_scaling

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.gap_le_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_le_deficit

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.lower_with_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_with_error

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.mass_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_two

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.initial_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms initial_nodes

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.test_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms test_of_budget

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.published_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms published_nodes

end RiemannResearch.Analysis.CompanionPoisson
