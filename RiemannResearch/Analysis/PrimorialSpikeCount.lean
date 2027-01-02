import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.PrimorialAdjacent
import RiemannResearch.Analysis.PrimorialEndpoints
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Lean.Elab.Tactic.Omega

/-!
# Counting false positives for the modulus-three jump

Refinement of the screened jump notes in Write Up Theorems Recommended.
For cutoffs strictly between 9/4 and threeBound, all late false positives
come from powers of three. The progression 13 + 12n supplies a lower bound.
No assertion about the frequency of twin hits is required.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology

namespace RiemannResearch.Analysis.PrimorialProjection.Adjacent

/-- Count an initial segment and at most one index per positive power of three. -/
theorem falsePositiveCount_le_log_of_cutoff {c : ℝ} {N : ℕ}
    (h : ∀ t : ℕ, N ≤ t → Screen t → ¬ Hit t → c < jump t 3 → Λ (t + 1) ≠ 0)
    (X : ℕ) : falsePositiveCount c X ≤ N + Nat.log 3 (X + 1) := by
  classical
  let B := (range (Nat.log 3 (X + 1))).image (fun i : ℕ => 3 ^ (i + 1) - 1)
  have hb : B.card ≤ Nat.log 3 (X + 1) := by
    unfold B
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  unfold falsePositiveCount
  refine (Finset.card_le_card (t := range N ∪ B) ?_).trans
    ((Finset.card_union_le _ _).trans (by rw [Finset.card_range]; omega))
  intro t ht
  obtain ⟨htX, hs, hm, hj⟩ := Finset.mem_filter.mp ht
  have ht' := Finset.mem_range.mp htX
  rcases lt_or_ge t N with htN | htN
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr htN)
  obtain ⟨k, hk, he⟩ := screened_power_three hs (h t htN hs hm hj)
  have hle := Nat.le_log_of_pow_le (by decide : 1 < 3)
    (show 3 ^ k ≤ X + 1 by omega)
  apply Finset.mem_union_right _
  exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega),
    by rw [Nat.sub_add_cancel hk, ← he, Nat.add_sub_cancel]⟩

theorem falsePositiveCount_le_log_of_eventually {c : ℝ}
    (h : ∀ᶠ t : ℕ in atTop, Screen t → ¬ Hit t → c < jump t 3 → Λ (t + 1) ≠ 0) :
    ∃ C : ℕ, ∀ X : ℕ, falsePositiveCount c X ≤ C + Nat.log 3 (X + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact ⟨N, falsePositiveCount_le_log_of_cutoff hN⟩

theorem spike_mono : StrictMono spikeIndex := by
  intro i j hij
  have hu : (3 : ℕ) ^ (1 + 12 * (i + 1)) < 3 ^ (1 + 12 * (j + 1)) :=
    pow_lt_pow_right₀ (by decide : (1 : ℕ) < 3) (by omega)
  have hl : 1 ≤ (3 : ℕ) ^ (1 + 12 * (i + 1)) :=
    one_le_pow₀ (by decide : (1 : ℕ) ≤ 3)
  unfold spikeIndex
  omega

private theorem spike_count {c : ℝ} {m n X : ℕ}
    (h : ∀ k ≥ m, Screen (spikeIndex k) ∧ ¬Hit (spikeIndex k) ∧ c < jump (spikeIndex k) 3)
    (hx : ∀ i < n, spikeIndex (m + i) ≤ X) :
    n ≤ falsePositiveCount c X := by
  classical
  unfold falsePositiveCount
  refine (card_range n).symm.le.trans ?_
  apply card_le_card_of_injOn (fun i : ℕ => spikeIndex (m + i))
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hx i (mem_range.mp hi))),
      h (m + i) (by omega)⟩
  · intro i _ j _ hij
    exact Nat.add_left_cancel (spike_mono.injective hij)

theorem spike_tail_count {c : ℝ} {m : ℕ}
    (h : ∀ k ≥ m, Screen (spikeIndex k) ∧ ¬Hit (spikeIndex k) ∧ c < jump (spikeIndex k) 3)
    (n : ℕ) : n ≤ falsePositiveCount c (spikeIndex (m + n)) := by
  apply spike_count h
  intro i hi
  exact spike_mono.monotone (by omega)

/-- One false positive per 12 powers of three after a fixed initial segment. -/
theorem spike_count_lower {c : ℝ} {m : ℕ}
    (h : ∀ k ≥ m, Screen (spikeIndex k) ∧ ¬Hit (spikeIndex k) ∧ c < jump (spikeIndex k) 3)
    (X : ℕ) :
    (Nat.log 3 (X + 1) - 1) / 12 - m ≤ falsePositiveCount c X := by
  apply spike_count h
  intro i hi
  have he : 1 + 12 * (m + i + 1) ≤ Nat.log 3 (X + 1) := by omega
  have hu := (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 3) he).trans
    (Nat.pow_log_le_self 3 (Nat.succ_ne_zero X))
  unfold spikeIndex
  omega


/-- In the open gap the false positives have logarithmic order.
For the lower bound every twelfth exponent, starting at 13, suffices. -/
theorem falsePositiveCount_bounds {c : ℝ} (hc : 9 / 4 < c) (hc' : c < threeBound) :
    ∃ M N : ℕ, ∀ X : ℕ, (Nat.log 3 (X + 1) - 1) / 12 - M ≤ falsePositiveCount c X ∧
      falsePositiveCount c X ≤ N + Nat.log 3 (X + 1) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (spikeIndex_limit.eventually (eventually_gt_nhds hc'))
  have hl (k : ℕ) (hk : m ≤ k) :
      Screen (spikeIndex k) ∧ ¬ Hit (spikeIndex k) ∧ c < jump (spikeIndex k) 3 := by
    obtain ⟨_, hs, hn, _⟩ := spike_data k
    exact ⟨hs, hn, hm k hk⟩
  obtain ⟨n, hn⟩ := falsePositiveCount_le_log_of_eventually (c := c)
    ((false_positive_iff_spike hc hc').mono fun _ h hs hn hj => ((h hs hn).mp hj).1)
  exact ⟨m, n, fun X => ⟨spike_count_lower hl X, hn X⟩⟩

end RiemannResearch.Analysis.PrimorialProjection.Adjacent

run_cmd do
  let decl := ``RiemannResearch.Analysis.PrimorialProjection.Adjacent.falsePositiveCount_bounds
  for axiomName in (← Lean.collectAxioms decl) do
    unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
      throwError "Unexpected transitive axiom for {decl}: {axiomName}"
