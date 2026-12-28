import RiemannResearch.Analysis.TensorLabel
import RiemannResearch.Analysis.TensorWire
import RiemannResearch.Analysis.StationaryRound
import RiemannResearch.Analysis.StationaryHeights
import RiemannResearch.Analysis.SharpStationary
import RiemannResearch.Analysis.StationaryTwinAnchors
import RiemannResearch.Analysis.GrowingStationary
import RiemannResearch.Analysis.TwinWireInteraction
import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDeltaVariation
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Two coupled probes and stationary recovery

Mixed TP-06, papers 4735, 4738, 4767 and 4790. The shared label is
copied once per deletion row. The shared bit is copied twice at the same
coordinate. These two constructions have different observables.
-/
noncomputable section
open Filter Finset
namespace RiemannResearch.Analysis.StationaryTensor
open SquareCubeMass TwinPowerTransfer TwinWireInteraction GrowingStationary
open SharpStationary StationaryTwinAnchors ZeroOrdinate

/-- The rank excess, with the dummy output counted just once. -/
def excess (X a b : ℕ) : ℕ :=
  labelRank X a + labelRank X b - (jointRank X a b + 1)

theorem excess_eq {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    excess X a b = TwinDelta.delta X := by
  unfold excess
  rw [label_count hx hab, Nat.add_sub_cancel_left]

/-- A single height simultaneously recovers the shared-label interaction
for every pair of distinct omissions in every block through Y. -/
theorem recover_labels (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y X : ℕ, 3 ≤ X → X ≤ Y → ∀ T : ℝ,
      C * Y * scale Y ≤ T → ∀ a b : ℕ, a ≠ b →
      round (measured X 0 T).re = (excess X a b : ℤ) ∧
      round (paired X 0 T).re = (excess X a b : ℤ) := by
  obtain ⟨C, hc, h⟩ := sharp_round rh
  refine ⟨C, hc, ?_⟩
  intro Y X hx hxy T ht a b hab
  rw [excess_eq hx hab]
  exact h Y X hx hxy T ht

theorem selected_labels (rh : RiemannHypothesis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 3 ≤ X → ∀ U : ℝ, C * (scale X)^2 ≤ U →
      (∃ t ∈ Set.Icc U (2 * U), ∀ a b : ℕ, a ≠ b →
        round (measured X 0 t).re = (excess X a b : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), ∀ a b : ℕ, a ≠ b →
        round (paired X 0 t).re = (excess X a b : ℤ)) := by
  obtain ⟨C, hc, h⟩ := selected_round rh
  refine ⟨C, hc, ?_⟩
  intro X hx U hu
  obtain ⟨⟨s, hs, he⟩, ⟨t, ht, hf⟩⟩ := h X hx U hu
  exact ⟨⟨s, hs, fun a b hab => by rw [excess_eq hx hab, he]⟩,
    ⟨t, ht, fun a b hab => by rw [excess_eq hx hab, hf]⟩⟩

/-- First moment of the nonconstant binary wires in a deletion row. -/
def rankMoment (X a : ℕ) : ℕ :=
  ∑ p ∈ block X, (p + 2) * ((copyMatrix (wire (withoutTest X a) p)).rank - 1)

theorem rank_moment (X a : ℕ) : rankMoment X a = B X a := by
  have hu : (univ : Finset Bool) = bits := by ext b; cases b <;> simp [bits]
  unfold rankMoment B
  refine sum_congr rfl fun p _ => ?_
  rw [copy_rank, hu]
  change (p + 2) * (singleSize (withoutTest X a) p - 1) = _
  rw [(sizes (withoutTest X a) 1 p).1]
  split <;> simp

theorem rank_residue {X a : ℕ} (hx : 3 ≤ X) (ha : a.Prime)
    (hy : a ≤ Nat.sqrt (2 * X + 2)) :
    rankMoment X a % a = A X % a := by
  rw [rank_moment, moment_mod hx ha hy]

theorem five_probes {X a b : ℕ} (hx : 5 ≤ X) (hab : a ≠ b)
    {D : Finset ℕ} (hu : upperTests X D) (hd : D.card = 5) :
    0 < excess X a b ↔ 2 ≤ (D.filter fun j => ¬j ∣ rankMoment X j).card := by
  have hx' : 3 ≤ X := by omega
  simp only [excess_eq hx' hab, rank_moment]
  exact (SquareCubeMass.full_pos hx').symm.trans
    ((strict_full hx' hab).symm.trans (five_iff hx hab hu hd))

theorem probe_drop {X a b : ℕ} (hx : 5 ≤ X) (hab : a ≠ b) :
    excess X a b < excess (X - 1) a b ↔
      X % 3 = 2 ∧ rankMoment X 3 < rankMoment (X - 1) 3 := by
  rw [excess_eq (show 3 ≤ X by omega) hab,
    excess_eq (show 3 ≤ X - 1 by omega) hab, rank_moment, rank_moment, raw_drop_iff hx]
  have he := TwinDelta.down_eq (show 3 < X by omega)
  unfold TwinDelta.down TwinDelta.bit at he
  split at he
  · exact iff_of_true (by omega) (by assumption)
  · exact iff_of_false (by omega) (by assumption)

/-- Loss when the two inputs of a product tensor are identified. -/
def wireExcess (X a b : ℕ) : ℝ :=
  rankIndependent X (withoutTest X a) (withoutTest X b) -
    rankJoint X (withoutTest X a) (withoutTest X b)

theorem wire_excess {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    wireExcess X a b = Real.log 2 * SquareCubeMass.mass X (full X) :=
  full_tensor_loss hx hab

theorem same_support {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    0 < wireExcess X a b ↔ 0 < excess X a b := by
  rw [wire_excess hx hab, excess_eq hx hab,
    mul_pos_iff_of_pos_left (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  exact SquareCubeMass.full_pos hx

private theorem full_gate_cost (X : ℕ) :
    SquareCubeMass.spectrum X (gate (full X)) 0 = (SquareCubeMass.mass X (full X) : ℂ) := by
  unfold SquareCubeMass.spectrum SquareCubeMass.mass
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold gate
  split_ifs <;> simp [phase]

/-- The unnormalized gate estimates the logarithmic wire interaction
after division by log two. It differs from the shared-label count. -/
theorem recover_wires (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℕ, 3 ≤ X → (X : ℝ) ≤ T →
      ∀ a b : ℕ, a ≠ b →
      ‖sample X (gate (full X)) 0 T - ((wireExcess X a b / Real.log 2 : ℝ) : ℂ)‖ ≤
        K * (X : ℝ)^2 / T := by
  obtain ⟨K, hk, h⟩ := uniform_sharp_mixed rh
  refine ⟨K, hk, ?_⟩
  filter_upwards [h] with T ht
  intro X hx hxt a b hab
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [wire_excess hx hab, mul_div_cancel_left₀ _ hl.ne',
    ← full_gate_cost X, mixed_error_expansion]
  have hg : ∀ n ∈ block X, ∀ m ∈ block X, n ≠ m →
      ‖gate (full X) (n ^ 3) (m ^ 2)‖ ≤ 1 := by
    intros
    unfold gate
    split <;> simp
  refine (_root_.norm_sum_le _ _).trans ((sum_le_sum fun n _ =>
    _root_.norm_sum_le _ _).trans ?_)
  simpa only [one_mul] using ht X hx hxt _ 1 zero_le_one hg 0

/-- info: 'RiemannResearch.Analysis.StationaryTensor.recover_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recover_labels

/-- info: 'RiemannResearch.Analysis.StationaryTensor.selected_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selected_labels

/-- info: 'RiemannResearch.Analysis.StationaryTensor.five_probes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_probes

/-- info: 'RiemannResearch.Analysis.StationaryTensor.probe_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probe_drop

/-- info: 'RiemannResearch.Analysis.StationaryTensor.same_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms same_support

/-- info: 'RiemannResearch.Analysis.StationaryTensor.recover_wires' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recover_wires

end RiemannResearch.Analysis.StationaryTensor
