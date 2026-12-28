import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.TwinWireInteraction
import RiemannResearch.Analysis.TensorLabel
import RiemannResearch.Analysis.TensorWire
import RiemannResearch.Analysis.StationaryTensor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The signed primorial gap on shared labels and bits

Source: the signed wheel in PrimorialParity and the user's request to combine
it with the shared input constructions of Mixed papers 4735 and 4738.
The wheel controls the two empirical projections. The omission tests are
separate and use the full square-root cutoff. A common site contributes
one unit of rank excess, or one bit lost under diagonal restriction.
The signed wheel requires both endpoint logarithms at that same site.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction

namespace RiemannResearch.Analysis.StationaryTensor
open TwinPowerTransfer TwinWireInteraction SquareCubeMass

/-- The joint map reads one block label. Retain its weight only when both
coordinates carry a genuine label. The dummy has weight zero. -/
def sharedLabelSum (X a b : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ (block X).attach,
    if (jointLabel X a b (some i)).1 ≠ none ∧ (jointLabel X a b (some i)).2 ≠ none
    then w i.val else 0

/-- Loss in bits from restricting the two independent inputs to the diagonal. -/
def lostBit (X a b n : ℕ) : ℝ :=
  let q := withoutTest X a
  let r := withoutTest X b
  (Real.log (independentMatrix q r n).rank - Real.log (jointMatrix q r n).rank) / Real.log 2

def sharedBitSum (X a b : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ block X, lostBit X a b n * w n

private theorem label_live {X : ℕ} (a : ℕ) (i : BlockPoint X) :
    label X a (some i) ≠ none ↔ active (withoutTest X a) i.val := by
  by_cases hi : i ∈ omission X a
  · obtain ⟨hp, hq⟩ := (mem_filter.mp hi).2
    exact ⟨fun _ => ⟨hq, hp⟩, fun _ => by simp [label, hi]⟩
  · have hn : ¬active (withoutTest X a) i.val := fun h =>
      hi (mem_filter.mpr ⟨mem_univ _, h.2, h.1⟩)
    simp [label, hi, hn]

private theorem lostBit_active (X a b n : ℕ) :
    lostBit X a b n =
      if active (withoutTest X a * withoutTest X b) n then 1 else 0 := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [lostBit, pointwise_log_loss]
  split <;> simp [h.ne']

/-- The two tensors agree against any real test function, even for coincident omissions. -/
theorem sharedLabelSum_eq (X a b : ℕ) (w : ℕ → ℝ) :
    sharedLabelSum X a b w = sharedBitSum X a b w := by
  unfold sharedLabelSum sharedBitSum
  rw [← Finset.sum_attach (block X) (fun n => lostBit X a b n * w n)]
  refine sum_congr rfl fun i _ => ?_
  simp only [jointLabel, label_live, lostBit_active, active_mul, ite_mul, one_mul, zero_mul]

theorem lostBit_eq {X a b n : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) (hn : n ∈ block X) :
    lostBit X a b n = if n.Prime ∧ (n + 2).Prime then 1 else 0 := by
  have h : active (withoutTest X a * withoutTest X b) n ↔ n.Prime ∧ (n + 2).Prime := by
    unfold active
    rw [Nat.coprime_mul_iff_right, SquareCubeMass.overlap hx hn hab]
    exact ⟨And.left, fun h => ⟨h, h.1⟩⟩
  simp only [lostBit_active, h]

theorem sharedBitSum_eq {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) (w : ℕ → ℝ) :
    sharedBitSum X a b w = ∑ n ∈ twinsIn X, w n := by
  rw [sharedBitSum, twinsIn, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  rw [lostBit_eq hx hab hn, ite_mul, one_mul, zero_mul]

/-- At unit weight, the bit count is the shared-label rank excess, with
the common dummy counted once. -/
theorem bit_count {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    sharedBitSum X a b (fun _ => 1) = (excess X a b : ℝ) := by
  rw [sharedBitSum_eq hx hab, excess_eq hx hab]
  simp [twinsIn, TwinDelta.delta, CalibratedTwins.count]

/-- At the original weight of paper 4738, restore the natural logarithm. -/
theorem bit_log {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    Real.log 2 * sharedBitSum X a b (fun n => Real.log n) = wireExcess X a b := by
  rw [sharedBitSum_eq hx hab, wire_excess hx hab, full_mass hx]

/-- info: 'RiemannResearch.Analysis.StationaryTensor.sharedLabelSum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharedLabelSum_eq

/-- info: 'RiemannResearch.Analysis.StationaryTensor.lostBit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lostBit_eq

/-- info: 'RiemannResearch.Analysis.StationaryTensor.sharedBitSum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharedBitSum_eq

/-- info: 'RiemannResearch.Analysis.StationaryTensor.bit_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bit_count

/-- info: 'RiemannResearch.Analysis.StationaryTensor.bit_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bit_log

end RiemannResearch.Analysis.StationaryTensor

namespace RiemannResearch.Analysis.PrimorialProjection
open StationaryTensor TwinPowerTransfer TwinCRT LogarithmicPrimePairs SquareCubeMass

def pairLog (n : ℕ) : ℝ := Real.log n * Real.log (n + 2 : ℕ)

/-- The normalized diagonal loss equals the complete two-log statistic. -/
theorem bit_pair {X a c : ℕ} (hx : 3 ≤ X) (hac : a ≠ c) :
    sharedBitSum X a c pairLog / X = W X := by
  unfold sharedBitSum W primeOnlyBlock block
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [lostBit_eq hx hac hn]
  by_cases ht : n.Prime ∧ (n + 2).Prime
  · rw [if_pos ht, if_pos ht, one_mul, vonMangoldt_apply_prime ht.1,
      vonMangoldt_apply_prime ht.2, pairLog]
  · rw [if_neg ht, if_neg ht, zero_mul]

/-- The fourth-power hypothesis already implies the size bounds for both
the signed projection and the two omissions. -/
private theorem wheel_room {X : ℕ} {s : Finset OddPrime} (hq : wheel s ^ 4 ≤ X) :
    3 ≤ X ∧ 8 * oddPart s ≤ X := by
  have hm := NeZero.pos (oddPart s)
  change (oddPart s * 2) ^ 4 ≤ X at hq
  have hp : oddPart s ≤ oddPart s ^ 4 := Nat.le_self_pow (by decide) _
  rw [mul_pow] at hq
  norm_num at hq
  omega

/-- Pointwise calibration on the actual row, before summation or projection. -/
theorem clipped_tensor {X a c n : ℕ} {b : ℕ → ℝ} {e : ℝ}
    (hx : 3 ≤ X) (hb : RowError X b e) (he : 8 * e ≤ Real.log X)
    (hac : a ≠ c) (hn : n ∈ block X) :
    clippedLog b n * clippedLog b (n + 2) = lostBit X a c n * pairLog n := by
  obtain ⟨hi, hj⟩ := mem_Ioc.mp hn
  have hx' : 1 < X := by omega
  rw [clippedLog_eq hx' hb he hi (by omega),
    clippedLog_eq (n := n + 2) hx' hb he (by omega) (by omega), lostBit_eq hx hac hn]
  by_cases hp : n.Prime
  · by_cases hpp : (n + 2).Prime
    · rw [if_pos hp, if_pos hpp, if_pos (And.intro hp hpp), vonMangoldt_apply_prime hp,
        vonMangoldt_apply_prime hpp, one_mul, pairLog]
    · simp [hpp]
  · simp [hp]

/-- Localize by any real weight on the first row. The two class means
still cancel, including on the last partial period. -/
theorem weighted_signed_tensor {X a c : ℕ} {s : Finset OddPrime} {b : ℕ → ℝ} {e : ℝ}
    (hx : 1 < X) (hq : wheel s ^ 4 ≤ X) (hb : RowError X b e) (he : 8 * e ≤ Real.log X)
    (hac : a ≠ c) (w : ℕ → ℝ) :
    parityResidual X (oddPart s) (fun n => w n * clippedLog b n)
      (fun n => clippedLog b (n + 2)) =
      sharedBitSum X a c (fun n => w n * pairLog n) / X := by
  obtain ⟨h3, h8⟩ := wheel_room hq
  have hz (n : ℕ) (hi : X < n) (hj : n ≤ 2 * X + 2) (ho : n % 2 = 0) :
      clippedLog b n = 0 := by
    have hn : ¬n.Prime := by
      intro h
      rcases h.eq_two_or_odd with h2 | h2 <;> omega
    rw [clippedLog_eq hx hb he hi hj, if_neg hn]
  rw [parityResidual_eq (oddPart_coprime s) h8]
  · unfold TwinPrimorialResidual.pair sharedBitSum
    congr 1
    refine sum_congr rfl fun n hn => ?_
    dsimp only
    rw [mul_assoc, clipped_tensor h3 hb he hac hn, mul_left_comm]
  · intro n hn ho
    obtain ⟨hi, hj⟩ := mem_Ioc.mp hn
    rw [hz n hi (by omega) ho, mul_zero]
  · intro n hn ho
    obtain ⟨hi, hj⟩ := mem_Ioc.mp hn
    exact hz _ (by omega) (by omega) (by omega)

/-- Both realizations retain the entire signed statistic including its normalization. -/
theorem signed_tensor_eq {X a c : ℕ} {s : Finset OddPrime} {b : ℕ → ℝ} {e : ℝ}
    (hx : 1 < X) (hq : wheel s ^ 4 ≤ X) (hb : RowError X b e) (he : 8 * e ≤ Real.log X)
    (hac : a ≠ c) :
    signedWheel X s b = sharedLabelSum X a c pairLog / X ∧
    signedWheel X s b = sharedBitSum X a c pairLog / X := by
  rw [sharedLabelSum_eq, and_self]
  simpa only [signedWheel, one_mul] using
    weighted_signed_tensor hx hq hb he hac (fun _ => 1)

/-- Preserve the exact excess over the rank-count lower bound. -/
theorem signed_tensor_split {X a c : ℕ} {s : Finset OddPrime} {b : ℕ → ℝ} {e : ℝ}
    (hx : 1 < X) (hq : wheel s ^ 4 ≤ X) (hb : RowError X b e) (he : 8 * e ≤ Real.log X)
    (hac : a ≠ c) :
    signedWheel X s b = onePair X * (excess X a c : ℝ) +
      sharedBitSum X a c (fun n => pairLog n - (Real.log X)^2) / X := by
  have h3 := (wheel_room hq).1
  rw [(signed_tensor_eq hx hq hb he hac).2, ← bit_count h3 hac]
  simp only [sharedBitSum_eq h3 hac, sum_sub_distrib, sum_const, nsmul_eq_mul, onePair]
  ring

/-- Every common site lies strictly above the lower endpoint of the block. -/
theorem bit_surplus_pos {X a c : ℕ} (hx : 3 ≤ X) (hac : a ≠ c) (hr : 0 < excess X a c) :
    0 < sharedBitSum X a c (fun n => pairLog n - (Real.log X)^2) / X := by
  rw [sharedBitSum_eq hx hac]
  rw [excess_eq hx hac] at hr
  change 0 < (twinsIn X).card at hr
  have hX : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have h0 := zero_lt_one.trans hX
  apply div_pos _ h0
  refine Finset.sum_pos ?_ (card_pos.mp hr)
  intro n hn
  have hn' : X < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have h1 := Real.log_lt_log h0 (show (X : ℝ) < n by exact_mod_cast hn')
  have h2 := Real.log_lt_log h0 (show (X : ℝ) < (↑(n + 2 : ℕ) : ℝ) by
    exact_mod_cast (show X < n + 2 by omega))
  have hl := Real.log_pos hX
  rw [sub_pos, pairLog, sq]
  exact (mul_lt_mul_of_pos_right h1 hl).trans (mul_lt_mul_of_pos_left h2 (hl.trans h1))

/-- Direct tensor refinement of signed_gap. The zero branch has exactly
the dummy-adjusted rank equality and no wire loss. In the positive branch
even the full rank-count lower bound is strict. -/
theorem signed_gap_tensor {X a c : ℕ} {s : Finset OddPrime} {b : ℕ → ℝ} {e : ℝ}
    (hx : 1 < X) (hq : wheel s ^ 4 ≤ X) (hb : RowError X b e) (he : 8 * e ≤ Real.log X)
    (hac : a ≠ c) :
    (signedWheel X s b = 0 ∧
      labelRank X a + labelRank X c = jointRank X a c + 1 ∧ wireExcess X a c = 0) ∨
    (jointRank X a c + 1 < labelRank X a + labelRank X c ∧ 0 < wireExcess X a c ∧
      onePair X ≤ onePair X * (excess X a c : ℝ) ∧
      onePair X * (excess X a c : ℝ) < signedWheel X s b) := by
  have h3 := (wheel_room hq).1
  have hw := signedWheel_eq hx hq hb he
  have ht : onePair X ≤ signedWheel X s b ↔ 0 < TwinDelta.delta X := by
    rw [hw]
    exact threshold_iff hx
  rcases signed_gap hx hq hb he with hz | hpos
  · have hzero : TwinDelta.delta X = 0 := by
      by_contra hn
      have h := ht.mpr (Nat.pos_of_ne_zero hn)
      rw [hz] at h
      exact (onePair_pos hx).not_ge h
    left
    refine ⟨hz, ?_, ?_⟩
    · rw [label_count h3 hac, hzero, Nat.add_zero]
    · change (twinsIn X).card = 0 at hzero
      rw [← bit_log h3 hac, sharedBitSum_eq h3 hac, card_eq_zero.mp hzero,
        sum_empty, mul_zero]
  · have hd := ht.mp hpos
    have hr : 0 < excess X a c := by
      rw [excess_eq h3 hac]
      exact hd
    right
    refine ⟨(label_strict_iff h3 hac).mpr hd, (same_support h3 hac).mpr hr, ?_, ?_⟩
    · exact le_mul_of_one_le_right (onePair_pos hx).le
        (by exact_mod_cast (show 1 ≤ excess X a c from hr))
    · rw [signed_tensor_split hx hq hb he hac]
      exact lt_add_of_pos_right _ (bit_surplus_pos h3 hac hr)

/-- The smooth spectral row supplies the identity uniformly over wheels
and distinct omissions on every sufficiently large block. -/
theorem band_tensor_eventually :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, wheel s ^ 4 ≤ X →
      ∀ a c : ℕ, a ≠ c →
        signedWheel X s (band X) = sharedLabelSum X a c pairLog / X ∧
        signedWheel X s (band X) = sharedBitSum X a c pairLog / X := by
  filter_upwards [band_signed_eventually] with X hX
  intro s hs a c hac
  rw [sharedLabelSum_eq, bit_pair (wheel_room hs).1 hac, and_self]
  exact hX s hs

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.bit_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bit_pair

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.clipped_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clipped_tensor

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.weighted_signed_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_signed_tensor

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_tensor_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_tensor_eq

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_tensor_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_tensor_split

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.bit_surplus_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bit_surplus_pos

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.signed_gap_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_gap_tensor

/-- info: 'RiemannResearch.Analysis.PrimorialProjection.band_tensor_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_tensor_eventually

end RiemannResearch.Analysis.PrimorialProjection
