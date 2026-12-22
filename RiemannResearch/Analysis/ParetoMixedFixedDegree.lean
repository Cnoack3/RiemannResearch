import RiemannResearch.Analysis.ParetoMixed
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed degrees in the signed Pareto test

Source: user-provided question about taking k = 2 before sending T to infinity.
The degree is the index of PrimeMultiplicity.window. The finite lower bound
counts only pairs in a common unit interval. We retain all analytic orders.
Under RH every fixed degree fails eventually, even if the roots are simple.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.ParetoMixed
open ActualZeroOrdinate PrimeMultiplicity

private theorem single_lower {a d : ℝ} (ha : 1 ≤ a) (hd : d ^ 2 ≤ 1) :
    1 ≤ 2 * kernel a d := by
  have hp : 0 < a := by linarith
  rw [kernel, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith

theorem unit_kernel_lower (k : ℕ) {d : ℝ} (hd : d ^ 2 ≤ 1) :
    1 ≤ 2 ^ (k + 1) * (window k d * kernel 1 d) := by
  induction k with
  | zero => simpa [window] using single_lower (a := 1) le_rfl hd
  | succ k ih =>
    have h := single_lower (width_bounds (k+1)).1.le hd
    rw [window, pow_succ _ (k+1)]
    nlinarith only [mul_le_mul ih h zero_le_one (zero_le_one.trans ih)]

def bin (T : ℝ) (j : ℕ) : Finset ℂ :=
  (cutoff T).filter fun z => ⌊z.im⌋₊ = j

def mass (T : ℝ) (j : ℕ) : ℝ := ∑ z ∈ bin T j, (zeroMult z : ℝ)

private theorem bin_partition (T : ℝ) (f : ℂ → ℝ) :
    (∑ j ∈ Finset.range (⌊T⌋₊ + 1), ∑ z ∈ bin T j, f z) = ∑ z ∈ cutoff T, f z := by
  simp only [bin, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hm : ⌊z.im⌋₊ ∈ Finset.range (⌊T⌋₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (mem_cutoff.mp hz).2.2))
  simp [hm]

private theorem gap_sq {T : ℝ} {j : ℕ} {z w : ℂ} (hz : z ∈ bin T j)
    (hw : w ∈ bin T j) : (z.im - w.im) ^ 2 ≤ 1 := by
  obtain ⟨hz', ez⟩ := Finset.mem_filter.mp hz
  obtain ⟨hw', ew⟩ := Finset.mem_filter.mp hw
  have lz := Nat.floor_le (mem_cutoff.mp hz').2.1.le
  have lw := Nat.floor_le (mem_cutoff.mp hw').2.1.le
  have uz := Nat.lt_floor_add_one z.im
  have uw := Nat.lt_floor_add_one w.im
  rw [ez] at lz uz
  rw [ew] at lw uw
  nlinarith [mul_nonneg (show 0 ≤ 1 - (z.im - w.im) by linarith)
    (show 0 ≤ 1 + (z.im - w.im) by linarith)]

theorem mass_le_row (rh : RiemannHypothesis) (k : ℕ) {T : ℝ} {j : ℕ} {z : ℂ}
    (hz : z ∈ bin T j) : mass T j ≤ 2^(k+1) * row k 1 z.im := by
  classical
  let g : {w // w ∈ bin T j} → NontrivialZero :=
    fun w => ⟨w.val, (mem_cutoff.mp (Finset.mem_filter.mp w.property).1).1⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun u : NontrivialZero => u.val) h)
  have hs := row_sum rh k (by norm_num : (1 : ℝ)/2 < 1) (width_bounds k).1 z.im
  have hu := hs.summable.sum_le_tsum ((bin T j).attach.image g)
    (fun w _ => term_nonneg _ _ _ _)
  rw [hs.tsum_eq, Finset.sum_image hg.injOn] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^(k+1)))
  rw [mass, ← Finset.sum_attach (bin T j) (fun w => (zeroMult w : ℝ)), Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have h := mul_le_mul_of_nonneg_left (unit_kernel_lower k (gap_sq hz w.property))
    (Nat.cast_nonneg (α := ℝ) (zeroMult w.val))
  change (zeroMult w.val : ℝ) ≤ 2^(k+1) * ((zeroMult w.val : ℝ) *
    window k (z.im - w.val.im) * kernel 1 (z.im - w.val.im))
  linarith only [h]

theorem bin_square_bound (rh : RiemannHypothesis) (k : ℕ) (T : ℝ) :
    ∑ j ∈ Finset.range (⌊T⌋₊ + 1), mass T j ^ 2 ≤ 2^(k+1) * energy k T := by
  unfold energy realSum
  rw [← bin_partition, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sq, show mass T j * mass T j =
      (∑ z ∈ bin T j, (zeroMult z : ℝ)) * mass T j from rfl,
      Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  dsimp only
  rw [mul_left_comm ((2 : ℝ)^(k+1))]
  exact mul_le_mul_of_nonneg_left (mass_le_row rh k hz) (Nat.cast_nonneg _)

/-- The square completion uses a free level. Optimizing at N divided by the
number of unit intervals gives the usual occupancy lower bound. -/
theorem occupancy_bound (rh : RiemannHypothesis) (k : ℕ) (T c : ℝ) :
    2*c*(Ncount 0 T : ℝ) - (⌊T⌋₊ + 1 : ℝ)*c^2 ≤
      2^(k+1) * (A k T - M k T) := by
  have hs : (∑ j ∈ Finset.range (⌊T⌋₊ + 1), mass T j) = (Ncount 0 T : ℝ) := by
    unfold mass
    rw [bin_partition, count_eq_sum, Nat.cast_sum]
  rw [energy_eq]
  refine le_trans ?_ (bin_square_bound rh k T)
  have ht : ∑ j ∈ Finset.range (⌊T⌋₊ + 1), (2*c*mass T j - c^2) ≤
      ∑ j ∈ Finset.range (⌊T⌋₊ + 1), mass T j ^ 2 :=
    Finset.sum_le_sum fun j _ => by linarith [sq_nonneg (mass T j - c)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at ht
  simpa only [Nat.cast_add, Nat.cast_one] using ht

/-- For every fixed degree, the gap from the baseline exceeds any fixed
multiple of the number of occurrences at all sufficiently large heights. -/
theorem fixed_degree (rh : RiemannHypothesis) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, b * (Ncount 0 T : ℝ) < A k T - M k T := by
  let p : ℝ := 2^(k+1)
  let c := p*b
  have hp : 0 < p := by unfold p; positivity
  have hc : 0 < c := mul_pos hp hb
  filter_upwards [tendsto_height_div_count.eventually (gt_mem_nhds
      (by positivity : (0:ℝ) < 1/(2*c))), eventually_gt_atTop (1:ℝ), eventually_count_pos]
    with T h hT hn
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  have he := (div_lt_div_iff₀ hn' (by positivity : 0 < 2*c)).mp h
  have hf : (⌊T⌋₊ : ℝ) + 1 ≤ 2*T := by
    linarith [Nat.floor_le (show 0 ≤ T by linarith)]
  have hsmall : ((⌊T⌋₊ : ℝ)+1)*c < (Ncount 0 T : ℝ) := by
    linarith only [he, mul_le_mul_of_nonneg_right hf hc.le]
  have hbound := occupancy_bound rh k T c
  change _ ≤ p * _ at hbound
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [← mul_assoc p]
  change c * _ < _
  linarith only [hbound, mul_lt_mul_of_pos_right hsmall hc]

theorem eventually_reverse (rh : RiemannHypothesis) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, M k T < A k T - (Ncount 0 T : ℝ) - 2 := by
  filter_upwards [fixed_degree rh k (by norm_num : (0:ℝ) < 3), eventually_count_pos]
    with T he hn
  have hm : (1:ℝ) ≤ (Ncount 0 T : ℝ) := by exact_mod_cast (show 1 ≤ Ncount 0 T from hn)
  linarith

theorem one_cannot_pass (rh : RiemannHypothesis) :
    ¬ (∃ᶠ T : ℝ in atTop, Pass 1 T) := by
  intro h
  obtain ⟨T, hT, hR⟩ := (h.and_eventually (eventually_reverse rh 1)).exists
  exact (not_lt_of_ge hR.le) hT

theorem two_cannot_pass (rh : RiemannHypothesis) :
    ¬ (∃ᶠ T : ℝ in atTop, Pass 2 T) := by
  intro h
  obtain ⟨T, hT, hR⟩ := (h.and_eventually (eventually_reverse rh 2)).exists
  exact (not_lt_of_ge hR.le) hT

/--
info: 'RiemannResearch.Analysis.ParetoMixed.two_cannot_pass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_cannot_pass

end RiemannResearch.Analysis.ParetoMixed
