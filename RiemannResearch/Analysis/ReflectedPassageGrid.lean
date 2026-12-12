import RiemannResearch.Analysis.ReflectedPassageVariance
import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite grid for the response of the reflected passage

The mean minimizes squared error under its own tilted measure.
The displacement is in [0,1/2], so increasing the tilt by at most one
can increase the variance by a factor of at most exp(1/2).
This allows sampling at the integer part of the physical tilt. For each
fixed ceiling C the test uses at most 1 + C log N values, independent of
the number of rows.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- Exact squared loss at an arbitrary center. -/
theorem edgeTiltVariance_loss (order : RowOrder) (n : ℕ) {T τ : ℝ}
    (hN : 0 < Ncount 0 T) (hτ : 0 ≤ τ) (m : ℝ) :
    (∑ c : Copies T, Real.exp (τ * passageDisplacement order n c.1.1) *
      (passageDisplacement order n c.1.1 - m)^2) / edgePartition order n T τ =
    edgeTiltVariance order n T τ + (edgeTiltMean order n T τ - m)^2 := by
  let d (c : Copies T) := passageDisplacement order n c.1.1
  let w (c : Copies T) := Real.exp (τ * d c)
  let Z := edgePartition order n T τ
  let A := ∑ c, w c * d c
  let B := ∑ c, w c * d c * d c
  have hZ : 0 < Z := (Nat.cast_pos.mpr hN : (0:ℝ) < Ncount 0 T).trans_le
    (count_le_edgePartition order n T hτ)
  have hs : (∑ c, w c * (d c - m)^2) = B - 2*m*A + m^2*Z := by
    change _ = (∑ c, w c * d c * d c) - 2*m*(∑ c, w c * d c) + m^2*(∑ c, w c)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  change (∑ c, w c * (d c - m)^2) / Z = B/Z - (A/Z)^2 + (A/Z - m)^2
  rw [hs]
  field_simp
  ring

/-- The comparison is one-sided and uses only half the step length
in the exponent, since the normalizing sum is increasing. -/
theorem edgeTiltVariance_step (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T s t : ℝ} (hN : 0 < Ncount 0 T) (hs : 0 ≤ s) (hst : s ≤ t) (hstep : t ≤ s + 1) :
    edgeTiltVariance order n T t ≤ Real.exp (1/2) * edgeTiltVariance order n T s := by
  let d (c : Copies T) := passageDisplacement order n c.1.1
  let m := edgeTiltMean order n T s
  let B (v : ℝ) := ∑ c, Real.exp (v * d c) * (d c - m)^2
  let Z := edgePartition order n T
  have hZ : 0 < Z s := (Nat.cast_pos.mpr hN : (0:ℝ) < Ncount 0 T).trans_le
    (count_le_edgePartition order n T hs)
  have hZ' : Z s ≤ Z t := by
    unfold Z edgePartition
    exact Finset.sum_le_sum fun _ _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hst (passageDisplacement_nonneg _ _ _))
  have hB : B t ≤ Real.exp (1/2) * B s := by
    unfold B
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    have hd : d c ≤ 1/2 := (passageDisplacement_le order hn _).trans (displacement_lt_half c.1.2).le
    have ha : t * d c ≤ 1/2 + s * d c := by
      have hm := mul_le_mul_of_nonneg_right hstep (passageDisplacement_nonneg order n c.1.1)
      change t * d c ≤ (s + 1)*d c at hm
      linarith only [hm,hd]
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sq_nonneg _)
  calc
    _ ≤ edgeTiltVariance order n T t + (edgeTiltMean order n T t - m)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = B t / Z t := (edgeTiltVariance_loss order n hN (hs.trans hst) m).symm
    _ ≤ B t / Z s := div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => by positivity) hZ hZ'
    _ ≤ (Real.exp (1/2) * B s) / Z s := div_le_div_of_nonneg_right hB hZ.le
    _ = _ := by
      rw [edgeTiltVariance_centered order n hN s, mul_div_assoc]

/-- Failure of RH forces a violation on a finite integer grid at every
sufficiently high cutoff for some fixed C. -/
theorem integer_variance_iff_RH (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) (v : ℝ → ℝ) (r : ℝ)
    (hv : ∀ᶠ T : ℝ in atTop, 0 ≤ v T ∧ v T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T)) :
    (∀ C : ℕ, 2 < C → ∃ᶠ T : ℝ in atTop, ∀ j : ℕ,
      ⌊v T⌋₊ ≤ j → (j : ℝ) < C * Real.log (Ncount 0 T) →
      (C : ℝ)^2 * Real.log (Ncount 0 T) * edgeTiltVariance order (n T) T j ≤ 1) ↔
        RiemannHypothesis := by
  constructor
  · intro h
    rw [← maximalDisplacement_eq_zero_iff_RH]
    by_contra hne
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg (Ne.symm hne)
    let E := Real.exp (1/2)
    have hE : 0 < E := Real.exp_pos _
    obtain ⟨C,hC⟩ := exists_nat_gt (max 2 ((E+1) / maximalDisplacement))
    obtain ⟨h2,hbig⟩ := max_lt_iff.mp hC
    have hD : E < (C:ℝ) * maximalDisplacement - 1 := by
      linarith only [(div_lt_iff₀ hd).mp hbig]
    have hs := eventually_rational_variance_spike order hn v r hv h2 hE.le hD
    have haux := (hn.eventually_gt_atTop 0).and (hv.and (eventually_count_pos.and
      ((eventually_gt_atTop (1:ℝ)).and ((tendsto_height_div_count.eventually
        (gt_mem_nhds zero_lt_one)).and hs))))
    obtain ⟨T,hT,hi,hvT,hN,ht,hcount,q,hq,hq',hlarge⟩ :=
      ((h C (by exact_mod_cast h2)).and_eventually haux).exists
    let L := Real.log (Ncount 0 T)
    have hL : 0 < L := Real.log_pos (ht.trans ((div_lt_one (Nat.cast_pos.mpr hN)).mp hcount))
    have hlo : v T < q * L := (div_lt_iff₀ hL).mp hq
    have hhi : q * L < C * L := mul_lt_mul_of_pos_right hq' hL
    let j := ⌊(q:ℝ) * L⌋₊
    have hj : (j : ℝ) ≤ q * L := Nat.floor_le (hvT.1.trans hlo.le)
    have hsmall := hT j (Nat.floor_mono hlo.le) (hj.trans_lt hhi)
    have hbound := edgeTiltVariance_step order hi hN (Nat.cast_nonneg _) hj
      (Nat.lt_floor_add_one ((q:ℝ) * L)).le
    apply lt_irrefl E
    calc
      E < (C:ℝ)^2 * L * edgeTiltVariance order (n T) T (q * L) := hlarge
      _ ≤ (C:ℝ)^2 * L * (E * edgeTiltVariance order (n T) T j) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = E * ((C:ℝ)^2 * L * edgeTiltVariance order (n T) T j) := by ring
      _ ≤ E := mul_le_of_le_one_right hE.le hsmall
  · intro h C _
    apply Eventually.frequently
    filter_upwards [hn.eventually_gt_atTop 0] with T hi j _ _
    have hz (c : Copies T) : passageDisplacement order (n T) c.1.1 = 0 :=
      le_antisymm (((passageDisplacement_le order hi _).trans
        (displacement_le_maximal c.1.2)).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h))
        (passageDisplacement_nonneg _ _ _)
    simp only [edgeTiltVariance, edgeTiltMean, hz, mul_zero, Finset.sum_const_zero, zero_div,
      sq, sub_self]
    exact zero_le_one

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
