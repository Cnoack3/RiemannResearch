import RiemannResearch.Analysis.RunPrimeEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two readings of the marked edge at the same level

Subtracting the two log CDFs cancels the entire floored survivor count.
The secant is trapped between the two tilted means by the two orientations
of relative entropy. This retains the prime exponent at large tilt even
when the difference of the two tilts tends to zero arbitrarily fast.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

def edgeSecant (order : RowOrder) (n : ℕ) (T a b s : ℝ) : ℝ :=
  (Real.log (flooredEdgeCDF order n T a s) -
    Real.log (flooredEdgeCDF order n T b s)) / (b - a)

private theorem edge_secant_pos (order : RowOrder) (n : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) (a : ℝ) : 0 < edgePartition order n T a := by
  obtain ⟨i⟩ : Nonempty (Copies T) := Fintype.card_pos_iff.mp (by rw [card_copies]; exact hN)
  exact (Real.exp_pos _).trans_le (edgePartition_ge_weight order n a i.1.2)

/-- Exact cancellation, including an empty event and arbitrary real tilts. -/
theorem edgeSecant_eq (order : RowOrder) {n : ℕ} (hn : 0 < n) {T s : ℝ}
    (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold n 0) (a b : ℝ) :
    edgeSecant order n T a b s =
      (Real.log (edgePartition order n T b) - Real.log (edgePartition order n T a)) /
        (b - a) := by
  let C := ∑ i : Copies T, if markedOriginScore order n i.1.1 ≤ s then (1 : ℝ) else 0
  have h (t : ℝ) : Real.log (flooredEdgeCDF order n T t s) =
      Real.log (max 1 C) - Real.log (edgePartition order n T t) := by
    have hZ := edge_secant_pos order n hN t
    have hC : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
    rw [flooredEdgeCDF, tiltedOriginCDF_eq order hn T t hs, ← Real.log_div hC.ne' hZ.ne']
    congr 1
    change max (1 / edgePartition order n T t) (C / edgePartition order n T t) =
      max 1 C / edgePartition order n T t
    rcases le_total C 1 with hc | hc
    · rw [max_eq_left (div_le_div_of_nonneg_right hc hZ.le), max_eq_left hc]
    · rw [max_eq_right (div_le_div_of_nonneg_right hc hZ.le), max_eq_right hc]
  rw [edgeSecant, h a, h b]
  ring

/-- Relative entropy of the tilt at a with respect to the tilt at b,
expanded as the sum of nonnegative supporting-line remainders. -/
def edgeRelativeEntropy (order : RowOrder) (n : ℕ) (T a b : ℝ) : ℝ :=
  let Z := edgePartition order n T
  let d (i : Copies T) := passageDisplacement order n i.1.1
  (∑ i, (Real.exp (b * d i) * (Z a / Z b) -
    Real.exp (a * d i) * ((b - a) * d i - (Real.log (Z b) - Real.log (Z a)) + 1))) / Z a

theorem edgeRelativeEntropy_nonneg (order : RowOrder) (n : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) (a b : ℝ) :
    0 ≤ edgeRelativeEntropy order n T a b := by
  have ha := edge_secant_pos order n hN a
  have hb := edge_secant_pos order n hN b
  apply div_nonneg _ ha.le
  apply Finset.sum_nonneg
  intro i _
  apply sub_nonneg.mpr
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq
  let d := passageDisplacement order n i.1.1
  let Z := edgePartition order n T
  rw [← Real.exp_add, show a * d + ((b - a) * d - (Real.log (Z b) - Real.log (Z a))) =
    b * d + (Real.log (Z a) - Real.log (Z b)) by ring, Real.exp_add, Real.exp_sub,
    Real.exp_log ha, Real.exp_log hb]

theorem edgeRelativeEntropy_eq (order : RowOrder) (n : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) (a b : ℝ) :
    edgeRelativeEntropy order n T a b =
      Real.log (edgePartition order n T b) - Real.log (edgePartition order n T a) -
        (b - a) * edgeTiltMean order n T a := by
  let d (i : Copies T) := passageDisplacement order n i.1.1
  let w (t : ℝ) (i : Copies T) := Real.exp (t * d i)
  let Z := edgePartition order n T
  let A := ∑ i, w a i * d i
  let L := Real.log (Z b) - Real.log (Z a)
  have ha : 0 < Z a := edge_secant_pos order n hN a
  have hb : 0 < Z b := edge_secant_pos order n hN b
  have hsum : (∑ i, w a i * ((b - a) * d i - L + 1)) =
      (b - a) * A + (1 - L) * Z a := by
    change _ = (b - a) * (∑ i, w a i * d i) + (1 - L) * (∑ i, w a i)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∑ i, (w b i * (Z a / Z b) - w a i * ((b - a) * d i - L + 1))) / Z a =
    L - (b - a) * (A / Z a)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  change (Z b * (Z a / Z b) - ((b - a) * A + (1 - L) * Z a)) / Z a = _
  field_simp
  ring

theorem edgeSecant_bounds (order : RowOrder) {n : ℕ} (hn : 0 < n) {T s a b : ℝ}
    (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold n 0) (hab : a < b) :
    edgeTiltMean order n T a ≤ edgeSecant order n T a b s ∧
    edgeSecant order n T a b s ≤ edgeTiltMean order n T b := by
  have h := edgeRelativeEntropy_nonneg order n hN a b
  have h' := edgeRelativeEntropy_nonneg order n hN b a
  rw [edgeRelativeEntropy_eq order n hN] at h h'
  rw [edgeSecant_eq order hn hN hs, le_div_iff₀ (sub_pos.mpr hab),
    div_le_iff₀ (sub_pos.mpr hab)]
  constructor <;> linarith only [h, h']

/-- The lower tilt is superlogarithmic. The spacing can tend to zero,
stay bounded, or grow without restriction. The observation level may move. -/
theorem edgeSecant_prime_limit (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {b s : ℝ → ℝ} (hb : ∀ᶠ T : ℝ in atTop, u T * Real.log (Ncount 0 T) < b T)
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (n T) 0) :
    Tendsto (fun T => edgeSecant order (n T) T (u T * Real.log (Ncount 0 T)) (b T) (s T))
      atTop (𝓝 PrimeRuns.primeTailExponent) := by
  rw [PrimeRuns.primeTailExponent_eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (edgeTiltMean_maximal order hn hu)
    (tendsto_const_nhds (x := maximalDisplacement))
  · filter_upwards [hn.eventually_gt_atTop 0, eventually_count_pos, hb, hs] with T hi hN ht h
    exact (edgeSecant_bounds order hi hN h ht).1
  · filter_upwards [hn.eventually_gt_atTop 0, eventually_count_pos, hb, hs,
      hu.eventually_gt_atTop 0] with T hi hN ht h huT
    have h1 : (1 : ℝ) ≤ Ncount 0 T := by exact_mod_cast (show 1 ≤ Ncount 0 T from hN)
    have h0 := (mul_nonneg huT.le (Real.log_nonneg h1)).trans ht.le
    exact (edgeSecant_bounds order hi hN h ht).2.trans (edgeTiltMean_le_maximal order hi hN h0)

/-- Only the upper tilt needs to stay in the Ingham window. -/
theorem edgeSecant_ingham (order : RowOrder) {n : ℝ → ℕ}
    (hn : ∀ᶠ T in atTop, 0 < n T) {a b s : ℝ → ℝ} (r : ℝ)
    (hb : ∀ᶠ T : ℝ in atTop, 0 ≤ b T ∧ b T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T))
    (hab : ∀ᶠ T : ℝ in atTop, a T < b T)
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (n T) 0) :
    Tendsto (fun T => edgeSecant order (n T) T (a T) (b T) (s T)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (edgeTiltMean_ingham order hn b r hb)
  · filter_upwards [hn, eventually_count_pos, hab, hs] with T hi hN ht h
    exact (edgeTiltMean_nonneg _ _ _ _).trans (edgeSecant_bounds order hi hN h ht).1
  · filter_upwards [hn, eventually_count_pos, hab, hs] with T hi hN ht h
    exact (edgeSecant_bounds order hi hN h ht).2

/-- At unit separation the raw ratio has a nonzero finite limit, even
when both marked CDFs go to zero. No ordinary Airy law is required. -/
theorem edgeRatio_prime_limit (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {s : ℝ → ℝ} (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (n T) 0) :
    Tendsto (fun T => flooredEdgeCDF order (n T) T (u T * Real.log (Ncount 0 T)) (s T) /
      flooredEdgeCDF order (n T) T (u T * Real.log (Ncount 0 T) + 1) (s T))
      atTop (𝓝 (Real.exp PrimeRuns.primeTailExponent)) := by
  have h := edgeSecant_prime_limit order hn hu
    (b := fun T => u T * Real.log (Ncount 0 T) + 1)
    (Eventually.of_forall fun _ => lt_add_one _) hs
  apply ((Real.continuous_exp.tendsto _).comp h).congr'
  filter_upwards [eventually_count_pos] with T hN
  have hp (a : ℝ) : 0 < flooredEdgeCDF order (n T) T a (s T) :=
    (one_div_pos.mpr (edge_secant_pos order (n T) hN a)).trans_le (le_max_left _ _)
  rw [Function.comp_apply, edgeSecant, add_sub_cancel_left, div_one, Real.exp_sub,
    Real.exp_log (hp _), Real.exp_log (hp _)]

theorem edgeRatio_one_iff_RH (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {s : ℝ → ℝ} (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (n T) 0) :
    Tendsto (fun T => flooredEdgeCDF order (n T) T (u T * Real.log (Ncount 0 T)) (s T) /
      flooredEdgeCDF order (n T) T (u T * Real.log (Ncount 0 T) + 1) (s T))
      atTop (𝓝 1) ↔ RiemannHypothesis := by
  have h := edgeRatio_prime_limit order hn hu hs
  constructor
  · intro h1
    apply PrimeRuns.primeTailExponent_zero_iff_RH.mp
    have he := congrArg Real.log (tendsto_nhds_unique h h1)
    rwa [Real.log_exp, Real.log_one] at he
  · intro hr
    rwa [PrimeRuns.primeTailExponent_zero_iff_RH.mpr hr, Real.exp_zero] at h

#print axioms edgeRatio_prime_limit
#print axioms edgeRatio_one_iff_RH
#print axioms edgeSecant_eq
#print axioms edgeRelativeEntropy_eq
#print axioms edgeSecant_bounds
#print axioms edgeSecant_prime_limit
#print axioms edgeSecant_ingham

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
