import RiemannResearch.Analysis.ReflectedPassageEdgeTail
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageOrigin
import RiemannResearch.Analysis.ReflectedPassagePrimeRows
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.SharedPrimeArrayPassage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-!
# Moving thresholds and excess moments at the reflected passage origin

The finite comparison uses actual occurrences, including multiplicities.
The weak soft-edge limit and the absolute two-occurrence comparison have
different quantifiers. None of the equivalences below assumes a limit law.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

theorem passageEdgeTail_antitone (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T a b : ℝ} (hN : 0 < Ncount 0 T) (ha : 0 ≤ a) (hab : a ≤ b) :
    passageEdgeTail order n T b ≤ passageEdgeTail order n T a := by
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < Ncount 0 T)).mp
  rw [passageEdgeTail_mul_count order hn hN (ha.trans hab),
    passageEdgeTail_mul_count order hn hN ha, passageStripCount, passageStripCount]
  apply realSum_mono
  intro ρ _
  by_cases h : b < passageDisplacement order n ρ
  · rw [if_pos h, if_pos (hab.trans_lt h)]
  · rw [if_neg h]
    split_ifs <;> norm_num

/-- Any eventually nonnegative strip shrinking to zero is admissible,
even if it depends on the same height as the row count. -/
theorem cofinal_moving_edgeTail_iff_RH (order : RowOrder) (n : ℝ → ℕ)
    (hn : Tendsto n atTop atTop) (a : ℝ → ℝ) (ha : ∀ᶠ T in atTop, 0 ≤ a T)
    (ha0 : Tendsto a atTop (𝓝 0)) :
    (∃ᶠ T : ℝ in atTop, passageEdgeTail order (n T) T (a T) < 2 / (Ncount 0 T : ℝ)) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_passageEdgeTail_iff_RH order n hn).mp
    apply (cofinal_passageEdgeTail_iff_strip order n hn (le_refl 0)).mpr
    intro H ρ hρ
    by_contra! hd
    let b := |ρ.re - 1 / 2| / 2
    have hb : 0 < b := half_pos hd
    have hsmall : ∃ᶠ T : ℝ in atTop,
        passageEdgeTail order (n T) T b < 2 / (Ncount 0 T : ℝ) := by
      apply (h.and_eventually ((hn.eventually_gt_atTop 0).and
        (eventually_count_pos.and (ha.and (ha0.eventually (gt_mem_nhds hb)))))).mono
      rintro T ⟨ht, hi, hN, hpos, hlt⟩
      exact (passageEdgeTail_antitone order hi hN hpos (le_of_lt hlt)).trans_lt ht
    exact (not_le_of_gt (half_lt_self hd))
      ((cofinal_passageEdgeTail_iff_strip order n hn hb.le).mp hsmall H ρ hρ)
  · intro h
    have htail := (cofinal_passageEdgeTail_iff_RH order n hn).mpr h
    apply (htail.and_eventually ((hn.eventually_gt_atTop 0).and
      (eventually_count_pos.and ha))).mono
    rintro T ⟨ht, hi, hN, hpos⟩
    exact (passageEdgeTail_antitone order hi hN le_rfl hpos).trans_lt ht

def edgeScale (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1/6 : ℝ) * Real.sqrt 2 * Real.sqrt (n^3 : ℕ)

theorem edgeScale_pos {n : ℕ} (hn : 0 < n) : 0 < edgeScale n := by
  unfold edgeScale
  positivity

/-- Adding B units of uncentered scale raises the raw cap by a factor 1+B. -/
theorem edgeThreshold_buffer (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    passageEdgeThreshold n (Real.log (1+B) / logCell (n^3) n 0) =
      passageEdgeThreshold n 0 + B * edgeScale n := by
  rw [passageEdgeThreshold, div_mul_cancel₀ _ (cubicTopLog_pos n).ne',
    Real.exp_log (by positivity), passageEdgeThreshold, zero_mul, Real.exp_zero, edgeScale]
  ring

theorem cofinal_buffered_edgeTail_iff_RH (order : RowOrder) (n : ℝ → ℕ)
    (hn : Tendsto n atTop atTop) {B : ℝ} (hB : 0 ≤ B) :
    (∃ᶠ T : ℝ in atTop, passageEdgeTail order (n T) T
      (Real.log (1+B) / logCell ((n T)^3) (n T) 0) < 2 / (Ncount 0 T : ℝ)) ↔
      RiemannHypothesis := by
  apply cofinal_moving_edgeTail_iff_RH order n hn
  · exact Eventually.of_forall fun T =>
      div_nonneg (Real.log_nonneg (by linarith)) (cubicTopLog_pos _).le
  · exact tendsto_const_nhds.div_atTop (reflectedTopLog_tendsto_atTop.comp hn)

def edgeExcess (order : RowOrder) (n : ℕ) (ρ : ℂ) : ℝ :=
  max 0 ((field .pareto order n (n^3) (ρ.re-1/2) ρ.im 0 0 - passageEdgeThreshold n 0) /
    edgeScale n)

/-- Sum over all copies, equivalently N times the empirical p-th moment. -/
def edgeExcessMoment (order : RowOrder) (n : ℕ) (T p : ℝ) : ℝ :=
  realSum T fun ρ => (edgeExcess order n ρ) ^ p

theorem edgeExcess_gt_iff (order : RowOrder) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hB : 0 ≤ B) (ρ : ℂ) :
    B < edgeExcess order n ρ ↔
      Real.log (1+B) / logCell (n^3) n 0 < passageDisplacement order n ρ := by
  rw [← passageEdge_exceeds_iff order hn
    (div_nonneg (Real.log_nonneg (by linarith : 1 ≤ 1+B)) (cubicTopLog_pos _).le),
    edgeThreshold_buffer n hB, edgeExcess, lt_max_iff, or_iff_right (not_lt.mpr hB),
    lt_div_iff₀ (edgeScale_pos hn), lt_sub_iff_add_lt, add_comm]

/-- The finite Markov comparison retains the original occurrence count. -/
theorem buffered_tail_moment_le (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T p B : ℝ} (hN : 0 < Ncount 0 T) (hp : 0 < p) (hB : 0 ≤ B) :
    passageEdgeTail order n T (Real.log (1+B) / logCell (n^3) n 0) *
        (Ncount 0 T : ℝ) * B ^ p ≤ edgeExcessMoment order n T p := by
  rw [passageEdgeTail_mul_count order hn hN
    (div_nonneg (Real.log_nonneg (by linarith)) (cubicTopLog_pos _).le),
    passageStripCount, edgeExcessMoment, realSum_eq_copies, realSum_eq_copies, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  split_ifs with h
  · rw [one_mul]
    exact Real.rpow_le_rpow hB ((edgeExcess_gt_iff order hn hB c.1.1).mpr h).le hp.le
  · rw [zero_mul]
    exact Real.rpow_nonneg (le_max_left _ _) _

theorem cofinal_edgeExcessMoment_iff_RH (order : RowOrder) (n : ℝ → ℕ)
    (hn : Tendsto n atTop atTop) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) :
    (∃ᶠ T : ℝ in atTop, edgeExcessMoment order (n T) T p ≤ C) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    obtain ⟨B,hB,hBC⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_rpow_atTop hp).eventually_gt_atTop C)).exists
    apply (cofinal_buffered_edgeTail_iff_RH order n hn hB.le).mp
    apply (h.and_eventually ((hn.eventually_gt_atTop 0).and eventually_count_pos)).mono
    rintro T ⟨ht, hi, hN⟩
    apply (lt_div_iff₀ (Nat.cast_pos.mpr hN)).mpr
    have hle := (buffered_tail_moment_le order hi hN hp hB.le).trans ht
    have hpow : 0 < B ^ p := by positivity
    apply (mul_lt_mul_iff_left₀ hpow).mp
    exact (hle.trans_lt hBC).trans (by linarith)
  · intro hrh
    have hstrip := (cofinal_passageEdgeTail_iff_strip order n hn (le_refl 0)).mp
      ((cofinal_passageEdgeTail_iff_RH order n hn).mpr hrh)
    apply Eventually.frequently
    filter_upwards [hn.eventually_gt_atTop 0] with T hi
    have hz : edgeExcessMoment order (n T) T p = 0 := by
      unfold edgeExcessMoment realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      have hle : edgeExcess order (n T) ρ ≤ 0 := by
        rw [← not_lt, edgeExcess_gt_iff order hi le_rfl]
        simpa using not_lt.mpr ((passageDisplacement_le order hi ρ).trans (hstrip T ρ hρ))
      have he := le_antisymm hle (le_max_left _ _)
      simp only [he, Real.zero_rpow hp.ne', mul_zero]
    exact hz.le.trans hC

/-- Both readings are taken on the very same occurrence. -/
def coupledOriginTail (order : RowOrder) (n : ℕ) (T B : ℝ) : ℝ :=
  (sampleLaw T (fun ρ => field .pareto order n (n^3) (ρ.re-1/2) ρ.im 0 0 -
    field .orbit order n (n^3) (ρ.re-1/2) ρ.im 0 0) : Measure ℝ).real
    (Set.Ioi (B * edgeScale n))

private theorem orbit_pareto_zero (order : RowOrder) (n : ℕ) (d γ : ℝ) :
    field .orbit order n (n^3) d γ 0 0 = field .pareto order n (n^3) 0 γ 0 0 := by
  have hrow (j : ℕ) : row .orbit (n^3) d γ j = row .pareto (n^3) 0 γ j := by
    funext t
    simp only [row, step, View.amplitude, zero_mul, Real.cosh_zero, one_mul]
  simp only [field, hrow]

theorem buffered_tail_le_coupled (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T B : ℝ} (hN : 0 < Ncount 0 T) (hB : 0 ≤ B) :
    passageEdgeTail order n T (Real.log (1+B) / logCell (n^3) n 0) ≤
      coupledOriginTail order n T B := by
  classical
  rw [passageEdgeTail, edgeThreshold_buffer n hB, coupledOriginTail,
    sampleLaw_event T hN _ _ measurableSet_Ioi, sampleLaw_event T hN _ _ measurableSet_Ioi]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro c _
  have hm : 0 < n^3 := by positivity
  have hu (d γ : ℝ) : field .orbit order n (n^3) d γ 0 0 ≤ passageEdgeThreshold n 0 := by
    rw [orbit_pareto_zero, field_origin_reflected order n (n^3) hm, passageEdgeThreshold,
      zero_mul, Real.exp_zero, mul_one]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply sub_le_sub_right
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (reflectedOrigin_critical order hn hm γ)) (Real.sqrt_nonneg _)
  simp only [Set.indicator_apply, Set.mem_Ioi]
  split_ifs with h h' h'
  · exact le_rfl
  · exact False.elim (h' (by linarith [hu (c.1.1.re-1/2) c.1.1.im]))
  · norm_num
  · exact le_rfl

theorem cofinal_coupledOriginTail_iff_RH (order : RowOrder) (n : ℝ → ℕ)
    (hn : Tendsto n atTop atTop) {B : ℝ} (hB : 0 ≤ B) :
    (∃ᶠ T : ℝ in atTop, coupledOriginTail order (n T) T B < 2 / (Ncount 0 T : ℝ)) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_buffered_edgeTail_iff_RH order n hn hB).mp
    apply (h.and_eventually ((hn.eventually_gt_atTop 0).and eventually_count_pos)).mono
    rintro T ⟨ht, hi, hN⟩
    exact (buffered_tail_le_coupled order hi hN hB).trans_lt ht
  · intro hrh
    have hstrip := (cofinal_passageEdgeTail_iff_strip order n hn (le_refl 0)).mp
      ((cofinal_passageEdgeTail_iff_RH order n hn).mpr hrh)
    apply Eventually.frequently
    filter_upwards [hn.eventually_gt_atTop 0, eventually_count_pos] with T hi hN
    rw [coupledOriginTail, sampleLaw_event T hN _ _ measurableSet_Ioi]
    apply (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hN : (0:ℝ) < Ncount 0 T)).mpr
    have hzero (c : Copies T) : c.1.1.re - 1/2 = 0 :=
      abs_nonpos_iff.mp (hstrip T c.1.1 c.1.2)
    have ht := mul_nonneg hB (edgeScale_pos hi).le
    simp only [Set.indicator_apply, Set.mem_Ioi, orbit_pareto_zero, hzero, sub_self,
      if_neg (not_lt.mpr ht), Finset.sum_const_zero]
    norm_num

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
