import RiemannResearch.RH.QMellinHeadProduct
import RiemannResearch.RH.QMellinStrictBudget
import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QMellinConstrainedGram
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QFullResidueProjection
import RiemannResearch.RH.QCovarianceInvertibility
import RiemannResearch.RH.ParetoMellinCenteredProduct
import RiemannResearch.RH.RHFalseEnergyConsequences
import RiemannResearch.RH.ZetaTwoProbability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential obstruction and relaxed determinant signs

Source: user's positive determinant problem. The ratio of successive
Mellin products has an explicit limit. A fixed zero to the right of the
line forces exponentially large negative normalized determinants at every
admissible cutoff. The converse used here only concludes RH.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoProbability QCovarianceInvertibility
open QFullResidueProjection (conductor conductor_gt_one conductor_injective)

def pointFactor (s : ℂ) (k : ℕ) : ℝ :=
  ‖(s - (node k : ℂ)) / (s + (node k : ℂ) - 1)‖ ^ 2

theorem headProduct_succ (s : ℂ) (m : ℕ) :
    headProduct (m + 1) s = headProduct m s * pointFactor s m := by
  unfold headProduct Pareto.mellinCenteredProduct
  rw [Fin.prod_univ_castSucc]
  simp only [headPoints, Fin.val_castSucc, Fin.val_last, pointFactor, Complex.conj_ofReal]

def limitFactor (s : ℂ) : ℝ := ‖(s - 1) / s‖ ^ 2

theorem pointFactor_tendsto {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    Tendsto (pointFactor s) atTop (𝓝 (limitFactor s)) := by
  have hn : s ≠ 0 := by intro h; norm_num [h] at hs
  have ht := ((tendsto_const_nhds (x := s)).sub complex_node_tendsto).div
    (((tendsto_const_nhds (x := s)).add complex_node_tendsto).sub
      (tendsto_const_nhds (x := (1 : ℂ)))) (by simpa using hn)
  rw [add_sub_cancel_right] at ht
  exact ht.norm.pow 2

theorem limitFactor_lt_one {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    limitFactor s < 1 := by
  have hn : s ≠ 0 := by intro h; norm_num [h] at hs
  rw [limitFactor, norm_div, div_pow, div_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hn))]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  linarith

/-- No prefix constant is needed in the limiting exponent. -/
theorem scaled_headProduct_tendsto {s : ℂ} (hs : (1 / 2 : ℝ) < s.re)
    (hs1 : s.re < 1) {b : ℝ} (hb : 1 < b) (hgap : b * limitFactor s < 1) :
    Tendsto (fun m : ℕ => b ^ m * headProduct m s) atTop (𝓝 0) := by
  obtain ⟨r,hr,hr1⟩ := exists_between hgap
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hr0 : 0 < r := lt_of_le_of_lt (mul_nonneg hb0.le (sq_nonneg _)) hr
  let u := fun m : ℕ => b ^ m * headProduct m s
  have hpos (m : ℕ) : 0 < u m := mul_pos (pow_pos hb0 _) (headProduct_pos hs hs1 _)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((pointFactor_tendsto hs).const_mul b).eventually (gt_mem_nhds hr))
  have hu (m : ℕ) (hm : N ≤ m) : u m ≤ u N / r ^ N * r ^ m := by
    induction m, hm using Nat.le_induction with
    | base => rw [div_mul_cancel₀ _ (pow_ne_zero _ hr0.ne')]
    | succ m hm ih =>
      have hp : b * pointFactor s m < r := hN m hm
      calc
        u (m + 1) = u m * (b * pointFactor s m) := by
          unfold u
          rw [pow_succ, headProduct_succ]
          ring
        _ ≤ u m * r := mul_le_mul_of_nonneg_left hp.le (hpos m).le
        _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ih hr0.le
  have ht : Tendsto (fun m : ℕ => u N / r ^ N * r ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (u N / r ^ N)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun m => hc.trans (hpos m)
  · intro c hc
    filter_upwards [eventually_ge_atTop N, ht.eventually (gt_mem_nhds hc)] with m hm hm'
    exact (hu m hm).trans_lt hm'

/-- The full cost already exceeds 1 + b^m for all large m. The threshold
can depend on the fixed zero and b, but is independent of the conductor cutoff. -/
theorem legalCost_exponential {s : ℂ} (hs : (1 / 2 : ℝ) < s.re)
    (hs1 : s.re < 1) (hz : riemannZeta s = 0)
    {b : ℝ} (hb : 1 < b) (hgap : b * limitFactor s < 1) :
    ∀ᶠ m : ℕ in atTop, 1 + b ^ m < legalCost m := by
  have ht : Tendsto (fun m : ℕ => (6 * zetaTwo) * (b ^ m * headProduct m s))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (scaled_headProduct_tendsto hs hs1 hb hgap).const_mul (6 * zetaTwo)
  filter_upwards [ht.eventually (gt_mem_nhds (zeroSignal_pos hs))] with m hm
  by_contra! h
  apply (not_le_of_gt hm)
  refine (legalCost_product_lower hs hs1 hz m).trans ?_
  calc
    _ ≤ zetaTwo * (6 * b ^ m) * headProduct m s := by
      apply mul_le_mul_of_nonneg_right _ (headProduct_pos hs hs1 m).le
      apply mul_le_mul_of_nonneg_left _ zetaTwo_pos.le
      linarith [one_le_pow₀ hb.le (n := m)]
    _ = _ := by ring

def determinantScale (n m : ℕ) : ℝ :=
  (residueGramMatrix (conductor n)).det * (schur (conductor n) m).det

theorem determinantScale_pos {m n : ℕ} (hn : 2 ^ m ≤ n + 1) :
    0 < determinantScale n m :=
  mul_pos (qGram_posDef _ (conductor_gt_one n) (conductor_injective n)).det_pos
    (schur_posDef _ (conductor_gt_one n) (conductor_injective n) (stage_hasDyadics hn)).det_pos

theorem budgetDet_exponential {s : ℂ} (hs : (1 / 2 : ℝ) < s.re)
    (hs1 : s.re < 1) (hz : riemannZeta s = 0)
    {b : ℝ} (hb : 1 < b) (hgap : b * limitFactor s < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ^ m ≤ n + 1 →
      budgetDet n m < determinantScale n m * (-(b ^ m)) := by
  filter_upwards [legalCost_exponential hs hs1 hz hb hgap] with m hm
  intro n hn
  rw [budgetDet_factorization hn]
  apply mul_lt_mul_of_pos_left _ (determinantScale_pos hn)
  linarith [legalCost_le_stage hn]

/-- A relaxation allowing even exponential negative slack. The witnesses
and the arbitrarily large heads may depend on b. -/
def RelaxedSigns : Prop :=
  ∀ b : ℝ, 1 < b → ∃ᶠ m : ℕ in atTop, ∃ n : ℕ, 2 ^ m ≤ n + 1 ∧
    determinantScale n m * (-(b ^ m)) ≤ budgetDet n m

theorem riemannHypothesis_of_relaxedSigns (h : RelaxedSigns) : RiemannHypothesis := by
  by_contra hn
  obtain ⟨s,hz,hs,hs1⟩ := exists_right_zero_of_not_RH hn
  have hr := limitFactor_lt_one hs
  let b := 2 - limitFactor s
  have hb : 1 < b := by unfold b; linarith
  have hgap : b * limitFactor s < 1 := by
    unfold b
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]
  obtain ⟨m,⟨n,hn',hd⟩,hm⟩ :=
    ((h b hb).and_eventually (budgetDet_exponential hs hs1 hz hb hgap)).exists
  exact not_lt_of_ge hd (hm n hn')

end RiemannResearch.RH.QRealMellinInterpolation
