import RiemannResearch.Analysis.MontgomeryMiddleStopLocalization
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.MontgomeryLocalErrorRange
import RiemannResearch.Analysis.MontgomeryLocalStopLoss
import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryWidthEnvelopes
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryAverageArithmeticTest
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Tactic

/-!
# Finite dyadic compensation and a reverse stop-loss test

A signed potential is bounded from both ends by unconditional estimates.
All iterations are finite before taking limits in T. The reverse test
retains a substantive open arithmetic hypothesis on the actual zeros.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate


/-- A potential on two successive widths. Its end terms must be retained. -/
def stopPotential (T r : ℝ) :=
  19 * surplus windowError T r + 24/5 * surplus windowError T (2*r) -
  26 * shortfall windowError T r - 25/6 * shortfall windowError T (2*r)

def stopCharge (T r : ℝ) :=
  11 * surplus windowError T r + 254 * shortfall windowError T r

def weightRemainder (T r a b : ℝ) :=
  (49/5*a-19*b) * surplus windowError T (2*r) +
  (5/2*a-24/5*b) * surplus windowError T (4*r) +
  (26*b-37/6*a) * shortfall windowError T (2*r) +
  (25/6*b-a) * shortfall windowError T (4*r)

theorem weightRemainder_nonneg (T r : ℝ) {a b : ℝ}
    (h : 6/25*a ≤ b) (h' : b ≤ 51/100*a) :
    0 ≤ weightRemainder T r a b := by
  have h₁ : 0 ≤ 49/5*a-19*b := by linarith
  have h₂ : 0 ≤ 5/2*a-24/5*b := by linarith
  have h₃ : 0 ≤ 26*b-37/6*a := by linarith
  have h₄ : 0 ≤ 25/6*b-a := by linarith
  unfold weightRemainder surplus shortfall
  positivity

theorem stopPotential_identity {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (a b : ℝ) :
    a * (stopExcess T r - 16 * (primeBlend T r - modelBlend r) + stopCharge T r) +
      weightRemainder T r a b =
    a * stopPotential T r - b * stopPotential T (2*r) := by
  unfold stopExcess
  rw [local_stop_identity _ _ ht hr]
  unfold stopCharge weightRemainder stopPotential
  rw [show 2 * (2 * r) = 4 * r by ring]
  ring

/-- The original signed sum, after subtracting only the prime approximation
error, has a one-sided bound on any finite dyadic chain. -/
theorem stop_chain_bound {T : ℝ} (ht : 1 < T) (R w : ℕ → ℝ)
    (hr : ∀ j, 0 < R j) (hR : ∀ j, R (j+1) = 2 * R j)
    (hw : ∀ j, 6/25 * w j ≤ w (j+1)) (hw' : ∀ j, w (j+1) ≤ 51/100 * w j) (n : ℕ) :
    ∑ j ∈ Finset.range n, w j * (stopExcess T (R j) -
      16 * (primeBlend T (R j) - modelBlend (R j)) + stopCharge T (R j)) ≤
    w 0 * stopPotential T (R 0) - w n * stopPotential T (R n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, hR n]
    have hv := weightRemainder_nonneg T (R n) (hw n) (hw' n)
    linarith only [ih, hv, stopPotential_identity ht (hr n) (w n) (w (n+1))]

/-- The opposite one-sided test allows losses at the current width.
It is an arithmetic hypothesis on the actual zeros. -/
def ReverseStopTest : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    16 * (actualBlend T q - primeBlend T q) + 5/2 * nextSurplus T q ≤
      nextSurplus T q + 10 * surplus windowError T q - 19 * shortfall windowError T q + ε

theorem ReverseStopTest.step (h : ReverseStopTest) {b : ℝ}
    (hb : 6/25 ≤ b) (hb' : b ≤ 51/100)
    (q : ℚ) (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, surplus windowError T q + shortfall windowError T q ≤
      stopPotential T q - b * stopPotential T (2*q) + ε := by
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have hm : Tendsto (fun T => primeBlend T q) atTop (𝓝 (modelBlend q)) :=
    primeBlend_tendsto hr
  filter_upwards [eventually_gt_atTop (1:ℝ), h q hq _ (half_pos he),
    hm.eventually_le_const (lt_add_of_pos_right _ (show 0 < ε / 32 by positivity))]
    with T ht hu hv
  have hi := stopPotential_identity ht hr 1 b
  have hn := weightRemainder_nonneg T q (a := 1) (b := b) (by linarith) (by linarith)
  unfold nextSurplus at hu
  unfold stopExcess stopAllowance stopCharge at hi
  linarith only [hu,hv,hi,hn]

theorem stopPotential_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ᶠ T : ℝ in atTop,
      stopPotential T r ≤ C * (r + r^2) := by
  obtain ⟨C,hc,h⟩ := energy_envelope
  have bound (x : ℝ) (hx : 0 < x) :
      ∀ᶠ T : ℝ in atTop, surplus windowError T x ≤ C * (x + x^2) := by
    filter_upwards [h x hx.le] with T ht
    unfold surplus windowError
    exact max_le (by linarith only [ht, (model_bounds hx.le).1, sq_nonneg x]) (by positivity)
  refine ⟨40*C, by positivity, ?_⟩
  intro r hr
  filter_upwards [bound r hr, bound (2*r) (by positivity)] with T hu hv
  unfold stopPotential
  linarith only [hu,hv,mul_nonneg hc hr.le,mul_nonneg hc (sq_nonneg r),
    show 0 ≤ shortfall windowError T r from le_max_right _ _,
    show 0 ≤ shortfall windowError T (2*r) from le_max_right _ _]

theorem stopPotential_lower {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    -stopPotential T r ≤ 44 * (r + r^2) := by
  have bound (x : ℝ) (hx : 0 < x) : shortfall windowError T x ≤ x + x^2 := by
    apply (shortfall_le_floorLoss ht hx).trans
    have hD := unfoldedLength_pos ht
    unfold floorLoss
    exact max_le ((sub_le_self _ (by positivity)).trans (model_bounds hx.le).2) (by positivity)
  unfold stopPotential
  linarith only [bound r hr, bound (2*r) (by positivity), hr, sq_nonneg r,
    show 0 ≤ surplus windowError T r from le_max_right _ _,
    show 0 ≤ surplus windowError T (2*r) from le_max_right _ _]

/-- Approach the fixed width from below. Only the unconditional linear
small-width envelope is needed. -/
theorem ReverseStopTest.upper (h : ReverseStopTest) :
    Vanishing stopPotential := by
  obtain ⟨C,hc,hC⟩ := stopPotential_upper
  apply vanish_of_iterates (show (0:ℝ) ≤ 50/51 by norm_num) (by norm_num)
    (fun r => C * (r+r^2))
  intro n
  induction n with
  | zero =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [hC _ hr] with T ht
    simpa only [pow_zero, one_mul] using ht.trans (le_add_of_nonneg_right he.le)
  | succ n ih =>
    intro q hq ε he
    have hi := ih (q/2) (by positivity) (ε/4) (by positivity)
    have hs := h.step (b := 51/100) (by norm_num) le_rfl (q/2) (by positivity)
      (ε/4) (by positivity)
    push_cast at hi hs
    rw [show 2 * ((q:ℝ)/2) = q by ring] at hs
    filter_upwards [hi, hs] with T hu hv
    have hpos : 0 ≤ ((50:ℝ)/51)^n * C * (q:ℝ)^2 := by positivity
    rw [pow_succ]
    linarith only [hu,hv,he,hpos,
      show 0 ≤ surplus windowError T ((q:ℝ)/2) from le_max_right _ _,
      show 0 ≤ shortfall windowError T ((q:ℝ)/2) from le_max_right _ _]

/-- Approach the same width from above, using a quadratic large-width envelope. -/
theorem ReverseStopTest.lower (h : ReverseStopTest) :
    Vanishing (fun T r => -stopPotential T r) := by
  apply vanish_of_iterates (show (0:ℝ) ≤ 24/25 by norm_num) (by norm_num)
    (fun r => 44 * (r+r^2))
  intro n
  induction n with
  | zero =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    simpa only [pow_zero, one_mul] using (stopPotential_lower ht hr).trans
      (le_add_of_nonneg_right he.le)
  | succ n ih =>
    intro q hq ε he
    have hi := ih (2*q) (by positivity) _ (half_pos he)
    push_cast at hi
    filter_upwards [hi, h.step (b := 6/25) le_rfl (by norm_num) q hq _ (half_pos he)]
      with T hu hv
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hpos : 0 ≤ ((24:ℝ)/25)^n * (q:ℝ) := by positivity
    rw [pow_succ]
    linarith only [hu,hv,he,hpos,
      show 0 ≤ surplus windowError T q from le_max_right _ _,
      show 0 ≤ shortfall windowError T q from le_max_right _ _]

theorem ReverseStopTest.limit (h : ReverseStopTest) (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T => windowError T q) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hl := h.lower (2*q) (by positivity) (ε/4) (by positivity)
  push_cast at hl
  filter_upwards [hl, h.upper q hq (ε/4) (by positivity),
    h.step (b := 6/25) le_rfl (by norm_num) q hq (ε/4) (by positivity)] with T hl hu hs
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith only [hl,hu,hs,he,split_error windowError T q,
    show 0 ≤ surplus windowError T q from le_max_right _ _,
    show 0 ≤ shortfall windowError T q from le_max_right _ _]

theorem ReverseStopTest.localStop (h : ReverseStopTest) :
    LocalStopLower (fun _ => 5 / 2) 280 :=
  (localStopLower_iff_balance _ _).mpr (balance_of_limit h.limit _ _)

/-- No argument-increment premise. The reverse arithmetic test is still open. -/
theorem pcc_counts_of_reverseStop (h : ReverseStopTest) :
    PositiveGapPCC ∧ GLSSCountAsymptotics := by
  apply pcc_counts_of_tailStop (B := 1) (b := 5/2) (k := 280)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (localStopLower_iff_balance _ _).mpr (balance_of_limit h.limit _ _)

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.stopPotential_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stopPotential_identity

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.stop_chain_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stop_chain_bound

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.ReverseStopTest.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReverseStopTest.step

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.ReverseStopTest.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReverseStopTest.limit

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.ReverseStopTest.localStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReverseStopTest.localStop

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.pcc_counts_of_reverseStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_reverseStop

end RiemannResearch.Analysis.MontgomeryPrimeTrace
