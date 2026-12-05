import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.AriasRodgersSpacingCondition
import RiemannResearch.Analysis.ConsecutiveRatioGapDecoder
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Prime phases at actual zeta ordinates and the two GUE formulations

The absolute reading at a physical ordinate γ is p^(iγ). Subtracting a
common phase by division and unwrapping its argument recover the scaled
position on each prescribed bounded unfolded window, eventually in the
height. Two relative coordinates from three distinct primes determine
the displacement globally on exact readings, without a branch choice.
The resulting statistics retain every label and all multiplicities.
The required sine limits for the actual occurrences are hypotheses.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology BoundedContinuousFunction
namespace RiemannResearch.Analysis.AriasRodgersPrimeHeight
open ActualInfinitePrimeTorus MontgomeryPositiveGap AriasRodgersHeight AriasRodgersSpacing
open ThreePrimeFirstGap RiemannSiegelUnfolding

private theorem primeLog_pos (p : Nat.Primes) : 0 < Real.log (p : ℕ) :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

/-- The unit circle coordinate of the repository is the literal complex power p^(it). -/
theorem phasePoint_eq_cpow (p : Nat.Primes) (t : ℝ) :
    (phasePoint t p : ℂ) = ((p : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) := by
  have hp : 0 < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.pos
  have hz : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hl : Complex.log ((p : ℕ) : ℂ) = (Real.log (p : ℕ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hp.le).symm
  rw [phasePoint, Circle.coe_exp, Complex.cpow_def_of_ne_zero hz, hl, Complex.ofReal_mul]
  congr 1
  ring

/-- Raising p to a full complex zero has an additional real amplitude. -/
theorem cpow_eq_amplitude_phase (p : Nat.Primes) (s : ℂ) :
    ((p : ℕ) : ℂ) ^ s =
      (Real.exp (Real.log (p : ℕ) * s.re) : ℂ) * (phasePoint s.im p : ℂ) := by
  have hp : 0 < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.pos
  have hz : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hl : Complex.log ((p : ℕ) : ℂ) = (Real.log (p : ℕ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hp.le).symm
  rw [Complex.cpow_def_of_ne_zero hz, hl, phasePoint, Circle.coe_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_mul, mul_assoc, ← mul_add, Complex.re_add_im]

/-- Putting the full zero in p^(is) gives modulus p^(-Im s). -/
theorem norm_cpow_I_root (p : Nat.Primes) (s : ℂ) :
    ‖((p : ℕ) : ℂ) ^ (Complex.I * s)‖ = Real.exp (-(Real.log (p : ℕ) * s.im)) := by
  rw [cpow_eq_amplitude_phase, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, mul_neg]

/-- Divide the reading at height a by the reading at the common center t. -/
def relativePhase (p : Nat.Primes) (a t : ℝ) : Circle := phasePoint a p / phasePoint t p

theorem relativePhase_eq (p : Nat.Primes) (a t : ℝ) :
    relativePhase p a t = Circle.exp (Real.log (p : ℕ) * (a - t)) := by
  simp only [relativePhase, phasePoint, mul_sub, Circle.exp_sub]

/-- Decode an observed centered phase using the principal argument. -/
def liftPhase (p : Nat.Primes) (T : ℝ) (z : Circle) : ℝ :=
  (unfoldingScale T / Real.log (p : ℕ)) * Complex.arg (z : ℂ)

theorem lift_relativePhase {p : Nat.Primes} (T a t : ℝ)
    (h : |Real.log (p : ℕ) * (a - t)| < Real.pi) :
    liftPhase p T (relativePhase p a t) = unfoldingScale T * (a - t) := by
  rw [liftPhase, relativePhase_eq, Circle.arg_exp (neg_lt_of_abs_lt h) (lt_of_abs_lt h).le]
  field_simp [(primeLog_pos p).ne']

/-- A single fixed prime eventually suffices on a prescribed bounded **physical**
window in unfolded units. Membership of the original position in the window matters. -/
theorem eventually_lift_on_window (p : Nat.Primes) (R : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ a t : ℝ, |unfoldingScale T * (a - t)| ≤ R →
      liftPhase p T (relativePhase p a t) = unfoldingScale T * (a - t) := by
  have hs : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have ha := primeLog_pos p
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hs.eventually_gt_atTop (Real.log (p : ℕ) * R / Real.pi)] with T hT h
  intro a t hw
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hw' : |a - t| ≤ R / unfoldingScale T := (le_div_iff₀ hL).mpr (by
    simpa only [abs_mul, abs_of_pos hL, mul_comm] using hw)
  apply lift_relativePhase
  rw [abs_mul, abs_of_pos ha]
  calc
    _ ≤ Real.log (p : ℕ) * (R / unfoldingScale T) := mul_le_mul_of_nonneg_left hw' ha.le
    _ < Real.pi := by
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hL).mpr (by simpa only [mul_comm] using (div_lt_iff₀ Real.pi_pos).mp h)

/-- Before unwrapping, all centered fixed-prime phases in this window are close to one. -/
theorem raw_window_chord_le (p : Nat.Primes) {T a t R : ℝ} (hT : 1 < T)
    (hw : |unfoldingScale T * (a - t)| ≤ R) :
    ‖(relativePhase p a t : ℂ) - 1‖ ≤ Real.log (p : ℕ) * R / unfoldingScale T := by
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hb : |a - t| ≤ R / unfoldingScale T := (le_div_iff₀ hL).mpr (by
    simpa only [abs_mul, abs_of_pos hL, mul_comm] using hw)
  rw [relativePhase_eq, Circle.coe_exp, mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (primeLog_pos p), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (primeLog_pos p).le

/-- Two relative coordinates computed solely from the three raw prime phases at one height. -/
def reading (p q r : Nat.Primes) (a : ℝ) : Circle × Circle :=
  (phasePoint a p / phasePoint a q, phasePoint a q / phasePoint a r)

/-- A left inverse on the image of exact phase readings. No continuity or
stability of this inverse on the ambient torus is asserted. -/
def decode (p q r : Nat.Primes) : Circle × Circle → ℝ := Function.invFun (reading p q r)

theorem decode_reading {p q r : Nat.Primes} (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r)
    (a : ℝ) : decode p q r (reading p q r a) = a :=
  Function.leftInverse_invFun (f := reading p q r) (backwardTriple_injective hpq hqr) a

/-- Dividing the two observations coordinatewise gives the observation at the displacement. -/
theorem reading_div (p q r : Nat.Primes) (a t : ℝ) :
    reading p q r a / reading p q r t = reading p q r (a - t) :=
  Prod.ext (backwardPhase_sub p q a t).symm (backwardPhase_sub q r a t).symm

/-- Recover the actual signed physical displacement globally on exact readings. -/
theorem decode_relative {p q r : Nat.Primes} (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r)
    (a t : ℝ) : decode p q r (reading p q r a / reading p q r t) = a - t := by
  rw [reading_div, decode_reading hpq hqr]

/-- Correlation test formed by decoding the labeled raw phase observations and their center. -/
def primePhysicalTest (p q r : Nat.Primes) {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ)
    (T t : ℝ) : ℝ :=
  ∑' e : Fin (k + 1) ↪ ℤ, f (fun i => unfoldingScale T *
    decode p q r (reading p q r (signedOrdinate (e i)) / reading p q r t))

theorem primePhysicalTest_eq {p q r : Nat.Primes} (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r)
    {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ) (T t : ℝ) :
    primePhysicalTest p q r f T t = physicalTest f T t := by
  simp only [primePhysicalTest, physicalTest, scaledPosition, decode_relative hpq hqr]

/-- GUE (i) is precisely the sine limit of the decoded raw-phase factorial statistics. -/
theorem conditionI_iff_primeReadings {p q r : Nat.Primes}
    (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r) : ConditionI ↔
    ∀ (k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ), Continuous f → HasCompactSupport f →
      Tendsto (fun T => ∫ t, primePhysicalTest p q r f T t ∂heightMeasure T)
        atTop (𝓝 (sineIntegral f)) := by
  simp only [ConditionI, primePhysicalTest_eq hpq hqr]

/-- At an endpoint recover its physical ordinate from the three phases, then unfold by θ/π. -/
def primeUnfoldedLabel (p q r : Nat.Primes) (n : ℕ) : ℝ :=
  theta (decode p q r (reading p q r (ordinate (n - 1)))) / Real.pi

def primeForwardBlock (p q r : Nat.Primes) (d n : ℕ) (i : Fin (d + 1)) : ℝ :=
  primeUnfoldedLabel p q r (n + i.val + 1) - primeUnfoldedLabel p q r n

theorem primeForwardBlock_eq {p q r : Nat.Primes} (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r)
    (d n : ℕ) : primeForwardBlock p q r d n = forwardBlock d n := by
  funext i
  simp only [primeForwardBlock, primeUnfoldedLabel, forwardBlock, unfoldedOrdinate,
    decode_reading hpq hqr]

def PrimeConditionIV (p q r : Nat.Primes) (P : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  ∀ (d : ℕ) (f : (Fin (d + 1) → ℝ) →ᵇ ℝ), Tendsto
    (fun N => (∑ n ∈ Finset.Ioc 0 N, f (primeForwardBlock p q r d n)) / N)
    atTop (𝓝 (∫ y, f (projectBlock d y) ∂P))

/-- For the specified sine–Palm forward law, raw phase readings give an equivalent
GUE spacing criterion after exact decoding and unfolding. -/
theorem gueSpacings_iff_primeConditionIV {p q r : Nat.Primes} (hpq : (p : ℕ) < q)
    (hqr : (q : ℕ) < r) {P : ProbabilityMeasure (ℕ → ℝ)} (hP : SinePalmForwardLaw P) :
    GUESpacings P ↔ PrimeConditionIV p q r P := by
  simpa only [PrimeConditionIV, ConditionIV, testMean, primeForwardBlock_eq hpq hqr] using
    (gueSpacings_iff_conditionIV hP)

/-- Apply the prime power p^(ix) to each actual consecutive unfolded gap. -/
def encodedGaps (p : Nat.Primes) (g : ℕ → ℝ) (k : ℕ) : Circle := phasePoint (g k) p

theorem continuous_encodedGaps (p : Nat.Primes) : Continuous (encodedGaps p) :=
  continuous_pi fun k => Circle.exp.continuous.comp (continuous_const.mul (continuous_apply k))

/-- Under (iv), the unfolded gap phases converge to the joint pushforward of the sine–Palm gaps. -/
theorem unfolded_gap_phases_of_conditionIV {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) (hIV : ConditionIV P) (p : Nat.Primes) :
    Tendsto (fun N => labelLaw N (fun j => encodedGaps p (actualGapPatch j))) atTop
      (𝓝 ((P.map continuous_gapPatch.measurable.aemeasurable).map
        (continuous_encodedGaps p).measurable.aemeasurable)) :=
  actual_observedGapPatch_tendsto ((gueSpacings_iff_conditionIV hP).mpr hIV)
    (encodedGaps p) (continuous_encodedGaps p)

/-- info: 'RiemannResearch.Analysis.AriasRodgersPrimeHeight.gueSpacings_iff_primeConditionIV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gueSpacings_iff_primeConditionIV

end RiemannResearch.Analysis.AriasRodgersPrimeHeight
