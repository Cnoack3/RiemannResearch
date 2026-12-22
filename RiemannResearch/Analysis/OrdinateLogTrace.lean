import RiemannResearch.Analysis.OrdinateGammaTrace
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.StirlingVert
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The logarithmic main term of the actual ordinate trace

Keep the signed gamma correction on the entire interval starting at zero.
Its variation between two cutoffs above one has a frequency-independent
inverse-height bound. The separate counting discrepancy uses all positive
zero labels through the upper endpoint, with analytic multiplicity.
-/

noncomputable section
open MeasureTheory Zeta23

namespace RiemannResearch.Analysis.OrdinateLogTrace
open ZeroOrdinate ActualZeroOrdinate OrdinateGammaTrace

/-- The value at zero is immaterial to the integral. -/
def logDensity (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (Real.log t - Real.log (2 * Real.pi))

def logTrace (T u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, logDensity t • phase u t

private theorem density_int (a b : ℝ) : IntervalIntegrable logDensity volume a b :=
  (intervalIntegral.intervalIntegrable_log'.sub
    (intervalIntegrable_const (c := Real.log (2 * Real.pi)))).const_mul _

private theorem phase_cont (u : ℝ) : Continuous (phase u) := by
  have h : Continuous (fun t : ℝ => u * t) := continuous_const.mul continuous_id'
  exact ((Complex.continuous_ofReal.comp h).mul continuous_const).cexp

private theorem rem_int (a b : ℝ) (u : ℝ) :
    IntervalIntegrable (fun t => (mu t - logDensity t) • phase u t) volume a b :=
  (((RvM.mu_continuous gammaFacts).intervalIntegrable a b).sub
    (density_int a b)).smul_continuousOn (phase_cont u).continuousOn

/-- The exact signed correction, including the interval below one. -/
theorem signed_correction (T u : ℝ) :
    gammaTrace T u - logTrace T u =
      ∫ t in (0 : ℝ)..T, (mu t - logDensity t) • phase u t := by
  have hm : IntervalIntegrable (fun t => mu t • phase u t) volume 0 T :=
    ((RvM.mu_continuous gammaFacts).intervalIntegrable 0 T).smul_continuousOn
      (phase_cont u).continuousOn
  have hl := (density_int 0 T).smul_continuousOn (phase_cont u).continuousOn
  simp only [sub_smul]
  rw [intervalIntegral.integral_sub hm hl]
  have hm' (t : ℝ) : (mu t : ℂ) * phase u t = mu t • phase u t := by
    apply Complex.ext <;> simp
  simp only [gammaTrace, logTrace, hm']

/-- The bound is uniform even if the frequency depends on both heights. -/
theorem correction_increment :
    ∃ C : ℝ, 0 < C ∧ ∀ S T u : ℝ, 1 ≤ S → S ≤ T →
      ‖(gammaTrace T u - logTrace T u) - (gammaTrace S u - logTrace S u)‖ ≤
        C / S - C / T := by
  obtain ⟨K,hK⟩ := StirlingVert.mu_stirling
  let C := |K| + 1
  have hc : 0 < C := by dsimp [C]; linarith [abs_nonneg K]
  refine ⟨C,hc,?_⟩
  intro S T u hs hst
  have ht (t : ℝ) (h : t ∈ Set.uIcc S T) : t ≠ 0 := by
    rw [Set.uIcc_of_le hst] at h
    exact ne_of_gt (lt_of_lt_of_le (by linarith : 0 < S) h.1)
  have hi : IntervalIntegrable (fun t => C / t ^ 2) volume S T :=
    (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t h => pow_ne_zero 2 (ht t h))).intervalIntegrable
  have hd (t : ℝ) (h : t ∈ Set.uIcc S T) :
      HasDerivAt (fun v : ℝ => -C / v) (C / t ^ 2) t := by
    have hdiv := (hasDerivAt_const t (-C)).div (hasDerivAt_id' t) (ht t h)
    simp only [zero_mul, mul_one, zero_sub, neg_neg] at hdiv
    exact hdiv
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hp (t : ℝ) (h : t ∈ Set.Ioc S T) :
      ‖(mu t - logDensity t) • phase u t‖ ≤ C / t ^ 2 := by
    have ht1 : 1 ≤ t := hs.trans h.1.le
    have ht0 : 0 < t := by linarith
    rw [norm_smul, phase_norm, mul_one, Real.norm_eq_abs]
    have hb := hK t (ht1.trans (le_abs_self t))
    rw [abs_of_pos ht0, Real.log_div ht0.ne' (by positivity)] at hb
    exact hb.trans (div_le_div_of_nonneg_right
      ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg t))
  rw [signed_correction, signed_correction,
    ← intervalIntegral.integral_add_adjacent_intervals (rem_int 0 S u) (rem_int S T u),
    add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le hst
    (Filter.Eventually.of_forall hp) hi).trans ?_
  rw [he, neg_div, neg_div]
  exact le_of_eq (by ring)

/-- Absolute uniform bound, without a lower cutoff on the phase integral. -/
theorem uniform_correction :
    ∃ B : ℝ, 0 < B ∧ ∀ T u : ℝ, 1 ≤ T →
      ‖gammaTrace T u - logTrace T u‖ ≤ B := by
  obtain ⟨C,hc,h⟩ := correction_increment
  let A := ∫ t in (0 : ℝ)..1, ‖mu t - logDensity t‖
  refine ⟨C + |A|,add_pos_of_pos_of_nonneg hc (abs_nonneg A),?_⟩
  intro T u ht
  have h1 : ‖gammaTrace 1 u - logTrace 1 u‖ ≤ A := by
    rw [signed_correction]
    have hi : IntervalIntegrable (fun t => ‖mu t - logDensity t‖) volume 0 1 :=
      (((RvM.mu_continuous gammaFacts).intervalIntegrable 0 1).sub (density_int 0 1)).norm
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t _ => by rw [norm_smul, phase_norm, mul_one]) hi
  have h2 := h 1 T u le_rfl ht
  rw [div_one] at h2
  have ht0 : 0 < T := by linarith
  have tri (x y : ℂ) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-y) y
  exact (tri _ (gammaTrace 1 u - logTrace 1 u)).trans
    (add_le_add (h2.trans (sub_le_self _ (div_nonneg hc.le ht0.le))) (h1.trans (le_abs_self A)))

/-- The actual trace with separate absolute Stirling and Abel errors. -/
theorem uniform_log_trace :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ T u : ℝ, 1 ≤ T →
      ‖ordinateSum T u - logTrace T u‖ ≤
        C * (1 + Real.log (T+4)) * (1 + T * |u|) + B := by
  obtain ⟨B,hb,h⟩ := uniform_correction
  obtain ⟨C,hc,g⟩ := uniform_trace
  refine ⟨B,C,hb,hc,?_⟩
  intro T u ht
  have tri (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)
  exact (tri _ (gammaTrace T u) _).trans
    (add_le_add (g T u (zero_le_one.trans ht)) (h T u ht))

/--
info: 'RiemannResearch.Analysis.OrdinateLogTrace.signed_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_correction

/--
info: 'RiemannResearch.Analysis.OrdinateLogTrace.correction_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms correction_increment

/--
info: 'RiemannResearch.Analysis.OrdinateLogTrace.uniform_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_correction

/--
info: 'RiemannResearch.Analysis.OrdinateLogTrace.uniform_log_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_log_trace

end RiemannResearch.Analysis.OrdinateLogTrace
