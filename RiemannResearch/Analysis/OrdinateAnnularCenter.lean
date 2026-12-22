import RiemannResearch.Analysis.OrdinateLogTrace
import RiemannResearch.Analysis.OrdinateGammaTrace
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Removing the flat component on a dyadic ordinate interval

The centering coefficient is the observed number of zero occurrences in
(S,2S]. The phase integral on [1,2] has mass one at frequency zero.
Centering cancels the height-dependent constant of the logarithmic density.
The signed counting and gamma corrections remain separate.
-/

noncomputable section
open MeasureTheory Zeta23

namespace RiemannResearch.Analysis.OrdinateAnnularCenter
open ZeroOrdinate ActualZeroOrdinate OrdinateGammaTrace OrdinateLogTrace

def flat (z : ℝ) : ℂ := ∫ y in (1 : ℝ)..2, phase z y

def moment (z : ℝ) : ℂ := ∫ y in (1 : ℝ)..2, Real.log y • phase z y

def profile (z : ℝ) : ℂ := moment z - moment 0 * flat z

def observed (S u : ℝ) : ℂ :=
  ordinateSum (2 * S) u - ordinateSum S u -
    ((Ncount 0 (2 * S) : ℂ) - (Ncount 0 S : ℂ)) * flat (u * S)

def centered (f : ℝ → ℝ → ℂ) (S u : ℝ) : ℂ :=
  f (2 * S) u - f S u - (f (2 * S) 0 - f S 0) * flat (u * S)

private theorem flat_zero : flat 0 = 1 := by
  norm_num [flat, intervalIntegral.integral_const]

private theorem flat_bound (z : ℝ) : ‖flat z‖ ≤ 1 := by
  have hp (y : ℝ) (_ : y ∈ Set.uIoc (1 : ℝ) 2) : ‖phase z y‖ ≤ 1 :=
    (phase_norm z y).le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hp
  norm_num at h
  exact h

private theorem continuous_phase (u : ℝ) : Continuous (phase u) := by
  have h : Continuous (fun t : ℝ => u * t) := continuous_const.mul continuous_id'
  exact ((Complex.continuous_ofReal.comp h).mul continuous_const).cexp

/-- Rescaling separates the constant term before centering. -/
theorem log_increment {S : ℝ} (hs : 0 < S) (u : ℝ) :
    logTrace (2 * S) u - logTrace S u =
      S • (logDensity S • flat (u * S) + (1 / (2 * Real.pi)) • moment (u * S)) := by
  let f := fun t : ℝ => logDensity t • phase u t
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    have hd : IntervalIntegrable logDensity volume a b :=
      (intervalIntegral.intervalIntegrable_log'.sub
        (intervalIntegrable_const (c := Real.log (2 * Real.pi)))).const_mul _
    exact hd.smul_continuousOn (continuous_phase u).continuousOn
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (a := (1 : ℝ)) (b := 2) f S
  rw [mul_one, mul_comm S 2] at hscale
  have hp : IntervalIntegrable (fun y => logDensity S • phase (u * S) y) volume 1 2 :=
    (intervalIntegrable_const (c := logDensity S)).smul_continuousOn
      (continuous_phase (u * S)).continuousOn
  have hl : IntervalIntegrable (fun y => ((1 / (2 * Real.pi)) * Real.log y) •
      phase (u * S) y) volume 1 2 :=
    (intervalIntegral.intervalIntegrable_log'.const_mul _).smul_continuousOn
      (continuous_phase (u * S)).continuousOn
  simp only [mul_smul] at hl
  have he : (∫ y in (1 : ℝ)..2, f (S*y)) =
      ∫ y in (1 : ℝ)..2, logDensity S • phase (u * S) y +
        (1 / (2 * Real.pi)) • (Real.log y • phase (u * S) y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
    have hy0 : 0 < y := zero_lt_one.trans_le hy.1
    have hd : logDensity (S*y) = logDensity S + (1 / (2 * Real.pi)) * Real.log y := by
      unfold logDensity
      rw [Real.log_mul hs.ne' hy0.ne']
      ring
    have hh : phase u (S*y) = phase (u * S) y := by simp only [phase, mul_assoc]
    dsimp only [f]
    rw [hd, hh, add_smul, mul_smul (1 / (2 * Real.pi)) (Real.log y)]
  change (∫ t in (0 : ℝ)..2 * S, f t) - (∫ t in (0 : ℝ)..S, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 S) (hi S (2 * S)),
    add_sub_cancel_left, ← hscale, he,
    intervalIntegral.integral_add hp hl,
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  rfl

/-- Actual counts, including ties, remove the entire flat component. -/
theorem signed_center {S : ℝ} (hs : 0 < S) (u : ℝ) :
    observed S u = S • ((1 / (2 * Real.pi)) • profile (u * S)) +
      centered (fun t v => ordinateSum t v - gammaTrace t v) S u +
      centered (fun t v => gammaTrace t v - logTrace t v) S u := by
  have hl : centered logTrace S u = S • ((1 / (2 * Real.pi)) • profile (u * S)) := by
    unfold centered
    rw [log_increment hs u, log_increment hs 0, zero_mul, flat_zero]
    simp only [profile, smul_add, smul_sub, add_mul, smul_mul_assoc, one_mul]
    ring
  have hz (T : ℝ) : ordinateSum T 0 = (Ncount 0 T : ℂ) := by
    simp [ordinateSum]
  rw [← hl]
  simp only [observed, centered, hz]
  ring

private theorem center_bound (f : ℝ → ℝ → ℂ) (S u : ℝ) (A B : ℝ)
    (ha : ‖f (2 * S) u - f S u‖ ≤ A) (hb : ‖f (2 * S) 0 - f S 0‖ ≤ B) :
    ‖centered f S u‖ ≤ A + B := by
  unfold centered
  refine (norm_sub_le _ _).trans (add_le_add ha ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (flat_bound _)).trans hb

/-- Unconditional estimate retaining the inverse-height Stirling contribution. -/
theorem uniform_center :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ S u : ℝ, 1 ≤ S →
      ‖observed S u - S • ((1 / (2 * Real.pi)) • profile (u * S))‖ ≤
        4 * C * (1 + Real.log (2 * S+4)) * (1 + 2 * S*|u|) + K / S := by
  obtain ⟨C,hc,h⟩ := uniform_trace
  obtain ⟨K,hk,k⟩ := correction_increment
  refine ⟨C,K,hc,hk,?_⟩
  intro S u hs
  have hs0 := zero_lt_one.trans_le hs
  let B := C * (1 + Real.log (2 * S+4)) * (1 + 2 * S*|u|)
  have hab (T v : ℝ) (ht : 0 ≤ T) (hts : T ≤ 2 * S) (hv : |v| ≤ |u|) :
      ‖ordinateSum T v - gammaTrace T v‖ ≤ B := by
    refine (h T v ht).trans ?_
    have hl := Real.log_nonneg (by linarith : 1 ≤ T+4)
    have hd := Real.log_le_log (by linarith : 0 < T+4) (by linarith : T+4 ≤ 2 * S+4)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hc.le)
      (add_le_add le_rfl (mul_le_mul hts hv (abs_nonneg _) (by linarith)))
      (by positivity) (mul_nonneg hc.le (by linarith))
  have he (v : ℝ) (hv : |v| ≤ |u|) :
      ‖(ordinateSum (2 * S) v - gammaTrace (2 * S) v) -
        (ordinateSum S v - gammaTrace S v)‖ ≤ B+B :=
    (norm_sub_le _ _).trans (add_le_add (hab _ v (by linarith) le_rfl hv)
      (hab S v hs0.le (by linarith) hv))
  have ha := center_bound (fun t v => ordinateSum t v - gammaTrace t v)
    S u _ _ (he u le_rfl) (he 0 (by simp))
  have hg := center_bound (fun t v => gammaTrace t v - logTrace t v)
    S u _ _ (k S (2 * S) u hs (by linarith)) (k S (2 * S) 0 hs (by linarith))
  rw [signed_center hs0, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ((add_le_add ha hg).trans ?_)
  dsimp only [B]
  exact le_of_eq (by rw [div_eq_mul_inv K (2 * S), mul_inv]; ring)

/--
info: 'RiemannResearch.Analysis.OrdinateAnnularCenter.log_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms log_increment

/--
info: 'RiemannResearch.Analysis.OrdinateAnnularCenter.signed_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_center

/--
info: 'RiemannResearch.Analysis.OrdinateAnnularCenter.uniform_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_center

end RiemannResearch.Analysis.OrdinateAnnularCenter
