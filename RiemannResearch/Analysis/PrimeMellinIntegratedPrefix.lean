import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.PrimeMellinSlidingEnergy
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sliding jumps from the integrated signed prime prefix

Finite summation by parts demodulates the inclusive prefix on (a,b].
The formula uses both endpoint values and the signed interior integral,
so it applies even when a or b is an ordinate. Clipping the two endpoints
at the observation cutoff recovers every forward window.

Source: user-provided signed-prefix argument, 2026-12-07.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeMellinIntegratedPrefix
open ActualZeroOrdinate ActualZeroCoshMass PrimeCountingWindow PrimeMellinJumps
open PrimeMellinSlidingEnergy PrimeMellinWindowEnergy ZeroOrdinate

/-- Both endpoint terms and the interior phase derivative in partial summation. -/
def demodulatedIncrement (u a b : ℝ) (P : ℝ → ℂ) : ℂ :=
  phase u (-b) * P b - phase u (-a) * P a +
    (u : ℂ) * Complex.I * ∫ v in a..b, phase u (-v) * P v

/-- Real demodulated increment less the increment of the counting prefix. -/
def signedPrefixIncrement (u a b : ℝ) (P Q : ℝ → ℂ) : ℝ :=
  (demodulatedIncrement u a b P).re - (Q b - Q a).re

private def atomStep (x : ℝ) (z : ℂ) (v : ℝ) : ℂ := if x ≤ v then z else 0

private def atomicPrefix (s : Finset ℝ) (w : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∑ x ∈ s, atomStep x (w x) v

private theorem step_integrable (x : ℝ) (z : ℂ) (a b : ℝ) :
    IntervalIntegrable (atomStep x z) volume a b := by
  have he : atomStep x z = (Ici x).indicator (fun _ => z) := by
    funext v
    simp [atomStep, indicator]
  rw [he, intervalIntegrable_iff]
  exact (intervalIntegrable_const (c := z) (μ := volume) (a := a) (b := b)).def'.indicator
    measurableSet_Ici

private theorem phase_cont (u : ℝ) : Continuous (fun v : ℝ => phase u (-v)) := by
  unfold phase
  fun_prop

private theorem phase_integral (u a b : ℝ) :
    (u : ℂ) * Complex.I * (∫ v in a..b, phase u (-v)) = phase u (-a) - phase u (-b) := by
  have he (v : ℝ) : phase u (-v) =
      Complex.exp ((((-u : ℝ) : ℂ) * Complex.I) * (v : ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_phase_eq_finitePhaseKernel]
  by_cases hu : u = 0
  · simp [hu, finitePhaseKernel]
  · have hn : -u ≠ 0 := neg_ne_zero.mpr hu
    have hc : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    rw [finitePhaseKernel, if_neg hn]
    push_cast
    field_simp [hc, Complex.I_ne_zero]
    ring

private theorem integral_after {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) (z : ℂ) (u : ℝ) :
    (∫ v in a..b, phase u (-v) * atomStep x z v) = (∫ v in a..b, phase u (-v)) * z := by
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro v hv
  simp [atomStep, hx.trans hv.1.le]

private theorem integral_before {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) (z : ℂ) (u : ℝ) :
    (∫ v in a..b, phase u (-v) * atomStep x z v) = 0 := by
  calc
    _ = ∫ _v in a..b, (0 : ℂ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro v hv
      simp [atomStep, not_le.mpr (hv.2.trans_le hx)]
    _ = _ := by simp

private theorem demodulated_step {a b : ℝ} (hab : a ≤ b) (u x : ℝ) (z : ℂ) :
    demodulatedIncrement u a b (atomStep x z) =
      if a < x ∧ x ≤ b then phase u (-x) * z else 0 := by
  by_cases hxa : x ≤ a
  · rw [demodulatedIncrement, integral_after hab hxa]
    simp only [atomStep, if_pos hxa, if_pos (hxa.trans hab), not_lt_of_ge hxa,
      false_and, if_false]
    linear_combination (phase_integral u a b) * z
  · have hax := lt_of_not_ge hxa
    by_cases hxb : x ≤ b
    · have hi (l r : ℝ) := (step_integrable x z l r).continuousOn_mul (phase_cont u).continuousOn
      rw [demodulatedIncrement,
        ← intervalIntegral.integral_add_adjacent_intervals (hi a x) (hi x b),
        integral_before hax.le le_rfl, zero_add, integral_after hxb le_rfl]
      simp only [atomStep, if_neg hxa, hax, hxb, and_self, if_true, mul_zero, sub_zero]
      linear_combination (phase_integral u x b) * z
    · rw [demodulatedIncrement, integral_before hab (le_of_not_ge hxb)]
      simp [atomStep, hxa, hxb]

private theorem demodulated_finite (s : Finset ℝ) (w : ℝ → ℂ) {a b : ℝ}
    (hab : a ≤ b) (u : ℝ) :
    demodulatedIncrement u a b (atomicPrefix s w) =
      ∑ x ∈ s, if a < x ∧ x ≤ b then phase u (-x) * w x else 0 := by
  classical
  have hi (x : ℝ) := (step_integrable x (w x) a b).continuousOn_mul (phase_cont u).continuousOn
  unfold demodulatedIncrement atomicPrefix
  simp only [Finset.mul_sum, intervalIntegral.integral_finsetSum (fun x _ => hi x),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => demodulated_step hab u x (w x))

private theorem heights_through {v T : ℝ} (hv : v ≤ T) :
    ((windowHeights 0 T).filter (· ≤ v)) = (cutoff v).image Complex.im := by
  classical
  ext x
  simp only [windowHeights, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨ρ, ⟨hρ, _⟩, rfl⟩, hle⟩
    obtain ⟨hz, hp, _⟩ := mem_cutoff.mp hρ
    exact ⟨ρ, mem_cutoff.mpr ⟨hz, hp, hle⟩, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨_, hp, hle⟩ := mem_cutoff.mp hρ
    exact ⟨⟨ρ, ⟨cutoff_subset_of_le hv hρ, hp.le⟩, rfl⟩, hle⟩

/-- A finite inclusive step prefix on every bounded-above height range. -/
private theorem prefix_eq_atoms {A v T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hv : v ≤ T) (u : ℝ) :
    markedPrimePrefix A v u =
      atomicPrefix (windowHeights 0 T) (fun x => primeJump A x u) v := by
  classical
  let F (ρ : ℂ) := (zeroMult ρ : ℂ) * Complex.exp ((u : ℂ) * (ρ - 1 / 2))
  have hf (x : ℝ) (hx : x ∈ (cutoff v).image Complex.im) :
      ordinateFiber x = (cutoff v).filter (fun ρ => ρ.im = x) := by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx
    have hle := (mem_cutoff.mp hσ).2.2
    ext ρ
    simp only [ordinateFiber, Finset.mem_filter, mem_cutoff]
    constructor <;> rintro ⟨⟨hz, hp, hh⟩, he⟩
    · exact ⟨⟨hz, hp, hh.trans hle⟩, he⟩
    · exact ⟨⟨hz, hp, he.le⟩, he⟩
  rw [markedPrimePrefix_eq_landauSum hA hb]
  symm
  simp only [atomicPrefix, atomStep, ← Finset.sum_filter, heights_through hv]
  calc
    _ = ∑ x ∈ (cutoff v).image Complex.im,
        ∑ ρ ∈ (cutoff v).filter (fun z => z.im = x), F ρ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [primeJump_eq hA hb, hf x hx]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun ρ hρ => Finset.mem_image_of_mem Complex.im hρ) F

theorem markedPrefix_intervalIntegrable {A a b : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hab : a ≤ b) (u : ℝ) : IntervalIntegrable (fun v => markedPrimePrefix A v u) volume a b := by
  classical
  have hi := IntervalIntegrable.sum (windowHeights 0 b)
    (fun x _ => step_integrable x (primeJump A x u) a b)
  apply hi.congr_uIoo
  intro v hv
  rw [uIoo_of_le hab] at hv
  simpa [atomicPrefix] using (prefix_eq_atoms hA hb hv.2.le u).symm

/-- Partial summation of the actual inclusive complex contour, including ties. -/
theorem demodulated_markedPrimePrefix {A a b T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hab : a ≤ b) (hT : b ≤ T) (u : ℝ) :
    demodulatedIncrement u a b (fun v => markedPrimePrefix A v u) =
      ∑ x ∈ windowHeights 0 T,
        if a < x ∧ x ≤ b then phase u (-x) * primeJump A x u else 0 := by
  let s := windowHeights 0 T
  let w := fun x => primeJump A x u
  have he (v : ℝ) (hv : v ≤ T) : markedPrimePrefix A v u = atomicPrefix s w v :=
    prefix_eq_atoms hA hb hv u
  have hi : (∫ v in a..b, phase u (-v) * markedPrimePrefix A v u) =
      ∫ v in a..b, phase u (-v) * atomicPrefix s w v := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro v hv
    exact congrArg (phase u (-v) * ·) (he v (hv.2.le.trans hT))
  calc
    _ = demodulatedIncrement u a b (atomicPrefix s w) := by
      simp only [demodulatedIncrement, he b hT, he a (hab.trans hT), hi]
    _ = _ := demodulated_finite s w hab u

/-- Exact computation of the physical window mass from two signed prefixes. -/
theorem slidingJump_eq_signedPrefixIncrement {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (T u t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    slidingJump (windowHeights 0 T) (jumpExcess A u) h t =
      signedPrefixIncrement u (min t T) (min (t+h) T)
        (fun v => markedPrimePrefix A v u) (fun v => markedPrimePrefix A v 0) := by
  classical
  let a := min t T
  let b := min (t+h) T
  have hab : a ≤ b := min_le_min_right _ (by linarith : t ≤ t+h)
  have hT : b ≤ T := min_le_right _ _
  have hzero := demodulated_markedPrimePrefix hA hb hab hT 0
  simp only [demodulatedIncrement, phase_zero, one_mul, Complex.ofReal_zero, zero_mul,
    add_zero] at hzero
  change slidingJump _ _ _ _ = signedPrefixIncrement u a b _ _
  rw [slidingJump_eq, signedPrefixIncrement, demodulated_markedPrimePrefix hA hb hab hT,
    hzero, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨ρ, hρ, he⟩ := Finset.mem_image.mp hx
  have hxT : x ≤ T := he ▸ (mem_cutoff.mp (Finset.mem_filter.mp hρ).1).2.2
  have hw : (a < x ∧ x ≤ b) ↔ (t < x ∧ x ≤ t+h) := by
    simp [a, b, hxT, not_lt_of_ge hxT]
  by_cases hin : t < x ∧ x ≤ t + h <;> simp [hw, hin, jumpExcess, jumpMoment]

/-- Uniform perturbation of a marked prefix on the closed interval.
The counting prefix only needs accuracy at the two endpoints. -/
theorem signedPrefixIncrement_error {u a b ε δ : ℝ} (hab : a ≤ b)
    {P P' Q Q' : ℝ → ℂ} (hP : IntervalIntegrable P volume a b)
    (hP' : IntervalIntegrable P' volume a b)
    (hε : ∀ v ∈ Icc a b, ‖P v - P' v‖ ≤ ε)
    (ha : ‖Q a - Q' a‖ ≤ δ) (hb : ‖Q b - Q' b‖ ≤ δ) :
    |signedPrefixIncrement u a b P Q - signedPrefixIncrement u a b P' Q'| ≤
      (2 + |u| * (b-a)) * ε + 2*δ := by
  have ha' := hε a ⟨le_rfl, hab⟩
  have hb' := hε b ⟨hab, le_rfl⟩
  let c : ℂ := (u : ℂ) * Complex.I
  have hc : ‖c‖ = |u| := by simp [c, Real.norm_eq_abs]
  have hi : (∫ v in a..b, phase u (-v) * (P v - P' v)) =
      (∫ v in a..b, phase u (-v) * P v) - (∫ v in a..b, phase u (-v) * P' v) := by
    simp only [mul_sub]
    exact intervalIntegral.integral_sub (hP.continuousOn_mul (phase_cont u).continuousOn)
      (hP'.continuousOn_mul (phase_cont u).continuousOn)
  have herr : ‖∫ v in a..b, phase u (-v) * (P v - P' v)‖ ≤ ε * (b-a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [uIoc_of_le hab] at hv
    simpa [norm_mul] using hε v ⟨hv.1.le, hv.2⟩
  have he : demodulatedIncrement u a b P - demodulatedIncrement u a b P' =
      phase u (-b) * (P b - P' b) - phase u (-a) * (P a - P' a) +
        c * (∫ v in a..b, phase u (-v) * (P v - P' v)) := by
    rw [hi]
    unfold demodulatedIncrement c
    ring
  have hmarked : ‖demodulatedIncrement u a b P - demodulatedIncrement u a b P'‖ ≤
      (2 + |u| * (b-a)) * ε := by
    rw [he]
    calc
      _ ≤ (‖phase u (-b) * (P b - P' b)‖ + ‖phase u (-a) * (P a - P' a)‖) +
          ‖c * (∫ v in a..b, phase u (-v) * (P v - P' v))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (ε + ε) + |u| * (ε * (b-a)) := by
        simp only [norm_mul, phase_norm, one_mul, hc]
        exact add_le_add (add_le_add hb' ha') (mul_le_mul_of_nonneg_left herr (abs_nonneg _))
      _ = _ := by ring
  have hcount : ‖(Q b - Q a) - (Q' b - Q' a)‖ ≤ 2*δ := by
    rw [show (Q b - Q a) - (Q' b - Q' a) = (Q b - Q' b) - (Q a - Q' a) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hb ha).trans_eq (by ring))
  have hs : signedPrefixIncrement u a b P Q - signedPrefixIncrement u a b P' Q' =
      (demodulatedIncrement u a b P - demodulatedIncrement u a b P').re -
        ((Q b - Q a) - (Q' b - Q' a)).re := by
    simp only [signedPrefixIncrement, Complex.sub_re]
    ring
  rw [hs]
  exact (abs_sub _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans hmarked)
    ((Complex.abs_re_le_norm _).trans hcount))

/-- Error of reading an actual forward window, including the upper cutoff. -/
theorem slidingJump_approximation {A T t h u ε δ : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hh : 0 ≤ h) {P Q : ℝ → ℂ}
    (hP : IntervalIntegrable P volume (min t T) (min (t+h) T))
    (hε : ∀ v ∈ Icc (min t T) (min (t+h) T), ‖markedPrimePrefix A v u - P v‖ ≤ ε)
    (hδ : ∀ v ∈ ({min t T, min (t+h) T} : Set ℝ), ‖markedPrimePrefix A v 0 - Q v‖ ≤ δ) :
    |slidingJump (windowHeights 0 T) (jumpExcess A u) h t -
      signedPrefixIncrement u (min t T) (min (t+h) T) P Q| ≤
      (2 + |u| * (min (t+h) T - min t T)) * ε + 2*δ := by
  have hab := min_le_min_right T (by linarith : t ≤ t+h)
  rw [slidingJump_eq_signedPrefixIncrement hA hb T u t hh]
  exact signedPrefixIncrement_error hab (markedPrefix_intervalIntegrable hA hb hab u)
    hP hε (hδ _ (by simp)) (hδ _ (by simp))

/-- info: 'RiemannResearch.Analysis.PrimeMellinIntegratedPrefix.slidingJump_eq_signedPrefixIncrement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slidingJump_eq_signedPrefixIncrement

/-- info: 'RiemannResearch.Analysis.PrimeMellinIntegratedPrefix.signedPrefixIncrement_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedPrefixIncrement_error

end RiemannResearch.Analysis.PrimeMellinIntegratedPrefix
