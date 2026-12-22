import RiemannResearch.Analysis.ActualZeroAbelPairing
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.MarkedHalfMass
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform comparison of the actual ordinate trace with the gamma density

The counting discrepancy and both terms of its Abel transform are kept
before taking norms. The positive ordinate prefix includes its right
endpoint and repeats each zero by its analytic multiplicity. No RH is used.
-/

noncomputable section
open MeasureTheory Zeta23

namespace RiemannResearch.Analysis.OrdinateGammaTrace
open ZeroOrdinate ActualZeroOrdinate ActualZeroDiscrepancy ActualZeroAbelPairing
open IntegratedCountingPairing MarkedHalfMass

def gammaTrace (T u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (mu t : ℂ) * phase u t

def velocity (u t : ℝ) : ℂ := phase u t * ((u : ℂ) * Complex.I)

private theorem phase_diff (u t : ℝ) :
    HasDerivAt (phase u) (velocity u t) t := by
  have hd : HasDerivAt (fun s : ℝ => u * s) u t := by
    simpa using (hasDerivAt_id' t).const_mul u
  exact (hd.ofReal_comp.mul_const Complex.I).cexp

private theorem smooth_diff (t : ℝ) : HasDerivAt smoothCount (mu t) t := by
  have hc := RvM.mu_continuous gammaFacts
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The signed discrepancy, including the full endpoint contribution. -/
theorem signed_error {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    ordinateSum T u - gammaTrace T u =
      (discrepancy T : ℂ) * phase u T -
        ∫ t in (0 : ℝ)..T, (discrepancy t : ℂ) * velocity u t := by
  have hp : Continuous (phase u) := continuous_iff_continuousAt.mpr
    fun t => (phase_diff u t).continuousAt
  have hv : Continuous (velocity u) := hp.mul continuous_const
  have hs : Continuous (fun t => (smoothCount t : ℂ)) :=
    Complex.continuous_ofReal.comp smoothCount_continuous
  have hm : Continuous (fun t => (mu t : ℂ)) :=
    Complex.continuous_ofReal.comp (RvM.mu_continuous gammaFacts)
  have hi : IntervalIntegrable (fun t => (smoothCount t : ℂ) * velocity u t) volume 0 T :=
    (hs.mul hv).intervalIntegrable (μ := volume) 0 T
  have hj : IntervalIntegrable (fun t => (mu t : ℂ) * phase u t) volume 0 T :=
    (hm.mul hp).intervalIntegrable (μ := volume) 0 T
  have hn := count_mul_intervalIntegrable hT (hv.intervalIntegrable 0 T)
  have hprod (t : ℝ) (_ : t ∈ Set.uIcc 0 T) :
      HasDerivAt (fun s => (smoothCount s : ℂ) * phase u s)
        ((mu t : ℂ) * phase u t + (smoothCount t : ℂ) * velocity u t) t :=
    (smooth_diff t).ofReal_comp.mul (phase_diff u t)
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hj.add hi)
  have h0 : smoothCount 0 = 0 := by simp [smoothCount]
  rw [intervalIntegral.integral_add hj hi, h0, Complex.ofReal_zero, zero_mul, sub_zero] at hmain
  have he := abelPairing_count_eq_actual_sum hT (fun t _ => phase_diff u t)
    (hv.intervalIntegrable 0 T)
  have hc : cutoff 0 = ∅ := by
    ext z
    simp only [mem_cutoff, Finset.notMem_empty, iff_false]
    exact fun h => (not_lt_of_ge h.2.2) h.2.1
  have hz : Ncount 0 0 = 0 := by rw [count_eq_sum, hc]; simp
  dsimp only [abelPairing] at he
  rw [hz, Nat.cast_zero, zero_mul, sub_zero] at he
  have hdisc (t : ℝ) : (discrepancy t : ℂ) =
      (Ncount 0 t : ℂ) - (smoothCount t : ℂ) := by
    simp [discrepancy]
  unfold ordinateSum gammaTrace
  rw [← he]
  simp only [hdisc, sub_mul]
  rw [intervalIntegral.integral_sub hn hi, ← hmain]
  ring

/-- A single constant for every height and every real frequency. -/
theorem uniform_trace :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 0 ≤ T →
      ‖ordinateSum T u - gammaTrace T u‖ ≤
        C * (1 + Real.log (T+4)) * (1 + T * |u|) := by
  obtain ⟨C,hC,h⟩ := exists_abs_discrepancy_le_log
  refine ⟨C,hC,?_⟩
  intro T u ht
  let B := C * (1 + Real.log (T+4))
  have hd (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) : ‖(discrepancy t : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (h t ht0).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.log_le_log (by linarith) (by linarith))) hC.le)
  have hpoint (t : ℝ) (hmem : t ∈ Set.uIoc 0 T) :
      ‖(discrepancy t : ℂ) * velocity u t‖ ≤ B * |u| := by
    rw [Set.uIoc_of_le ht] at hmem
    rw [norm_mul, velocity, norm_mul, phase_norm, one_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real u, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hd t hmem.1.le hmem.2) (abs_nonneg u)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [sub_zero, abs_of_nonneg ht] at hi
  rw [signed_error ht u]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, phase_norm, mul_one]
  change _ ≤ B * (1 + T * |u|)
  refine (add_le_add (hd T ht le_rfl) hi).trans ?_
  exact le_of_eq (by ring)

/-- Cosine mark per actual label, with no simplicity hypothesis. -/
theorem normalized_cosine :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 0 ≤ T → 0 < (Ncount 0 T : ℝ) →
      |waveRe T u / Ncount 0 T - (gammaTrace T u).re / Ncount 0 T| ≤
        C * (1 + Real.log (T+4)) * (1 + T * |u|) / Ncount 0 T := by
  obtain ⟨C,hC,h⟩ := uniform_trace
  refine ⟨C,hC,?_⟩
  intro T u ht hn
  rw [← sub_div, abs_div, abs_of_pos hn, waveRe, ← Complex.sub_re]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (h T u ht)) hn.le

/--
info: 'RiemannResearch.Analysis.OrdinateGammaTrace.signed_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_error

/--
info: 'RiemannResearch.Analysis.OrdinateGammaTrace.uniform_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_trace

/--
info: 'RiemannResearch.Analysis.OrdinateGammaTrace.normalized_cosine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalized_cosine

end RiemannResearch.Analysis.OrdinateGammaTrace
