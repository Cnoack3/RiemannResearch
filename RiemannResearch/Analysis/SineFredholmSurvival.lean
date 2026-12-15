import RiemannResearch.Analysis.GUEHermiteOrdinaryVoid
import RiemannResearch.Analysis.GUEHermitePalmPositivity
import RiemannResearch.Analysis.SineOccupationPalm
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.SinePalmJointGapFredholm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiating the sine void and integrating the reduced Palm survival

Source: user-provided argument, 15 December 2026. The minimum-coordinate
partition in SineOccupationPalm implements the boundary Schur complement
by translation. Its integrated series identity and continuity of the Palm
survival suffice for differentiation, including a right derivative at zero.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open SinePalmGapBlockSieve

theorem sineFredholmVoid_zero : sineFredholmVoid 0 = 1 := by
  have h := sine_occupation_integral (le_refl (0 : ℝ))
  simp only [Ioc_self, setIntegral_empty] at h
  exact (sub_eq_zero.mp h).symm

theorem continuous_palm_survival :
    Continuous (fun t : ℝ => palmTwoGapVoid 0 (max t 0)) := by
  have hc : Continuous (fun t : ℝ => palmFirstGapCDF (max t 0)) :=
    continuousOn_palmFirstGapCDF.comp_continuous (by fun_prop) (fun t => le_max_right t 0)
  have he : Continuous (fun t : ℝ => 1 - palmFirstGapCDF (max t 0)) :=
    continuous_const.sub hc
  simpa only [palmFirstGapCDF, sub_sub_cancel] using he

/-- The endpoint formula also holds as a right derivative at zero. -/
theorem sineFredholmVoid_hasDerivWithinAt {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt sineFredholmVoid (-(palmTwoGapVoid 0 s)) (Ici 0) s := by
  let f (t : ℝ) := palmTwoGapVoid 0 (max t 0)
  have hc : Continuous f := continuous_palm_survival
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he (x : ℝ) (hx : 0 ≤ x) : sineFredholmVoid x = 1 - ∫ t in (0:ℝ)..x, f t := by
    rw [intervalIntegral.integral_of_le hx, ← sub_sub_cancel 1 (sineFredholmVoid x),
      sine_occupation_integral hx]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp only [f, max_eq_left ht.1.le]
  have hf : f s = palmTwoGapVoid 0 s := by simp only [f, max_eq_left hs]
  rw [← hf]
  exact (h.const_sub 1).hasDerivWithinAt.congr (fun x hx => he x hx) (he s hs)

theorem sineFredholmVoid_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt sineFredholmVoid (-(palmTwoGapVoid 0 s)) s :=
  (sineFredholmVoid_hasDerivWithinAt hs.le).hasDerivAt (Ici_mem_nhds hs)

theorem sineFredholmVoid_deriv {s : ℝ} (hs : 0 < s) :
    -deriv sineFredholmVoid s = palmTwoGapVoid 0 s := by
  rw [(sineFredholmVoid_hasDerivAt hs).deriv, neg_neg]

theorem sineFredholmVoid_derivWithin_zero :
    derivWithin sineFredholmVoid (Ici 0) 0 = -1 := by
  rw [(sineFredholmVoid_hasDerivWithinAt le_rfl).derivWithin (uniqueDiffWithinAt_Ici _),
    SinePalmJointGap.palmTwoGapVoid_zero_zero]

/-- The tail integral is the ordinary determinant, with no process assumption. -/
theorem integral_palm_survival {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in Ioi s, palmTwoGapVoid 0 t) = sineFredholmVoid s := by
  have hc := (sineFredholmVoid_hasDerivWithinAt hs).continuousWithinAt.mono
    (Ici_subset_Ici.mpr hs)
  have hd : ∀ t ∈ Ioi s, HasDerivAt (fun u => -sineFredholmVoid u) (palmTwoGapVoid 0 t) t := by
    intro t ht
    have h := (sineFredholmVoid_hasDerivAt (hs.trans_lt ht)).neg
    rw [neg_neg] at h
    exact h
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg hc.neg hd
    (fun t ht => palmTwoGapVoid_nonneg (hs.trans ht.le)) sineFredholmVoid_tendsto.neg

theorem integral_palm_survival_one : (∫ t in Ioi (0:ℝ), palmTwoGapVoid 0 t) = 1 := by
  rw [integral_palm_survival le_rfl, sineFredholmVoid_zero]

theorem integrableOn_palm_survival : IntegrableOn (palmTwoGapVoid 0) (Ioi 0) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans integral_palm_survival_one)

/-- In particular this is the exact target of the two-width comparison
when the right endpoint is twice the left endpoint. -/
theorem sineFredholmVoid_sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    sineFredholmVoid s - sineFredholmVoid t = ∫ x in Ioc s t, palmTwoGapVoid 0 x := by
  have hi : IntegrableOn (palmTwoGapVoid 0) (Ioi s) :=
    integrableOn_palm_survival.mono_set (Ioi_subset_Ioi hs)
  have he : Ioi s \ Ioi t = Ioc s t := by ext x; simp
  rw [← integral_palm_survival hs, ← integral_palm_survival (hs.trans hst),
    ← setIntegral_sdiff measurableSet_Ioi hi (Ioi_subset_Ioi hst), he]

/-- Monotonicity bounds the point survival by the preceding unit average. -/
theorem palm_survival_exp_bound {s : ℝ} (hs : 1 ≤ s) :
    palmTwoGapVoid 0 s ≤ Real.exp (1 - s) := by
  have ha : 0 ≤ s - 1 := sub_nonneg.mpr hs
  have hb : s - 1 ≤ s := by linarith
  have hi : IntegrableOn (palmTwoGapVoid 0) (Ioc (s - 1) s) :=
    integrableOn_palm_survival.mono_set fun _ h => ha.trans_lt h.1
  have h := setIntegral_mono_on
    (show IntegrableOn (fun _ => palmTwoGapVoid 0 s) (Ioc (s - 1) s)
      from integrableOn_const (by simp)) hi measurableSet_Ioc
    (fun t ht => palm_survival_antitone (ha.trans ht.1.le) (ha.trans hb) ht.2)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hb, sub_sub_cancel, one_smul,
    ← sineFredholmVoid_sub ha hb] at h
  have hu := (sineFredholmVoid_bounds ha).2
  rw [neg_sub] at hu
  exact h.trans ((sub_le_self _ (sineFredholmVoid_bounds (ha.trans hb)).1).trans hu)

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.sineFredholmVoid_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineFredholmVoid_deriv

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.integral_palm_survival' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_palm_survival

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.sineFredholmVoid_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineFredholmVoid_tendsto

end RiemannResearch.Analysis.PrimeCountingWindow
