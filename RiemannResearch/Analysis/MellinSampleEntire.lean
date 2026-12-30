import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.OrdinateTailInterpolation
import RiemannResearch.Analysis.OrdinateTailApproximation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.DiscreteSubset

/-!
# The even Mellin transform of a reading law

Source: *Mellin sampling at zeta ordinates*, page 6. We use the entire
extension to propagate exact equalities from any positive ordinate tail.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open OrdinateRigidity

def logShift : C(unitInterval, ℝ) :=
  ⟨fun y => Real.log (Real.exp (4 * Real.pi) + (y : ℝ)), by
    apply (continuous_const.add continuous_subtype_val).log
    intro y
    exact (add_pos_of_pos_of_nonneg (Real.exp_pos _) y.property.1).ne'⟩

private theorem int_map (P : Law) (f : C(unitInterval, ℂ)) :
    Integrable f (P : Measure unitInterval) :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => f.norm_coe_le_norm x)

private def linMean (P : Law) : C(unitInterval, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂(P : Measure unitInterval)
  map_add' f g := integral_add (int_map P f) (int_map P g)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, integral_smul, RingHom.id_apply]

def liftMean (P : Law) : C(unitInterval, ℂ) →L[ℂ] ℂ :=
  (linMean P).mkContinuous 1 (fun f => by
    simpa only [linMean, LinearMap.coe_mk, AddHom.coe_mk, probReal_univ, one_mul, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (P : Measure unitInterval))
        (C := ‖f‖) (f := fun x => f x) (Eventually.of_forall fun x => f.norm_coe_le_norm x)))

def pairPhase (z : ℂ) := mellinPhase logShift z + mellinPhase logShift (-z)

def extension (P Q : Law) (z : ℂ) := (liftMean P - liftMean Q) (pairPhase z)

theorem entire_extension (P Q : Law) : Differentiable ℂ (extension P Q) := by
  have h := mellinPhase_differentiable logShift
  exact (liftMean P - liftMean Q).differentiable.comp
    (h.add (h.comp (differentiable_id.neg)))

theorem pairPhase_apply (u : ℝ) (x : unitInterval) :
    pairPhase (u : ℂ) x = 2 * (probe u x : ℂ) := by
  rw [pairPhase, ContinuousMap.add_apply, mellinPhase_apply, mellinPhase_apply]
  change _ = 2 * (Real.cos (u * logShift x) : ℂ)
  rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.cos]
  rw [show -Complex.I * (u : ℂ) * (logShift x : ℂ) =
     -((u : ℂ) * logShift x) * Complex.I by ring,
    show -Complex.I * -(u : ℂ) * (logShift x : ℂ) =
    (u : ℂ) * logShift x * Complex.I by ring]
  ring

theorem liftMean_pairPhase (P : Law) (u : ℝ) :
    liftMean P (pairPhase u) = 2 * (sample u P : ℂ) := by
  change (∫ x, pairPhase u x ∂(P : Measure unitInterval)) = _
  simp only [pairPhase_apply, integral_const_mul, integral_complex_ofReal, sample]

theorem extension_real (P Q : Law) (u : ℝ) :
    extension P Q u = 2 * (gap P Q u : ℂ) := by
  change liftMean P (pairPhase u) - liftMean Q (pairPhase u) = _
  rw [liftMean_pairPhase, liftMean_pairPhase,
    gap, Complex.ofReal_sub, mul_sub]

theorem extension_bound (P Q : Law) (z : ℂ) :
    ‖extension P Q z‖ ≤ max 1 (2 * ‖liftMean P - liftMean Q‖) *
      Real.exp (‖logShift‖ * ‖z‖) := by
  have h := mellinPhase_bound logShift (-z)
  rw [norm_neg] at h
  apply ((liftMean P - liftMean Q).le_opNorm (pairPhase z)).trans
  have hp := (norm_add_le _ _).trans (add_le_add (mellinPhase_bound logShift z) h)
  rw [← two_mul] at hp
  apply (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
  rw [← mul_assoc, mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem gap_zero_of_tail (P Q : Law) (H : ℝ)
    (h : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → H < ρ.im → gap P Q ρ.im = 0)
    (u : ℝ) : gap P Q u = 0 := by
  have ht := tail_unique H _ (entire_extension P Q) (le_max_left _ _) (norm_nonneg _)
    (extension_bound P Q) (fun ρ hρ hp hh => by
      rw [extension_real, h ρ hρ hp hh, Complex.ofReal_zero, mul_zero]) u
  rw [extension_real] at ht
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by norm_num))

theorem continuous_real_gap (P Q : Law) : Continuous (gap P Q) := by
  have h : Continuous (fun u : ℝ => (extension P Q u).re / 2) :=
    (Complex.continuous_re.comp
      ((entire_extension P Q).continuous.comp Complex.continuous_ofReal)).div_const _
  convert h using 1
  ext u
  rw [extension_real]
  simp

theorem gap_ae {P Q : Law} (h : ∃ u : ℝ, gap P Q u ≠ 0) :
    ∀ᵐ t, gap P Q t ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  have ha : AnalyticOnNhd ℂ (extension P Q) univ :=
    fun z _ => (entire_extension P Q).analyticAt z
  have hn : ¬ EqOn (extension P Q) 0 univ := by
    intro he
    have he' : extension P Q u = 0 := he (mem_univ (u : ℂ))
    rw [extension_real] at he'
    exact hu (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (by norm_num)))
  have hd := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left hn
  let Z := {z : ℂ | extension P Q z = 0}
  have hz : Zᶜ ∈ codiscrete ℂ := hd
  let B (n : ℕ) := Metric.closedBall (0 : ℂ) n
  have hf (n : ℕ) : (B n \ Zᶜ).Finite := by
    have hb : IsCompact (B n) := isCompact_closedBall _ _
    exact hb.finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (subset_univ (B n)) hz)
  have hzc : Z.Countable := by
    apply (Set.countable_iUnion (fun n => (hf n).countable)).mono
    intro z hZ
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z (0 : ℂ))
    exact mem_iUnion.mpr ⟨n, Metric.mem_closedBall.mpr hn.le, fun hnz => hnz hZ⟩
  have hc : {u : ℝ | gap P Q u = 0}.Countable := by
    apply (hzc.preimage Complex.ofReal_injective).mono
    intro t ht
    change gap P Q t = 0 at ht
    change extension P Q (t : ℂ) = 0
    rw [extension_real, ht, Complex.ofReal_zero, mul_zero]
  rw [ae_iff]
  simp only [not_ne_iff]
  exact hc.measure_zero (volume : Measure ℝ)

end RiemannResearch.Analysis.UnitProbe.MellinSampling
