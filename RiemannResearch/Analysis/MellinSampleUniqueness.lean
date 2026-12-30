import RiemannResearch.Analysis.MellinSampleRigidity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the cosine Mellin samples

Source: *Mellin sampling at zeta ordinates*, p. 6. We only need the
difference of two probability measures on the compact reading interval.
The product-to-sum formula and Stone–Weierstrass give a real-variable proof.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling

/-- A single frequency separates points. Choose it so the phase takes
values in [0, π], where the cosine is strictly decreasing. -/
theorem exists_injective_probe : ∃ u : ℝ, Function.Injective (probe u) := by
  let M := Real.exp (4 * Real.pi)
  have hM : 1 < M := by
    unfold M
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity)
  have hL : 0 < Real.log (M + 1) := Real.log_pos (by linarith)
  let u := Real.pi / Real.log (M + 1)
  have hu : 0 < u := div_pos Real.pi_pos hL
  have hpos (x : unitInterval) : 0 < M + (x : ℝ) := by linarith [x.property.1]
  have hr (x : unitInterval) : u * Real.log (M + (x : ℝ)) ∈ Icc 0 Real.pi := by
    constructor
    · exact mul_nonneg hu.le (Real.log_pos (by linarith [x.property.1])).le
    · have hs := Real.log_le_log (hpos x) (show M + (x : ℝ) ≤ M + 1 by
        linarith [x.property.2])
      exact (mul_le_mul_of_nonneg_left hs hu.le).trans_eq (div_mul_cancel₀ _ hL.ne')
  refine ⟨u, fun x y h => ?_⟩
  have he := Real.strictAntiOn_cos.injOn (hr x) (hr y) h
  have hl := mul_left_cancel₀ hu.ne' he
  have he' := congrArg Real.exp hl
  rw [Real.exp_log (hpos x), Real.exp_log (hpos y)] at he'
  exact Subtype.ext (add_left_cancel he')

/-- Product to sum identity in the continuous function algebra. -/
theorem probe_mul (u v : ℝ) :
    probe u * probe v = (1 / 2 : ℝ) • (probe (u + v) + probe (u - v)) := by
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply,
    probe, ContinuousMap.coe_mk, smul_eq_mul, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

private def probeSpace : Submodule ℝ C(unitInterval, ℝ) :=
  Submodule.span ℝ (Set.range probe)

private theorem probe_mem (u : ℝ) : probe u ∈ probeSpace :=
  Submodule.subset_span (Set.mem_range_self u)

private theorem zero_probe : probe 0 = 1 := by
  ext x
  simp [probe]

private theorem probe_mul_mem {f g : C(unitInterval, ℝ)}
    (hf : f ∈ probeSpace) (hg : g ∈ probeSpace) : f * g ∈ probeSpace := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ probeSpace)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    rw [probe_mul]
    exact probeSpace.smul_mem _ (probeSpace.add_mem (probe_mem _) (probe_mem _))
  · intro y _
    rw [zero_mul]
    exact probeSpace.zero_mem
  · intro x _
    rw [mul_zero]
    exact probeSpace.zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact probeSpace.add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact probeSpace.add_mem hy hz
  · intro c x y _ _ h
    rw [smul_mul_assoc]
    exact probeSpace.smul_mem _ h
  · intro c x y _ _ h
    rw [mul_smul_comm]
    exact probeSpace.smul_mem _ h

private def probeAlgebra : Subalgebra ℝ C(unitInterval, ℝ) where
  carrier := ↑probeSpace
  zero_mem' := probeSpace.zero_mem
  one_mem' := by rw [← zero_probe]; exact probe_mem _
  add_mem' := fun hx hy => probeSpace.add_mem hx hy
  mul_mem' := fun hx hy => probe_mul_mem hx hy
  algebraMap_mem' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one, ← zero_probe]
    exact probeSpace.smul_mem _ (probe_mem _)

/-- Density of finite real linear combinations of the Mellin probes. -/
theorem probe_span_dense :
    Dense (↑(Submodule.span ℝ (Set.range probe)) : Set C(unitInterval, ℝ)) := by
  obtain ⟨u, hu⟩ := exists_injective_probe
  have hs : probeAlgebra.SeparatesPoints := by
    intro x y hxy
    exact ⟨⇑(probe u), ⟨probe u, probe_mem u, rfl⟩, fun he => hxy (hu he)⟩
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    probeAlgebra hs
  intro f
  change f ∈ probeAlgebra.topologicalClosure
  rw [h]
  exact Set.mem_univ f

private def integrateLaw (P : Law) (f : C(unitInterval, ℝ)) : ℝ :=
  ∫ y, f y ∂(P : Measure unitInterval)

private theorem law_integrable (P : Law) (f : C(unitInterval, ℝ)) :
    Integrable (fun y => f y) (P : Measure unitInterval) :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (ae_of_all _ f.norm_coe_le_norm)

private theorem continuous_integrateLaw (P : Law) : Continuous (integrateLaw P) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds f hε] with g hg
  rw [Metric.mem_ball, dist_eq_norm] at hg
  rw [dist_eq_norm, integrateLaw, integrateLaw, ← integral_sub (law_integrable P g)
    (law_integrable P f)]
  refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans ?_) hg
  have h := integral_mono (law_integrable P (g - f)).norm (integrable_const ‖g - f‖)
    (g - f).norm_coe_le_norm
  simpa using h

private theorem integrateLaw_eq {P Q : Law} (h : ∀ u, gap P Q u = 0)
    (f : C(unitInterval, ℝ)) : integrateLaw P f = integrateLaw Q f := by
  have hc := isClosed_eq (continuous_integrateLaw P) (continuous_integrateLaw Q)
  apply closure_minimal _ hc (probe_span_dense f)
  intro g hg
  change integrateLaw P g = integrateLaw Q g
  refine Submodule.span_induction (p := fun x _ => integrateLaw P x = integrateLaw Q x)
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨u, rfl⟩
    exact sub_eq_zero.mp (h u)
  · simp [integrateLaw]
  · intro x y _ _ hx hy
    unfold integrateLaw at *
    simp only [ContinuousMap.add_apply, integral_add (law_integrable _ x) (law_integrable _ y),
      hx, hy]
  · intro c x _ hx
    unfold integrateLaw at *
    simp only [ContinuousMap.smul_apply, integral_smul, hx]

/-- The real Mellin samples determine a probability law on [0,1]. -/
theorem law_eq_of_gap_zero {P Q : Law} (h : ∀ u, gap P Q u = 0) : P = Q := by
  have ht : Tendsto (fun _ : ℕ => P) atTop (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have he := integrateLaw_eq h f.toContinuousMap
    change Tendsto (fun _ : ℕ => integrateLaw P f.toContinuousMap) atTop
      (𝓝 (integrateLaw Q f.toContinuousMap))
    rw [he]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Page 6: a nonzero difference of reading laws has a nonzero real sample. -/
theorem gap_nonzero {P Q : Law} (h : P ≠ Q) : ∃ u, gap P Q u ≠ 0 := by
  by_contra! hn
  exact h (law_eq_of_gap_zero hn)

end RiemannResearch.Analysis.UnitProbe.MellinSampling
