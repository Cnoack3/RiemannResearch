import RiemannResearch.RH.ParetoLCMPalmBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Positive trace correction from the linear mode

In the centered Fourier gauge, the normalized linear polynomial is
sqrt(12) t on [-1/2,1/2]. Its sine coefficient is twice the half-interval
integral times sqrt(12). The lower comparison with the running-LCM
deficit is a separate input.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.SparseComposite

def linearModeMass (x : ℝ) : ℝ :=
  48 * (∫ t in Icc (0 : ℝ) (1 / 2), t * Real.sin (2 * Real.pi * x * t)) ^ 2

theorem continuous_linearModeMass : Continuous linearModeMass := by
  unfold linearModeMass
  have hi : Continuous (fun x : ℝ =>
      ∫ t in Icc (0 : ℝ) (1 / 2), t * Real.sin (2 * Real.pi * x * t)) :=
    continuous_parametric_integral_of_continuous
      (f := fun x t : ℝ => t * Real.sin (2 * Real.pi * x * t))
      (by unfold Function.uncurry; fun_prop) isCompact_Icc
  exact continuous_const.mul (hi.pow 2)

theorem linearModeMass_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < linearModeMass x := by
  let f (t : ℝ) := t * Real.sin (2 * Real.pi * x * t)
  have hpos (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2) : 0 < f t := by
    have hx0 := hx.1
    unfold f
    apply mul_pos ht
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have h1 : 2 * x * t < 1 := by nlinarith [hx.2]
    linarith [mul_lt_mul_of_pos_left h1 Real.pi_pos]
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) (1 / 2))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simp [f]
    · exact (hpos t h ht.2).le
  have hi : IntegrableOn f (Icc 0 (1 / 2)) :=
    (show Continuous f by unfold f; fun_prop).continuousOn.integrableOn_Icc
  have hp : 0 < ∫ t in Icc (0 : ℝ) (1 / 2), f t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
    have hvol : 0 < volume (Ioo (0 : ℝ) (1 / 2)) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      norm_num
    apply lt_of_lt_of_le hvol
    apply measure_mono
    intro t ht
    exact ⟨(hpos t ht.1 ht.2.le).ne', ht.1.le, ht.2.le⟩
  unfold linearModeMass
  exact mul_pos (by norm_num) (pow_pos hp 2)

theorem linearModeTrace_pos {W : Set ℝ} (hW : W ⊆ Ioo (0 : ℝ) 1)
    (hvol : 0 < volume W) :
    0 < ∫ x in W, linearModeMass x := by
  have hi : IntegrableOn linearModeMass W :=
    continuous_linearModeMass.continuousOn.integrableOn_Icc.mono_set
      (hW.trans Ioo_subset_Icc_self)
  have hn : 0 ≤ᵐ[volume.restrict W] linearModeMass := by
    apply Eventually.of_forall
    intro x
    change 0 ≤ linearModeMass x
    unfold linearModeMass
    positivity
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  exact hvol.trans_le (measure_mono fun _ hx => ⟨(linearModeMass_pos (hW hx)).ne', hx⟩)

/-- An asymptotic lower comparison with the first extra Fourier mode
already forces an eventual strict deficit on the same window. -/
theorem lcmPalmDeficit_floor_of_linearMode {c : ℝ} {W : Set ℝ}
    (hW : W ⊆ Ioo (0 : ℝ) 1) (hvol : 0 < volume W)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hl : ∀ᶠ j in atTop,
      (∫ x in W, linearModeMass x) ≤ lcmPalmDeficit j c W + e j) :
    ∃ δ > (0 : ℝ), ∀ᶠ j in atTop, δ < lcmPalmDeficit j c W := by
  have hp := half_pos (linearModeTrace_pos hW hvol)
  refine ⟨_, hp, ?_⟩
  filter_upwards [hl, he.eventually (gt_mem_nhds hp)] with j ha hb
  linarith only [ha, hb]

end RiemannResearch.RH.Pareto.SparseComposite
