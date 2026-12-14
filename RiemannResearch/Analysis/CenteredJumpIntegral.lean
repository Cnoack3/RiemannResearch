import RiemannResearch.Analysis.CenteredJumpKernel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Integral interpretation of the centered jump Gram form

Source: the finite jump formula in `NYMAN_FOLDED_SPECTRUM.md`.
We prove its analytic kernel calculation and finite-sum assembly for real
coefficients. The indicator uses `(0,a]`; on `(0,1]` it agrees almost
everywhere with the strict indicator in the paper. The endpoint choice
does not change any integral.

This module does not assert that the local moment or pairing hypotheses
in `CenteredJumpKernel` hold for an unspecified Nyman coefficient vector.

-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace RiemannResearch.Analysis.CenteredJumpKernel

/-- The initial segment indicator, with an endpoint convention convenient
for restriction of Lebesgue measure. -/
def initialStep (a u : ℝ) : ℝ :=
  (Ioc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) u

/-- A single centered jump on the unit interval. -/
def centeredJump (a u : ℝ) : ℝ := initialStep a u - a

private theorem unit_integrable_const (c : ℝ) :
    IntegrableOn (fun _ : ℝ => c) (Ioc (0 : ℝ) 1) :=
  integrableOn_const (by simp)

theorem initialStep_integrable (a : ℝ) :
    IntegrableOn (initialStep a) (Ioc (0 : ℝ) 1) :=
  (unit_integrable_const 1).indicator measurableSet_Ioc

theorem centeredJump_integrable (a : ℝ) :
    IntegrableOn (centeredJump a) (Ioc (0 : ℝ) 1) :=
  (initialStep_integrable a).sub (unit_integrable_const a)

theorem initialStep_mul (a b u : ℝ) :
    initialStep a u * initialStep b u = initialStep (min a b) u := by
  by_cases h₀ : 0 < u <;> by_cases ha : u ≤ a <;> by_cases hb : u ≤ b <;>
    simp [initialStep, Set.indicator, Set.mem_Ioc, h₀, ha, hb]

/-- The strict-step convention agrees away from the endpoint. -/
theorem centeredJump_ae_strict (a : ℝ) :
    ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
      centeredJump a u = (if u < a then (1 : ℝ) else 0) - a := by
  filter_upwards [ae_restrict_mem (μ := volume)
      (show MeasurableSet (Ioc (0 : ℝ) 1) from measurableSet_Ioc),
    Measure.ae_ne (volume.restrict (Ioc (0 : ℝ) 1)) a] with u hu hne
  by_cases h : u < a
  · rw [centeredJump, initialStep, indicator_of_mem (show u ∈ Ioc (0 : ℝ) a from ⟨hu.1, h.le⟩), if_pos h]
  · have hout : u ∉ Ioc (0 : ℝ) a := by
      rintro ⟨_, hle⟩
      exact h (lt_of_le_of_ne hle hne)
    rw [centeredJump, initialStep, indicator_of_notMem hout, if_neg h]

theorem integral_initialStep {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (∫ u in Ioc (0 : ℝ) 1, initialStep a u) = a := by
  unfold initialStep
  rw [integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl ha₁),
    setIntegral_const, Real.volume_real_Ioc]
  simp only [sub_zero, max_eq_left ha₀, smul_eq_mul, mul_one]

theorem integral_centeredJump {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (∫ u in Ioc (0 : ℝ) 1, centeredJump a u) = 0 := by
  unfold centeredJump
  rw [integral_sub (initialStep_integrable a) (unit_integrable_const a),
    integral_initialStep ha₀ ha₁, setIntegral_const, Real.volume_real_Ioc]
  norm_num

private theorem centeredJump_mul (a b u : ℝ) :
    centeredJump a u * centeredJump b u =
      initialStep (min a b) u - b * initialStep a u -
        a * initialStep b u + a * b := by
  unfold centeredJump
  rw [← initialStep_mul a b u]
  ring

theorem centeredJump_mul_integrable (a b : ℝ) :
    IntegrableOn (fun u => centeredJump a u * centeredJump b u)
      (Ioc (0 : ℝ) 1) := by
  have h₁ : IntegrableOn
      (fun u => initialStep (min a b) u - b * initialStep a u) (Ioc (0 : ℝ) 1) :=
    (initialStep_integrable (min a b)).sub' ((initialStep_integrable a).const_mul b)
  have h₂ : IntegrableOn
      (fun u => initialStep (min a b) u - b * initialStep a u - a * initialStep b u)
      (Ioc (0 : ℝ) 1) := h₁.sub' ((initialStep_integrable b).const_mul a)
  have h₃ : IntegrableOn
      (fun u => initialStep (min a b) u - b * initialStep a u - a * initialStep b u + a * b)
      (Ioc (0 : ℝ) 1) := h₂.fun_add (unit_integrable_const (a * b))
  simpa only [centeredJump_mul] using! h₃

/-- The exact covariance kernel of two centered jumps. -/
theorem integral_centeredJump_mul {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    (∫ u in Ioc (0 : ℝ) 1, centeredJump a u * centeredJump b u) =
      kernel a b := by
  have h₁ : IntegrableOn
      (fun u => initialStep (min a b) u - b * initialStep a u) (Ioc (0 : ℝ) 1) :=
    (initialStep_integrable (min a b)).sub' ((initialStep_integrable a).const_mul b)
  have h₂ : IntegrableOn
      (fun u => initialStep (min a b) u - b * initialStep a u - a * initialStep b u)
      (Ioc (0 : ℝ) 1) := h₁.sub' ((initialStep_integrable b).const_mul a)
  simp_rw [centeredJump_mul]
  rw [integral_add h₂ (unit_integrable_const (a * b)),
    integral_sub h₁ ((initialStep_integrable b).const_mul a),
    integral_sub (initialStep_integrable (min a b))
      ((initialStep_integrable a).const_mul b),
    integral_const_mul, integral_const_mul,
    integral_initialStep (le_min ha₀ hb₀) ((min_le_left a b).trans ha₁),
    integral_initialStep ha₀ ha₁, integral_initialStep hb₀ hb₁,
    setIntegral_const, Real.volume_real_Ioc]
  norm_num [kernel] <;> ring

section Finite

variable {ι : Type*}

/-- Analytic realization of the entire signed finite Gram form. -/
theorem integral_centeredJump_sum_sq (s : Finset ι) (a w : ι → ℝ)
    (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∀ i ∈ s, a i ≤ 1) :
    (∫ u in Ioc (0 : ℝ) 1,
      (∑ i ∈ s, w i * centeredJump (a i) u) ^ 2) = gram s a w := by
  classical
  have h (i j : ι) : IntegrableOn
      (fun u => (w i * w j) * (centeredJump (a i) u * centeredJump (a j) u))
      (Ioc (0 : ℝ) 1) :=
    (centeredJump_mul_integrable (a i) (a j)).const_mul (w i * w j)
  have hexpand (u : ℝ) :
      (∑ i ∈ s, w i * centeredJump (a i) u) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s,
          (w i * w j) * (centeredJump (a i) u * centeredJump (a j) u) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  unfold gram
  simp_rw [hexpand]
  rw [integral_finsetSum s (fun i _ =>
    integrable_finsetSum s (fun j _ => h i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum s (fun j _ => h i j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul,
    integral_centeredJump_mul (ha₀ i hi) (ha₁ i hi) (ha₀ j hj) (ha₁ j hj)]

/-- Positive semidefiniteness follows from the actual squared integral,
including all signed off-diagonal terms. -/
theorem gram_nonneg (s : Finset ι) (a w : ι → ℝ)
    (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∀ i ∈ s, a i ≤ 1) :
    0 ≤ gram s a w := by
  rw [← integral_centeredJump_sum_sq s a w ha₀ ha₁]
  exact integral_nonneg fun _ => sq_nonneg _

/-- With zero local coefficient mass the signed distance form controls
the remaining first moment, rather than being replaced by absolute values. -/
theorem firstMoment_sq_le_neg_distance (s : Finset ι) (a w : ι → ℝ)
    (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∀ i ∈ s, a i ≤ 1)
    (hmass : mass s w = 0) :
    firstMoment s a w ^ 2 ≤ -(distanceForm s a w / 2) := by
  have h := gram_nonneg s a w ha₀ ha₁
  rw [gram_zero_mass s a w hmass] at h
  linarith only [h]

end Finite

end RiemannResearch.Analysis.CenteredJumpKernel
