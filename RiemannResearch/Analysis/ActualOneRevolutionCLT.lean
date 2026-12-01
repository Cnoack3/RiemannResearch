/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.FunProp

/-!
# Joint one-revolution window CLT for actual zeta harmonics

For a random start `t = T ξ` with `ξ` uniform on [1,2], choose
`u → ∞`, `u = o(log T)`, `H = 2π/u` and `m = log(T)/u`. The count and
each prescribed nonzero integer centered phase share their endpoint jumps.
Maples and Rodgers, arXiv:1404.3080, Theorem 1.2 and Section 3, supply the
analytic scalar CLT and control of normalized contrasts as explained in the
associated site proof. The scalar CLT and contrast convergence enter the
theorem below as explicit hypotheses. The formal argument verifies the
finite union estimate, joint distributional transfer and measurable
actual-zero sums, retaining analytic multiplicities and both endpoints.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.OneRevolutionCLT

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem finite_contrasts_tendstoInMeasure [Fintype J]
    {E : ℕ → Ω → J → ℂ}
    (hE : ∀ j, TendstoInMeasure μ (fun n x => E n x j) atTop 0) :
    TendstoInMeasure μ E atTop 0 := by
  classical
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  have hcoord (j : J) : Tendsto (fun n => μ {x | ε ≤ ‖E n x j‖}) atTop (𝓝 0) := by
    simpa using (tendstoInMeasure_iff_norm.mp (hE j)) ε hε
  have hsum : Tendsto (fun n => ∑ j, μ {x | ε ≤ ‖E n x j‖}) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun j _ => hcoord j))
  have hle (n : ℕ) : μ {x | ε ≤ ‖E n x‖} ≤ ∑ j, μ {x | ε ≤ ‖E n x j‖} := by
    have hsub : {x | ε ≤ ‖E n x‖} ⊆ ⋃ j, {x | ε ≤ ‖E n x j‖} := by
      intro x hx
      by_contra hn
      have hlt : ∀ j, ‖E n x j‖ < ε := by
        intro j
        by_contra! he
        exact hn (Set.mem_iUnion.mpr ⟨j,he⟩)
      exact (not_lt_of_ge hx) ((pi_norm_lt_iff hε).mpr hlt)
    exact (measure_mono hsub).trans (by simpa only [tsum_fintype] using
      (measure_iUnion_le (fun j => {x | ε ≤ ‖E n x j‖}) (μ := μ)))
  simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ENNReal))) hsum (fun n => zero_le) hle

theorem finite_modes_diagonal_gaussian [Finite J] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Y : ℕ → Ω → J → ℂ}
    (hX : TendstoInDistribution X atTop id (fun _ => μ) (gaussianReal 0 1))
    (hY : ∀ n, AEMeasurable (Y n) μ)
    (hclose : ∀ j, TendstoInMeasure μ (fun n x => Y n x j - (X n x : ℂ)) atTop 0) :
    TendstoInDistribution Y atTop (fun z : ℝ => fun _ : J => (z : ℂ))
      (fun _ => μ) (gaussianReal 0 1) := by
  classical
  letI := Fintype.ofFinite J
  let F : ℝ → J → ℂ := fun z _ => (z : ℂ)
  have hF : Continuous F := continuous_pi (fun _ => Complex.continuous_ofReal)
  apply tendstoInDistribution_of_tendstoInMeasure_sub Y (F ∘ id) (hX.continuous_comp hF) _ hY
  exact finite_contrasts_tendstoInMeasure hclose

/-- Actual multiplicity-weighted harmonic on the half-open physical window, retaining
the horizontal exponential weight. Choose the observation cutoff above the window. -/
def actualWindowHarmonic (cutoff u H t : ℝ) (k : ℤ) : ℂ :=
  ActualZeroOrdinate.sum cutoff (fun ρ =>
    if t < ρ.im ∧ ρ.im ≤ t + H then
      Complex.exp (((k : ℂ) * (u : ℂ)) * (ρ - 1/2 - (t : ℂ) * Complex.I))
    else 0)

theorem measurable_actualWindowHarmonic (cutoff u H : ℝ) (k : ℤ) :
    Measurable (fun t : ℝ => actualWindowHarmonic cutoff u H t k) := by
  unfold actualWindowHarmonic ActualZeroOrdinate.sum
  apply Finset.measurable_fun_sum
  intro ρ _
  apply Measurable.const_mul
  have hs : MeasurableSet {t : ℝ | t < ρ.im ∧ ρ.im ≤ t + H} :=
    (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add_const H))
  exact Measurable.ite hs (by fun_prop) measurable_const

/-- Normalization used in Maples--Rodgers's diverging-window count CLT. -/
def countScale (m : ℝ) := Real.pi / Real.sqrt (Real.log m)

/-- Center by the window's leading mean number of occurrences. -/
def normalizedCount (m H t : ℝ) : ℝ :=
  countScale m * ((Zeta23.Ncount t (t + H) : ℝ) - m)

/-- Conditional formal CLT for the actual reflected harmonics. The external analytic
inputs are the unmarked scalar CLT and coordinatewise negligibility of the sharp
harmonic contrasts. The same centered count determines every limit coordinate. -/
theorem actual_finite_reflected_window_clt [Finite J] [IsProbabilityMeasure μ]
    (height u H m : ℕ → ℝ) (start : ℕ → Ω → ℝ) (harmonic : J → ℤ)
    (hstart : ∀ n, Measurable (start n))
    (hcount : TendstoInDistribution
      (fun n x => normalizedCount (m n) (H n) (start n x)) atTop id
      (fun _ => μ) (gaussianReal 0 1))
    (hclose : ∀ j, TendstoInMeasure μ (fun n x =>
      (countScale (m n) : ℂ) * actualWindowHarmonic (3 * height n) (u n) (H n) (start n x)
        (harmonic j) - (normalizedCount (m n) (H n) (start n x) : ℂ)) atTop 0) :
    TendstoInDistribution (fun n x j => (countScale (m n) : ℂ) *
      actualWindowHarmonic (3 * height n) (u n) (H n) (start n x) (harmonic j))
      atTop (fun z : ℝ => fun _ : J => (z : ℂ)) (fun _ => μ) (gaussianReal 0 1) := by
  classical
  letI := Fintype.ofFinite J
  apply finite_modes_diagonal_gaussian hcount _ hclose
  intro n
  apply Measurable.aemeasurable
  apply measurable_pi_lambda
  intro j
  exact Measurable.const_mul ((measurable_actualWindowHarmonic _ _ _ _).comp (hstart n)) _
/-- A linear combination of the limiting modes is the *same* real Gaussian,
multiplied by the sum of its complex coefficients. Zero-sum contrasts are degenerate. -/
theorem finite_mode_linear_combination [Fintype J] [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → J → ℂ}
    (hY : TendstoInDistribution Y atTop (fun z : ℝ => fun _ : J => (z : ℂ))
      (fun _ => μ) (gaussianReal 0 1)) (a : J → ℂ) :
    TendstoInDistribution (fun n x => ∑ j, a j * Y n x j) atTop
      (fun z : ℝ => (∑ j, a j) * (z : ℂ)) (fun _ => μ) (gaussianReal 0 1) := by
  let F : (J → ℂ) → ℂ := fun v => ∑ j, a j * v j
  have hF : Continuous F := by dsimp [F]; fun_prop
  simpa only [Function.comp_def, F, Finset.sum_mul] using hY.continuous_comp hF

end RiemannResearch.Analysis.OneRevolutionCLT
