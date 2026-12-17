import RiemannResearch.Analysis.ActualOrdinateAngularLaw
import RiemannResearch.Analysis.ActualZeroCauchyDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Recovering point masses by zero-ordinate averages
Source: supplied note, Theorem 7. For the fixed-frequency input see
Ford and Zaharescu, https://arxiv.org/abs/math/0405459 §1 (Hlawka).
The argument is applied to arbitrary finite Borel measures in log coordinates.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

def atomKernel (T x : ℝ) := ordinateSum T x / (Ncount 0 T : ℂ)

theorem atomKernel_bound (T x : ℝ) : ‖atomKernel T x‖ ≤ 1 := by
  unfold atomKernel ordinateSum
  rw [norm_div, Complex.norm_natCast]
  by_cases h : Ncount 0 T = 0
  · simp [h]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < Ncount 0 T), one_mul]
  apply (norm_sum_le T _).trans
  simp only [realSum, phase_norm, mul_one, count_eq_sum, Nat.cast_sum]
  exact le_rfl

theorem atomKernel_limit (x a : ℝ) :
    Tendsto (fun T : ℝ => atomKernel T (x-a)) atTop
      (𝓝 (({a} : Set ℝ).indicator (fun _ => (1:ℂ)) x)) := by
  by_cases h : x = a
  · subst x
    simp only [Set.indicator_of_mem (Set.mem_singleton a), sub_self]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_count_pos] with T hT
    have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have he : ordinateSum T 0 = (Ncount 0 T : ℂ) := by
      simp [ordinateSum, sum, count_eq_sum]
    rw [atomKernel, he, div_self hn]
  · rw [Set.indicator_of_notMem (show x ∉ ({a} : Set ℝ) from h)]
    have hs := fixedStripConcentration_of_sublinearHorizontalEnergy sublinearHorizontalEnergy
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with hn | hp
    · have hk := (tendsto_ordinate_div_count_of_pos (neg_pos.mpr hn) hs).star
      simp only [ordinateSum_neg, star_div₀, star_star, star_natCast, star_zero] at hk
      exact hk
    · exact tendsto_ordinate_div_count_of_pos hp hs

def sample (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ x, phase x t ∂μ

theorem sample_identity (μ : Measure ℝ) [IsFiniteMeasure μ] (T a : ℝ) :
    (∫ x, atomKernel T (x-a) ∂μ) =
      sum T (fun z => phase (-a) z.im * sample μ z.im) / (Ncount 0 T : ℂ) := by
  have hi (t : ℝ) : Integrable (fun x => phase x t) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by unfold phase; fun_prop)
    exact ae_of_all μ (by intro x; simp)
  unfold atomKernel ordinateSum sum
  rw [integral_div, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro z _
    simp_rw [sub_eq_neg_add, phase_add]
    rw [integral_const_mul, integral_const_mul]
    rfl
  · intro z _
    simp_rw [sub_eq_neg_add, phase_add]
    exact ((hi z.im).const_mul _).const_mul _

/-- No moment, absolute continuity or independence assumptions. -/
theorem recover_atom (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun T : ℝ => sum T (fun z => phase (-a) z.im * sample μ z.im) /
      (Ncount 0 T : ℂ)) atTop (𝓝 (μ.real {a} : ℂ)) := by
  simp_rw [← sample_identity]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := (atTop : Filter ℝ)) (F := fun T x => atomKernel T (x-a))
    (f := ({a} : Set ℝ).indicator fun _ => (1 : ℂ)) (fun _ => (1:ℝ))
    (Eventually.of_forall fun T => by
      unfold atomKernel ordinateSum sum phase
      fun_prop)
    (Eventually.of_forall fun T => ae_of_all μ (fun x => atomKernel_bound T (x-a)))
    (integrable_const _) (ae_of_all μ (fun x => atomKernel_limit x a))
  rw [integral_indicator (measurableSet_singleton a), setIntegral_const] at h
  simpa using h

theorem sample_charFun (μ : Measure ℝ) (t : ℝ) :
    sample μ t = charFun μ t := by
  rw [sample, charFun_apply_real]
  simp only [phase, Complex.ofReal_mul, mul_comm (t:ℂ)]

theorem sample_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (sample μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  unfold ContinuousAt sample
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun _ => by unfold phase; fun_prop)
    (Eventually.of_forall fun _ => ae_of_all μ fun _ => (phase_norm _ _).le)
    (integrable_const _)
    (ae_of_all μ fun _ => by apply Continuous.tendsto; unfold phase; fun_prop)

def phasePair (μ : Measure ℝ) (s t : ℝ) : ℂ :=
  ∫ x, phase x s * star (phase x t) ∂μ

theorem phasePair_eq (μ : Measure ℝ) (s t : ℝ) :
    phasePair μ s t = sample μ (s-t) := by
  unfold phasePair sample
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change phase x s * star (phase x t) = phase x (s-t)
  rw [← phase_neg, phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Two-index observations on any dense difference set recover the law.
The quantitative spacing input is isolated from Fourier uniqueness. -/
theorem recover_law {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set ℝ) (hd : Dense {x : ℝ | ∃ s ∈ S, ∃ t ∈ S, x = s-t})
    (h : ∀ s ∈ S, ∀ t ∈ S, phasePair μ s t = phasePair ν s t) : μ = ν := by
  apply Measure.ext_of_charFun
  have he : sample μ = sample ν := by
    have hc := isClosed_eq (sample_continuous μ) (sample_continuous ν)
    have hsub : {x : ℝ | ∃ s ∈ S, ∃ t ∈ S, x = s-t} ⊆
        {x | sample μ x = sample ν x} := by
      rintro _ ⟨s,hs,t,ht,rfl⟩
      change sample μ (s-t) = sample ν (s-t)
      rw [← phasePair_eq, ← phasePair_eq]
      exact h s hs t ht
    exact funext (fun x => (closure_minimal hsub hc) (hd x))
  funext x
  rw [← sample_charFun, ← sample_charFun, he]

end RiemannResearch.Analysis.ActualZeroOrdinate
