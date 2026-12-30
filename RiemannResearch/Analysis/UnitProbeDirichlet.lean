import RiemannResearch.Analysis.UnitProbeSineEvaluation
import RiemannResearch.Analysis.UnitProbeMellinEnergy
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.DistinctProbeProducts
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The signed Dirichlet sum for a singleton Poisson probe

The constant coefficient is removed from the polynomial, as the Mellin
energy already subtracts the baseline. Both orders of every off-diagonal
pair enter the identity. The approximation and coefficient limits in the
last theorem are separate hypotheses. There is no assumption on gaps.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.Dirichlet
open AriasRodgersHeight

/-- A real coefficient times the character n^(-i(u + d)), summed over S. -/
def poly (S : Finset ℕ) (a : ℕ → ℝ) (d u : ℝ) : ℂ :=
  ⟨∑ n ∈ S, a n * Real.cos (Real.log n * (u + d)),
   -(∑ n ∈ S, a n * Real.sin (Real.log n * (u + d)))⟩

def pairTerm (a : ℕ → ℝ) (d : ℝ) (m n : ℕ) (u : ℝ) : ℝ :=
  a m * a n * Real.cos ((Real.log m - Real.log n) * (u + d))

def diagonal (S : Finset ℕ) (a : ℕ → ℝ) : ℝ := ∑ n ∈ S, a n ^ 2

def off (S : Finset ℕ) (a : ℕ → ℝ) (d T : ℝ) : ℝ :=
  ∑ m ∈ S, ∑ n ∈ S.erase m, ∫ u, pairTerm a d m n u ∂heightMeasure T

theorem poly_square (S : Finset ℕ) (a : ℕ → ℝ) (d u : ℝ) :
    ‖poly S a d u‖ ^ 2 = ∑ m ∈ S, ∑ n ∈ S, pairTerm a d m n u := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [poly, neg_mul_neg, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [pairTerm, sub_mul, Real.cos_sub]
  ring

private lemma pair_int {T : ℝ} (h : 0 < T) (a : ℕ → ℝ) (d : ℝ) (m n : ℕ) :
    Integrable (pairTerm a d m n) (heightMeasure T) := by
  have := heightMeasure_probability h
  have hc : Continuous (pairTerm a d m n) := by unfold pairTerm; fun_prop
  refine (integrable_const |a m * a n|).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, pairTerm, abs_mul (a m * a n)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem mean_square {T : ℝ} (h : 0 < T) (S : Finset ℕ) (a : ℕ → ℝ) (d : ℝ) :
    (∫ u, ‖poly S a d u‖ ^ 2 ∂heightMeasure T) =
      diagonal S a + off S a d T := by
  have := heightMeasure_probability h
  simp_rw [poly_square]
  rw [integral_finsetSum S (fun m _ =>
    integrable_finsetSum S fun n _ => pair_int h a d m n), diagonal, off,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum S (fun n _ => pair_int h a d m n),
    ← Finset.add_sum_erase _ _ hm]
  simp [pairTerm, sq]

/-- Both endpoints of the averaging interval survive for distinct log frequencies. -/
theorem pair_endpoints {T : ℝ} (ht : 0 < T) (a : ℕ → ℝ) (d : ℝ) (m n : ℕ)
    (hv : Real.log m - Real.log n ≠ 0) :
    (∫ u, pairTerm a d m n u ∂heightMeasure T) =
      a m * a n * (Real.sin ((Real.log m - Real.log n) * (2 * T + d)) -
        Real.sin ((Real.log m - Real.log n) * (T + d))) /
        (T * (Real.log m - Real.log n)) := by
  let v := Real.log m - Real.log n
  have hd (u : ℝ) : HasDerivAt (fun t => Real.sin (v * (t + d)) / v)
      (Real.cos (v * (u + d))) u := by
    have hu : HasDerivAt (fun t => v * (t + d)) v u := by
      simpa using ((hasDerivAt_id' u).add_const d).const_mul v
    exact (hu.sin.div_const v).congr_deriv (mul_div_cancel_right₀ _ hv)
  have hc : Continuous (fun t => Real.cos (v * (t + d))) := by fun_prop
  rw [expected_eq_intervalMean ht]
  unfold pairTerm
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  unfold v
  field_simp <;> ring

lemma perturbation {x y : ℂ} {r : ℝ} (hx : ‖x‖ ≤ 2) (hr : r ≤ 1)
    (he : ‖x - y‖ ≤ r) : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 5 * r := by
  have hy : ‖y‖ ≤ 3 := by
    have h' := norm_add_le (y - x) x
    rw [sub_add_cancel, norm_sub_rev] at h'
    linarith
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le x y).trans he)
    (abs_nonneg _) (by norm_num)

theorem energy_error (rh : RiemannHypothesis) (q : Center) {T r : ℝ}
    (ht : 1 < T) (hr : r ≤ 1) (S : Finset ℕ) (a : ℕ → ℝ) (d : ℝ)
    (he : ∀ᵐ u : ℝ ∂heightMeasure T,
      ‖amplitude {q} T u - (baseline {q} : ℂ) - poly S a d u‖ ≤ r) :
    |mellinEnergy {q} T - (diagonal S a + off S a d T)| ≤ 5 * r := by
  have hp := zero_lt_one.trans ht
  have := heightMeasure_probability hp
  let X := fun u : ℝ => amplitude {q} T u - (baseline {q} : ℂ)
  have hb : ‖(baseline {q} : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, baseline, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_one_iff]
    norm_num
  have hx (u : ℝ) : ‖X u‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [amplitude_bound rh {q} ht (z := (u:ℂ)) (by simp)])
  have hi : Integrable (fun u => ‖X u‖^2) (heightMeasure T) := by
    have hX : Continuous X := (amplitude_cont rh {q} ht).sub continuous_const
    refine (integrable_const (4:ℝ)).mono' (hX.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hx u, norm_nonneg (X u)]
  have hj : Integrable (fun u => ‖poly S a d u‖^2) (heightMeasure T) := by
    simp_rw [poly_square]
    exact integrable_finsetSum S fun m _ => integrable_finsetSum S fun n _ =>
      pair_int hp a d m n
  rw [mellin_identity rh _ ht, centeredEnergy, ← mean_square hp, ← integral_sub hi hj,
    ← Real.norm_eq_abs]
  have hu : ∀ᵐ u : ℝ ∂heightMeasure T, ‖‖X u‖^2 - ‖poly S a d u‖^2‖ ≤ 5 * r := by
    filter_upwards [he] with u h
    rw [Real.norm_eq_abs]
    exact perturbation (hx u) hr h
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := heightMeasure T) (C := 5 * r)
      (f := fun u => ‖X u‖^2 - ‖poly S a d u‖^2) hu)

/-- The diagonal and the uniform approximation have to be proved for
the chosen prime coefficients. The remaining limit is signed. -/
theorem singleton_iff_signed (rh : RiemannHypothesis) (q : Center)
    (S : ℝ → Finset ℕ) (a : ℝ → ℕ → ℝ) (d : ℝ → ℝ) {D : ℝ}
    (hd : Tendsto (fun T => diagonal (S T) (a T)) atTop (𝓝 D))
    (ha : ∀ r : ℝ, 0 < r → ∀ᶠ T in atTop, ∀ᵐ u : ℝ ∂heightMeasure T,
      ‖amplitude {q} T u - (baseline {q} : ℂ) - poly (S T) (a T) (d T) u‖ ≤ r) :
    Tendsto (mellinEnergy {q}) atTop (𝓝 (fredholmEnergy {q})) ↔
    Tendsto (fun T => off (S T) (a T) (d T) T) atTop (𝓝 (fredholmEnergy {q} - D)) := by
  let O := fun T => off (S T) (a T) (d T) T
  have hz : Tendsto (fun T => mellinEnergy {q} T - (diagonal (S T) (a T) + O T))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    let r := min 1 (ε / 6)
    have hr : 0 < r := lt_min one_pos (by positivity)
    filter_upwards [ha r hr, eventually_gt_atTop (1:ℝ)] with T hu ht
    rw [Real.dist_eq, sub_zero]
    exact (energy_error rh q ht (min_le_left _ _) (S T) (a T) (d T) hu).trans_lt
      (by linarith [show r ≤ ε / 6 from min_le_right _ _])
  constructor
  · intro h
    have hc := (h.sub hz).sub hd
    rw [sub_zero] at hc
    apply hc.congr'
    filter_upwards with T
    unfold O
    ring
  · intro h
    have hc := (hd.add h).add hz
    rw [add_zero, show D + (fredholmEnergy {q} - D) = fredholmEnergy {q} by ring] at hc
    apply hc.congr'
    filter_upwards with T
    unfold O
    ring

end RiemannResearch.Analysis.UnitProbe.Dirichlet
