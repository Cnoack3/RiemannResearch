import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.MellinTransform
import Mathlib.Tactic

/-!
# Pareto step transforms and separated inverse Mellin sums

The log coordinate is u = log x with Pareto mass exp(-u) du.
The two analytic identities in GUE_PARETO_MELLIN.md are stated with
angular frequency. The separated sum allows an arbitrary two-index
coefficient, including the inverse-residue phase.
-/

noncomputable section
open MeasureTheory Finset
namespace RiemannResearch.Analysis.ParetoStep

/-- Pareto Fourier transform of the staircase with jumps c at log n.
The use of open rays only changes endpoints. -/
def transform (S : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, (∑ n ∈ S, (Set.Ioi (Real.log n)).indicator (fun _ => c n) u) *
    Complex.exp (-z * u)

/-- No boundary correction at infinity in the open right half-plane. -/
theorem staircase (S : Finset ℕ) (c : ℕ → ℂ) {z : ℂ} (hz : 0 < z.re)
    (hS : ∀ n ∈ S, 0 < n) :
    z * transform S c z = ∑ n ∈ S, c n * (n : ℂ) ^ (-z) := by
  have hneg : (-z).re < 0 := by simpa using hz
  have hne : z ≠ 0 := by
    intro he
    simp [he] at hz
  let f (n : ℕ) (u : ℝ) := (Set.Ioi (Real.log n)).indicator
    (fun v : ℝ => c n * Complex.exp (-z * v)) u
  have fi (n : ℕ) (_ : n ∈ S) : Integrable (f n) := by
    unfold f
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi hneg (Real.log n)).const_mul (c n)
  have ht : transform S c z = ∫ u : ℝ, ∑ n ∈ S, f n u := by
    unfold transform
    apply integral_congr_ae
    filter_upwards with u
    rw [sum_mul]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : u ∈ Set.Ioi (Real.log n) <;> simp [f, h]
  rw [ht, integral_finsetSum S fi, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (hS n hn).ne'
  have hlog : (↑(Real.log (n : ℝ)) : ℂ) = Complex.log (n : ℂ) := by
    rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast]
  unfold f
  rw [integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_exp_mul_complex_Ioi hneg, Complex.cpow_def_of_ne_zero hn', hlog,
    mul_comm (-z) (Complex.log (n : ℂ))]
  field_simp

def phase (x t : ℝ) : ℂ := Complex.exp (((Real.log x * t : ℝ) : ℂ) * Complex.I)

theorem unit_phase (x t : ℝ) : ‖phase x t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    phase (x * y) t = phase x t * phase y t := by
  simp only [phase, Real.log_mul hx.ne' hy.ne', add_mul, Complex.ofReal_add, Complex.exp_add]

/-- The density includes the inverse transform normalization. -/
def inverse (F : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t : ℝ, F t * phase x t

theorem inverse_product {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → κ → ℂ)
    (hx : ∀ i ∈ S, 0 < x i) (hy : ∀ j ∈ R, 0 < y j)
    {F : ℝ → ℂ} (hF : Integrable F) :
    (∑ i ∈ S, ∑ j ∈ R, a i j * inverse F (x i * y j)) =
      ∫ t : ℝ, F t * ∑ i ∈ S, ∑ j ∈ R, a i j * phase (x i) t * phase (y j) t := by
  let f (i : ι) (j : κ) (t : ℝ) := a i j * (F t * phase (x i * y j) t)
  have hi (i : ι) (j : κ) : Integrable (f i j) := by
    apply Integrable.const_mul
    refine hF.mono ?_ ?_
    · have hc : Continuous (phase (x i * y j)) := by unfold phase; fun_prop
      exact hF.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · filter_upwards with t
      simp only [norm_mul, unit_phase, mul_one, le_refl]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ R, ∫ t : ℝ, f i j t := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold inverse f
      rw [integral_const_mul]
    _ = ∫ t : ℝ, ∑ i ∈ S, ∑ j ∈ R, f i j t := by
      rw [integral_finsetSum S (fun i _ => integrable_finsetSum R (fun j _ => hi i j))]
      exact sum_congr rfl fun i _ => (integral_finsetSum R (fun j _ => hi i j)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [mul_sum]
      refine sum_congr rfl fun i h => sum_congr rfl fun j hj => ?_
      unfold f
      rw [phase_mul (hx i h) (hy j hj)]
      ring

/-- A common estimate on the phase-twisted sums transfers with exactly
the L¹ norm of the inverse Mellin density. -/
theorem inverse_estimate {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → κ → ℂ)
    (hx : ∀ i ∈ S, 0 < x i) (hy : ∀ j ∈ R, 0 < y j)
    {F : ℝ → ℂ} (hF : Integrable F) {B : ℝ}
    (hB : ∀ t : ℝ, ‖∑ i ∈ S, ∑ j ∈ R, a i j * phase (x i) t * phase (y j) t‖ ≤ B) :
    ‖∑ i ∈ S, ∑ j ∈ R, a i j * inverse F (x i * y j)‖ ≤ (∫ t, ‖F t‖) * B := by
  rw [inverse_product S R x y a hx hy hF, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hF.norm.mul_const B) ?_
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)

end RiemannResearch.Analysis.ParetoStep
