import RiemannResearch.RH.MellinLogUnfoldingBounds
import RiemannResearch.Analysis.VanishingTraceDeterminant
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Fredholm-series continuity bridge for the actual legal Mellin kernels

Source: the user-provided DPP/Fredholm program. The finite tuple matrices
below use the actual conductor-prefix Mellin kernel, and their positivity
is proved from the actual mode features. The factorial coefficient is the
integral of the actual finite determinant, not a supplied model coefficient.

The convergence theorem is conditional on pointwise convergence of the
actual unfolded kernels. It establishes continuity of the absolutely
convergent Fredholm series. It does not identify these series with a window
count PGF or with an infinite operator determinant; that representation and
the nonempty arithmetic kernel limit remain separate obligations.
-/

noncomputable section
open MeasureTheory Filter Matrix
open scoped BigOperators Topology ComplexOrder

namespace RiemannResearch.RH.Pareto.MellinFrequency

/-- Every actual finite tuple matrix is a Gram matrix, including coincidences. -/
theorem logUnfoldedKernel_gram_posSemidef (n k : ℕ) (c : ℝ) (x : Fin k → ℝ) :
    (Matrix.of (fun i j => logUnfoldedKernel n c (x i) (x j))).PosSemidef := by
  let a : ℝ := (Real.sqrt (logHeight n))⁻¹
  let V : Matrix (Fin n) (Fin k) ℂ := fun i j =>
    (a : ℂ) * star (modeFeature i.val (c + 2 * Real.pi * x j / logHeight n))
  have haa : (a : ℂ) * (a : ℂ) = (((logHeight n)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp [a]
    rw [← pow_two, inv_pow, Real.sq_sqrt (logHeight_pos n).le]
  have hV : V.conjTranspose * V =
      Matrix.of (fun i j => logUnfoldedKernel n c (x i) (x j)) := by
    ext i j
    change (∑ l : Fin n, star (V l i) * V l j) =
      logUnfoldedKernel n c (x i) (x j)
    simp only [V, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
      logUnfoldedKernel, kernel_eq_mode_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    calc
      _ = ((a : ℂ) * (a : ℂ)) *
          (modeFeature l.val (c + 2 * Real.pi * x i / logHeight n) *
            star (modeFeature l.val (c + 2 * Real.pi * x j / logHeight n))) := by
              simp only [Complex.star_def, Complex.conj_conj]
              ring
      _ = _ := by rw [haa]; simp only [Complex.star_def]
  rw [← hV]
  exact Matrix.posSemidef_conjTranspose_mul_self V

/-- A rank-independent exponential-in-order bound for the actual tuple determinant. -/
theorem logUnfoldedKernel_det_norm_le (n k : ℕ) (c : ℝ) (x : Fin k → ℝ) :
    ‖(Matrix.of (fun i j => logUnfoldedKernel n c (x i) (x j))).det‖ ≤
      (256 : ℝ) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
      Matrix.of (fun i j => logUnfoldedKernel n c (x i) (x j))
    have hA : A.PosSemidef := logUnfoldedKernel_gram_posSemidef n (k + 1) c x
    have hd : 0 ≤ A.det.re ∧ A.det.im = 0 :=
      RCLike.nonneg_iff.mp hA.det_nonneg
    have he : A.det = (A.det.re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using hd.2
    have hn : ‖A.det‖ = A.det.re := by
      calc
        ‖A.det‖ = ‖(A.det.re : ℂ)‖ := congrArg norm he
        _ = A.det.re := Complex.norm_of_nonneg hd.1
    have ht : A.trace.re ≤ ((k + 1 : ℕ) : ℝ) * 256 := by
      change (∑ i, A i i).re ≤ _
      rw [Complex.re_sum]
      calc
        _ ≤ ∑ _i : Fin (k + 1), (256 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (logUnfoldedKernel_diagonal_bounds n c (x i)).2)
        _ = _ := by simp
    have ht0 : 0 ≤ A.trace.re := by
      change 0 ≤ (∑ i, A i i).re
      rw [Complex.re_sum]
      exact Finset.sum_nonneg (fun i _ =>
        (logUnfoldedKernel_diagonal_bounds n c (x i)).1)
    have hc : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hm : A.trace.re / ((k + 1 : ℕ) : ℝ) ≤ 256 :=
      (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using ht)
    change ‖A.det‖ ≤ _
    rw [hn]
    exact (RiemannResearch.Analysis.VanishingTraceDeterminant.det_le_mean_trace_pow hA).trans
      (by simpa only [Fintype.card_fin] using
        pow_le_pow_left₀ (div_nonneg ht0 hc.le) hm (k + 1))

def fredholmCube (a b : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ => Set.Ioc a b

theorem fredholmCube_volume {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    volume.real (fredholmCube a b k) = (b - a) ^ k := by
  simpa [Measure.real, fredholmCube] using
    Real.volume_pi_Ioc_toReal (a := fun _ : Fin k => a) (b := fun _ => b) (fun _ => hab)

/-- The coefficient is defined by its exact finite determinant integral. -/
def kernelFredholmCoefficient (K : ℝ → ℝ → ℂ) (a b : ℝ) (k : ℕ) : ℂ :=
  (∫ x in fredholmCube a b k, (Matrix.of (fun i j => K (x i) (x j))).det) /
    (k.factorial : ℂ)

def kernelFredholmSeries (K : ℝ → ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k * kernelFredholmCoefficient K a b k

theorem logUnfoldedKernel_det_continuous (n k : ℕ) (c : ℝ) :
    Continuous (fun x : Fin k → ℝ =>
      (Matrix.of (fun i j => logUnfoldedKernel n c (x i) (x j))).det) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun x : Fin k → ℝ => logUnfoldedKernel n c (x i) (x j))
  have hp : Continuous (fun x : Fin k → ℝ => (x i, x j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  simpa only [Function.comp_def] using (logUnfoldedKernel_joint_continuous n c).comp hp

theorem logUnfoldedKernel_coefficient_bound (n k : ℕ) (c : ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    ‖kernelFredholmCoefficient (logUnfoldedKernel n c) a b k‖ ≤
      (256 * (b - a)) ^ k / (k.factorial : ℝ) := by
  let F : (Fin k → ℝ) → ℂ := fun x =>
    (Matrix.of (fun (i j : Fin k) => logUnfoldedKernel n c (x i) (x j))).det
  have hfinite : volume (fredholmCube a b k) < ⊤ := by
    simp [fredholmCube, Real.volume_pi_Ioc]
  letI : IsFiniteMeasure (volume.restrict (fredholmCube a b k)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hF : ∀ᵐ x ∂(volume.restrict (fredholmCube a b k)), ‖F x‖ ≤ (256 : ℝ) ^ k :=
    ae_of_all _ fun x => logUnfoldedKernel_det_norm_le n k c x
  have hb : ‖∫ x in fredholmCube a b k, F x‖ ≤
      256 ^ k * volume.real (fredholmCube a b k) := by
    simpa only [measureReal_restrict_apply_univ] using
      (norm_integral_le_of_norm_le_const hF)
  rw [fredholmCube_volume hab k] at hb
  calc
    _ = ‖∫ x in fredholmCube a b k,
        (Matrix.of (fun i j => logUnfoldedKernel n c (x i) (x j))).det‖ /
        (k.factorial : ℝ) := by
          simp only [kernelFredholmCoefficient, norm_div, Complex.norm_natCast]
    _ ≤ (256 ^ k * (b - a) ^ k) / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
    _ = _ := by simp only [mul_pow]

/-- Each actual finite determinant integral passes to the pointwise limit. -/
theorem logUnfoldedKernel_coefficient_tendsto (c : ℕ → ℝ) (K : ℝ → ℝ → ℂ)
    (hpoint : ∀ x y, Tendsto (fun n => logUnfoldedKernel n (c n) x y)
      atTop (𝓝 (K x y))) (a b : ℝ) (k : ℕ) :
    Tendsto (fun n => kernelFredholmCoefficient (logUnfoldedKernel n (c n)) a b k)
      atTop (𝓝 (kernelFredholmCoefficient K a b k)) := by
  unfold kernelFredholmCoefficient
  apply Tendsto.div_const
  apply tendsto_integral_of_dominated_convergence (fun _ : Fin k → ℝ => (256 : ℝ) ^ k)
  · intro n
    exact (logUnfoldedKernel_det_continuous n k (c n)).aestronglyMeasurable
  · exact integrableOn_const (by simp [fredholmCube, Real.volume_pi_Ioc])
  · intro n
    exact ae_of_all _ fun x => logUnfoldedKernel_det_norm_le n k (c n) x
  · apply ae_of_all
    intro x
    have hm : Tendsto (fun n => Matrix.of
        (fun i j => logUnfoldedKernel n (c n) (x i) (x j))) atTop
        (𝓝 (Matrix.of (fun i j => K (x i) (x j)))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      exact hpoint (x i) (x j)
    exact (continuous_id.matrix_det.tendsto _).comp hm

theorem logUnfoldedKernel_series_term_bound (n k : ℕ) (c : ℝ) {a b : ℝ}
    (hab : a ≤ b) (z : ℂ) :
    ‖z ^ k * kernelFredholmCoefficient (logUnfoldedKernel n c) a b k‖ ≤
      (‖z‖ * (256 * (b - a))) ^ k / (k.factorial : ℝ) := by
  rw [norm_mul, norm_pow]
  calc
    _ ≤ ‖z‖ ^ k * ((256 * (b - a)) ^ k / (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (logUnfoldedKernel_coefficient_bound n k c hab)
        (pow_nonneg (norm_nonneg _) _)
    _ = _ := by simp only [mul_pow, div_eq_mul_inv]; ring

theorem logUnfoldedKernel_series_summable (n : ℕ) (c : ℝ) {a b : ℝ}
    (hab : a ≤ b) (z : ℂ) :
    Summable (fun k : ℕ => z ^ k * kernelFredholmCoefficient (logUnfoldedKernel n c) a b k) := by
  apply (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * (256 * (b - a)))).summable.of_norm_bounded
  intro k
  exact logUnfoldedKernel_series_term_bound n k c hab z

/-- Absolute convergence of the limiting Fredholm series is proved, not assumed. -/
theorem limit_kernelFredholmSeries_summable (c : ℕ → ℝ) (K : ℝ → ℝ → ℂ)
    (hpoint : ∀ x y, Tendsto (fun n => logUnfoldedKernel n (c n) x y)
      atTop (𝓝 (K x y))) {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    Summable (fun k : ℕ => z ^ k * kernelFredholmCoefficient K a b k) := by
  apply (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * (256 * (b - a)))).summable.of_norm_bounded
  intro k
  have ht := (logUnfoldedKernel_coefficient_tendsto c K hpoint a b k).const_mul (z ^ k)
  exact le_of_tendsto ht.norm (Eventually.of_forall fun n =>
    logUnfoldedKernel_series_term_bound n k (c n) hab z)

/-- Conditional Fredholm-series continuity for the actual unfolded legal family.
The actual pointwise kernel convergence is the sole arithmetic limit premise. -/
theorem logUnfoldedKernel_fredholmSeries_tendsto (c : ℕ → ℝ) (K : ℝ → ℝ → ℂ)
    (hpoint : ∀ x y, Tendsto (fun n => logUnfoldedKernel n (c n) x y)
      atTop (𝓝 (K x y))) {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    Tendsto (fun n => kernelFredholmSeries (logUnfoldedKernel n (c n)) a b z)
      atTop (𝓝 (kernelFredholmSeries K a b z)) := by
  unfold kernelFredholmSeries
  apply tendsto_tsum_of_dominated_convergence
    (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * (256 * (b - a)))).summable
  · intro k
    exact (logUnfoldedKernel_coefficient_tendsto c K hpoint a b k).const_mul (z ^ k)
  · exact Eventually.of_forall fun n k => logUnfoldedKernel_series_term_bound n k (c n) hab z

end RiemannResearch.RH.Pareto.MellinFrequency
