import RiemannResearch.RH.ParetoOccupationCutLaw
import RiemannResearch.Probability.WindowTraceDeterminantComparison
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Monotone factorial correlations for locally summable Mellin rows
For every tuple, increasing the truncation increases the determinant. It
converges to the determinant of the actual everywhere-defined kernel whenever
each row is square summable. Every nonnegative measurable tuple test has the
same monotone limit, with infinite values allowed.
-/

noncomputable section
open MeasureTheory Filter Set Matrix RHLinalg
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder Topology
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinOccupations PositiveOccupations MellinFrequency
open RiemannResearch.Probability.FiniteSelection RiemannResearch.Probability.DPP
open ProbabilityTheory.ContinuousProjectionDPP

def cutoffTupleGram {k : ℕ} (p : ℕ → ℝ) (N : ℕ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => kernel (fun v : Fin N => feature p v.val) (x i) (x j)

private theorem tuple_entry {k : ℕ} (p : ℕ → ℝ) (N : ℕ) (x : Fin k → ℝ) (i j : Fin k) :
    cutoffTupleGram p N x i j = ∑ m ∈ Finset.range N, feature p m (x i)*star (feature p m (x j)) :=
  (Finset.sum_range (n := N) (fun m => feature p m (x i)*star (feature p m (x j)))).symm

theorem cutoffTupleGram_positive {k : ℕ} (p : ℕ → ℝ) (N : ℕ) (x : Fin k → ℝ) :
    (cutoffTupleGram p N x).PosSemidef := by
  let V : Matrix (Fin k) (Fin N) ℂ := Matrix.of fun i v => feature p v.val (x i)
  have he : V*Vᴴ = cutoffTupleGram p N x := by ext i j; rfl
  rw [← he]
  exact Matrix.posSemidef_self_mul_conjTranspose V

theorem cutoffTupleGram_step_positive {k : ℕ} (p : ℕ → ℝ) (N : ℕ) (x : Fin k → ℝ) :
    (cutoffTupleGram p (N+1) x-cutoffTupleGram p N x).PosSemidef := by
  let V : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ => feature p N (x i)
  have he : cutoffTupleGram p (N+1) x-cutoffTupleGram p N x = V*Vᴴ := by
    ext i j
    simp only [Matrix.sub_apply,tuple_entry,Finset.sum_range_succ,add_sub_cancel_left,
      Matrix.mul_apply,Matrix.conjTranspose_apply,V,Matrix.of_apply,Fintype.sum_unique]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose V

/-- Pointwise monotonicity at every order, including coincident positions and
orders above the current finite rank. -/
theorem cutoffTupleGram_det_mono {k : ℕ} (p : ℕ → ℝ) (x : Fin k → ℝ) :
    Monotone fun N => (cutoffTupleGram p N x).det.re := by
  apply monotone_nat_of_le_succ
  intro N
  let A := cutoffTupleGram p N x
  let B := cutoffTupleGram p (N+1) x
  have hA : A.PosSemidef := cutoffTupleGram_positive p N x
  have hB : B.PosSemidef := cutoffTupleGram_positive p (N+1) x
  have hD : (B-A).PosSemidef := cutoffTupleGram_step_positive p N x
  have he (i : Fin k) : hA.isHermitian.eigenvalues i ≤ hB.isHermitian.eigenvalues i := by
    simpa only [← eigenvalues_eigEquiv,Equiv.apply_symm_apply] using
      hA.isHermitian.eigenvalues₀_le_of_sub_posSemidef hB.isHermitian hD ((eigEquiv (n := Fin k)).symm i)
  change A.det.re ≤ B.det.re
  have hd {U : Matrix (Fin k) (Fin k) ℂ} (hU : U.PosSemidef) :
      U.det.re = ∏ i, hU.isHermitian.eigenvalues i := by
    have hs : 0 ≤ U.det.re ∧ U.det.im = 0 := RCLike.nonneg_iff.mp hU.det_nonneg
    have hr : U.det = (U.det.re : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hs.2)
    calc
      _ = ‖U.det‖ := ((congrArg norm hr).trans (Complex.norm_of_nonneg hs.1)).symm
      _ = _ := by
        rw [hU.isHermitian.det_eq_prod_eigenvalues,norm_prod]
        exact Finset.prod_congr rfl (fun i _ => Complex.norm_of_nonneg (hU.eigenvalues_nonneg i))
  rw [hd hA,hd hB]
  exact Finset.prod_le_prod (fun i _ => hA.eigenvalues_nonneg i) (fun i _ => he i)

theorem cutoffTupleGram_det_tendsto {k : ℕ} (p : ℕ → ℝ) (hs : PointwiseSummable p) (x : Fin k → ℝ) :
    Tendsto (fun N => (cutoffTupleGram p N x).det) atTop
      (𝓝 ((Matrix.of fun i j => occupationKernel p hs (x i) (x j)).det)) := by
  apply (continuous_id.matrix_det.tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun N => cutoffTupleGram p N x i j) atTop (𝓝 (occupationKernel p hs (x i) (x j)))
  simpa only [tuple_entry] using (occupationKernel_hasSum p hs (x i) (x j)).tendsto_sum_nat

/-- Convergence of the ordered factorial tuple measures of the actual cutoff
laws. A global occupation budget and integrable test majorant are unnecessary. -/
theorem cutoff_factorial_integrals_tendsto (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1)
    (hs : PointwiseSummable p) (k : ℕ) (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    Tendsto (fun N => ∑' J : Finset ℕ, ((diagonalLaw p hp).map (prefixSelection N)) {J} *
        ∫⁻ x, ∑ e : Fin k ↪ Fin J.card, f (takeLabels e x) ∂labelled J) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal ((Matrix.of fun i j => occupationKernel p hs (x i) (x j)).det.re) * f x
        ∂(Measure.pi fun _ : Fin k => frequencyMeasure))) := by
  let d := fun N (x : Fin k → ℝ) => ENNReal.ofReal ((cutoffTupleGram p N x).det.re)
  let F := fun x : Fin k → ℝ => ENNReal.ofReal ((Matrix.of fun i j => occupationKernel p hs (x i) (x j)).det.re)
  have hm (N : ℕ) : Measurable (d N) := by
    have he : (fun x : Fin k → ℝ => (cutoffTupleGram p N x).det) = densityAt (finiteSchedule p hp N) k := by
      funext x
      simp only [cutoffTupleGram,densityAt,finiteSchedule_kernel]
    have h : Measurable (fun x : Fin k → ℝ => (cutoffTupleGram p N x).det) := he ▸ measurable_densityAt _ k
    exact ENNReal.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp h)
  have hmono (x : Fin k → ℝ) : Monotone (fun N => d N x) := fun n m hnm =>
    ENNReal.ofReal_le_ofReal (cutoffTupleGram_det_mono p x hnm)
  have hval (x : Fin k → ℝ) : (⨆ N : ℕ, d N x) = F x := by
    apply tendsto_nhds_unique (tendsto_atTop_iSup (hmono x))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp (cutoffTupleGram_det_tendsto p hs x))
  have hlim : Tendsto (fun N => ∫⁻ x, d N x*f x ∂(Measure.pi fun _ : Fin k => frequencyMeasure))
      atTop (𝓝 (∫⁻ x, F x*f x ∂(Measure.pi fun _ : Fin k => frequencyMeasure))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone (fun N => ((hm N).mul hf).aemeasurable)
      (Eventually.of_forall fun x n m hnm => mul_le_mul_of_nonneg_right (hmono x hnm) (bot_le : 0 ≤ f x)) _
    apply Eventually.of_forall
    intro x
    have hsup : (⨆ N : ℕ, d N x*f x) = F x*f x := by
      simp_rw [mul_comm _ (f x)]
      rw [← ENNReal.mul_iSup,hval]
    rw [← hsup]
    exact tendsto_atTop_iSup (fun n m hnm => mul_le_mul_of_nonneg_right (hmono x hnm) (bot_le : 0 ≤ f x))
  apply hlim.congr
  intro N
  exact (truncation_factorial_tuple_integral p hp N k f hf).symm

/-- Harmonic occupations have infinite global trace and satisfy the
everywhere row condition for this factorial-measure limit. -/
theorem harmonic_cut_factorial_integrals_tendsto (k : ℕ) (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    Tendsto (fun N => ∑' J : Finset ℕ,
        ((diagonalLaw harmonicOccupation (fun j => ⟨(harmonicOccupation_pos j).le,harmonicOccupation_le_one j⟩)).map
          (prefixSelection N)) {J} * ∫⁻ x, ∑ e : Fin k ↪ Fin J.card, f (takeLabels e x) ∂labelled J) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal ((Matrix.of fun i j => occupationKernel harmonicOccupation harmonic_pointwiseSummable (x i) (x j)).det.re) *
        f x ∂(Measure.pi fun _ : Fin k => frequencyMeasure))) :=
  cutoff_factorial_integrals_tendsto harmonicOccupation _ harmonic_pointwiseSummable k f hf

end RiemannResearch.RH.Pareto.OccupationLaw
