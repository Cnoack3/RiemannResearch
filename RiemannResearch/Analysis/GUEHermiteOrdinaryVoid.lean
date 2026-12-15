import RiemannResearch.Analysis.GUEHermiteBulkRate
import RiemannResearch.Analysis.GUEHermiteGapDamping
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.GUEHermitePalmGap
import RiemannResearch.Analysis.GUEHermiteProjection
import RiemannResearch.LinearAlgebra.DeterminantTraceBounds
import RiemannResearch.Probability.ContinuousProjectionFredholm
import RiemannResearch.Probability.ContinuousProjectionCompression
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix

/-!
# Exponential decay of the ordinary sine Fredholm void

We apply the finite Hermite projection argument of GUEHermitePalmGap
before removing the anchor. The projection compression spectrum lies in
[0, 1], so its gap product is bounded by the exponential of the negative
trace. Both sides pass to the limit by the proved Hermite bulk estimate.
No stationary process or zeta input is needed.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.GUEHermite.Ordinary
open PalmGap (feature bulkKernel BulkLimitOn bulkLimitOn_hermite)
open ProbabilityTheory.ContinuousProjectionDPP

private theorem continuous_feature (n : ℕ) (i : Fin n) : Continuous (feature n i) := by
  unfold feature scaledMode mode
  fun_prop

/-- The finite matrix whose complementary determinant is the ordinary hole probability. -/
def windowGram (n : ℕ) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  featureCrossGram (volume.restrict (Ioc 0 s)) (fun i x => (feature n i x : ℂ))

private theorem complex_kernel (n : ℕ) (x y : ℝ) :
    ProbabilityTheory.ContinuousProjectionDPP.kernel (fun i t => (feature n i t : ℂ)) x y =
      (bulkKernel n x y : ℂ) := by
  simp [ProbabilityTheory.ContinuousProjectionDPP.kernel, bulkKernel]

private def cube (s : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  univ.pi fun _ => Ioc 0 s

private def tupleDet (K : ℝ → ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (Matrix.of fun i j => K (x i) (x j)).det

private def moment (K : ℝ → ℝ → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  (∫ x in cube s k, tupleDet K x) / (k.factorial : ℝ)

/-- The integrated order-k correlation determinant divided by k factorial. -/
def windowMoment (n : ℕ) (s : ℝ) (k : ℕ) : ℝ := moment (bulkKernel n) s k

private theorem cube_measurable (s : ℝ) (k : ℕ) : MeasurableSet (cube s k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private theorem cube_pi (s : ℝ) (k : ℕ) :
    (volume : Measure (Fin k → ℝ)).restrict (cube s k) =
      Measure.pi (fun _ : Fin k => volume.restrict (Ioc (0 : ℝ) s)) :=
  Measure.restrict_pi_pi _ _

private theorem cube_vol {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    volume.real (cube s k) = s ^ k := by
  simpa [cube, Measure.real] using Real.volume_pi_Ioc_toReal
    (a := fun _ : Fin k => (0 : ℝ)) (b := fun _ => s) (fun _ => hs)

private theorem cross_integrable (n : ℕ) (s : ℝ) (i j : Fin n) :
    Integrable (fun x => conj (feature n i x : ℂ) * (feature n j x : ℂ))
      (volume.restrict (Ioc 0 s)) := by
  have hc : Continuous (fun x => conj (feature n i x : ℂ) * (feature n j x : ℂ)) :=
    (Complex.continuous_conj.comp (Complex.continuous_ofReal.comp (continuous_feature n i))).mul
      (Complex.continuous_ofReal.comp (continuous_feature n j))
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem det_ofReal {k : ℕ} (K : ℝ → ℝ → ℝ) (x : Fin k → ℝ) :
    (Matrix.of (fun i j => (K (x i) (x j) : ℂ))).det = (tupleDet K x : ℂ) :=
  (RingHom.map_det Complex.ofRealHom (Matrix.of fun i j => K (x i) (x j))).symm

/-- Exact finite Fredholm expansion of the n by n compression. -/
theorem windowDet_eq_series (n : ℕ) (s : ℝ) :
    (1 - windowGram n s).det =
      ∑' k : ℕ, (((-1 : ℝ)^k * windowMoment n s k : ℝ) : ℂ) := by
  have he := finiteKernelFredholmSeries_eq_det
    (fun (i : Fin n) (x : ℝ) => (feature n i x : ℂ)) (cross_integrable n s) (-1 : ℂ)
  simp only [neg_one_smul, ← sub_eq_add_neg] at he
  unfold windowGram
  rw [← he]
  unfold finiteKernelFredholmSeries
  apply tsum_congr
  intro k
  simp_rw [complex_kernel, det_ofReal]
  have hi := integral_ofReal (𝕜 := ℂ)
    (μ := Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Ioc 0 s)))
    (f := fun x : Fin k → ℝ => tupleDet (bulkKernel n) x)
  have hm := congrArg (fun z : ℂ => (-1 : ℂ)^k * (z / (k.factorial : ℂ))) hi
  simp only [windowMoment, moment, cube_pi, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast] at hm ⊢
  convert! hm using 6

private theorem tuple_continuous (n k : ℕ) :
    Continuous (fun x : Fin k → ℝ => tupleDet (bulkKernel n) x) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun x : Fin k → ℝ => bulkKernel n (x i) (x j))
  unfold bulkKernel
  exact continuous_finsetSum _ fun l _ =>
    ((continuous_feature n l).comp (continuous_apply i)).mul
    ((continuous_feature n l).comp (continuous_apply j))

/-- The matrix size disappears from the bound on each fixed correlation order. -/
private theorem tuple_norm_le (n k : ℕ) (x : Fin k → ℝ)
    (hd : ∀ i, bulkKernel n (x i) (x i) ≤ 2) :
    ‖tupleDet (bulkKernel n) x‖ ≤ (Real.exp 1) ^ k := by
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => bulkKernel n (x i) (x j)
  let V : Matrix (Fin n) (Fin k) ℝ := fun l i => feature n l (x i)
  have hv : V.conjTranspose * V = A := by
    ext i j
    change (∑ l : Fin n, star (feature n l (x i)) * feature n l (x j)) =
      bulkKernel n (x i) (x j)
    simp only [star_trivial, bulkKernel]
  have hA : A.PosSemidef := hv ▸ Matrix.posSemidef_conjTranspose_mul_self V
  have htr : A.trace ≤ ∑ _i : Fin k, (2 : ℝ) :=
    Finset.sum_le_sum fun i _ => hd i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
  have ht : -(1 - A).trace ≤ (k : ℝ) := by
    simp only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    linarith
  change ‖A.det‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hA.det_nonneg]
  calc
    A.det ≤ _ := hA.det_le_exp_neg_trace_defect
    _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr ht
    _ = _ := by rw [← Real.exp_nat_mul]; simp

private theorem moment_bound {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ t ∈ Icc 0 s, bulkKernel n t t ≤ 2) (k : ℕ) :
    ‖moment (bulkKernel n) s k‖ ≤ (Real.exp 1 * s)^k / (k.factorial : ℝ) := by
  let _ : IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict (cube s k)) :=
    ⟨by simp [cube, Real.volume_pi_Ioc]⟩
  have hb : ∀ᵐ x ∂(volume.restrict (cube s k)),
      ‖tupleDet (bulkKernel n) x‖ ≤ (Real.exp 1)^k := by
    filter_upwards [ae_restrict_mem (μ := volume) (cube_measurable s k)] with x hx
    exact tuple_norm_le n k x fun i => hd (x i) (Ioc_subset_Icc_self (hx i (mem_univ i)))
  have hi := norm_integral_le_of_norm_le_const hb
  rw [measureReal_restrict_apply_univ, cube_vol hs k] at hi
  unfold moment
  rw [norm_div, Real.norm_natCast, mul_pow]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

private theorem eventual_diag {s : ℝ} (h : BulkLimitOn s) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 s, bulkKernel n t t ≤ 2 := by
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) 1 zero_lt_one] with n hn
  intro t ht
  have hb := hn (t,t) ⟨ht, ht⟩
  simp only [sub_self, mul_zero, Real.sinc_zero, Real.dist_eq] at hb
  rcases abs_lt.mp hb with ⟨h₁, h₂⟩
  linarith

private theorem moment_tendsto {s : ℝ} (h : BulkLimitOn s) (k : ℕ) :
    Tendsto (fun n => moment (bulkKernel n) s k) atTop
      (𝓝 (PrimeCountingWindow.sineWindowCoefficient s k)) := by
  unfold PrimeCountingWindow.sineWindowCoefficient
  unfold moment
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Fin k → ℝ => (Real.exp 1)^k)
  · exact Eventually.of_forall fun n => (tuple_continuous n k).aestronglyMeasurable
  · filter_upwards [eventual_diag h] with n hn
    filter_upwards [ae_restrict_mem (μ := volume) (cube_measurable s k)] with x hx
    exact tuple_norm_le n k x fun i => hn (x i) (Ioc_subset_Icc_self (hx i (mem_univ i)))
  · exact integrableOn_const (by simp [cube, Real.volume_pi_Ioc])
  · filter_upwards [ae_restrict_mem (μ := volume) (cube_measurable s k)] with x hx
    have hm : Tendsto (fun n => Matrix.of (fun i j => bulkKernel n (x i) (x j))) atTop
        (𝓝 (Matrix.of fun i j => Real.sinc (Real.pi * (x i - x j)))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      exact h.tendsto_at (x := (x i, x j)) ⟨Ioc_subset_Icc_self (hx i (mem_univ i)),
        Ioc_subset_Icc_self (hx j (mem_univ j))⟩
    exact (continuous_id.matrix_det.tendsto _).comp hm

/-- The ordinary finite Hermite determinants converge to the sine void. -/
theorem windowDet_tendsto_sine {s : ℝ} (hs : 0 ≤ s) (h : BulkLimitOn s) :
    Tendsto (fun n => (1 - windowGram n s).det) atTop
      (𝓝 (PrimeCountingWindow.sineFredholmVoid s : ℂ)) := by
  simp_rw [windowDet_eq_series]
  simp only [windowMoment]
  rw [PrimeCountingWindow.sineFredholmVoid, Complex.ofReal_tsum]
  apply tendsto_tsum_of_dominated_convergence
    (NormedSpace.expSeries_div_hasSum_exp (Real.exp 1 * s)).summable
  · intro k
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((moment_tendsto h k).const_mul ((-1 : ℝ)^k))
  · filter_upwards [eventual_diag h] with n hn
    intro k
    simpa only [Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      using moment_bound hs hn k

theorem feature_memLp {n : ℕ} (hn : 0 < n) (i : Fin n) :
    MemLp (fun x => (feature n i x : ℂ)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp (continuous_feature n i)).aestronglyMeasurable).2
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [pow_two]
  by_contra he
  have hz := integral_undef he
  unfold feature at hz
  rw [integral_scaledMode_mul (by positivity), if_pos rfl] at hz
  exact one_ne_zero hz

theorem orthonormal_integrals {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    (∫ x : ℝ, conj (feature n i x : ℂ) * (feature n j x : ℂ)) =
      if i = j then 1 else 0 := by
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
  have hi := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℝ))
    (f := fun x => feature n i x * feature n j x)
  refine hi.trans ?_
  unfold feature
  rw [integral_scaledMode_mul (by positivity)]
  by_cases h : i = j
  · simp [h]
  · simp [h, show (i:ℕ) ≠ (j:ℕ) from fun he => h (Fin.ext he)]

/-- Spectral damping of the ordinary projection void. -/
theorem windowDet_bounds {n : ℕ} (hn : 0 < n) (s : ℝ) :
    0 ≤ (1 - windowGram n s).det.re ∧
      (1 - windowGram n s).det.re ≤ Real.exp (-(∫ t in Ioc 0 s, bulkKernel n t t)) := by
  let ψ := fun (i : Fin n) (x : ℝ) => (feature n i x : ℂ)
  have hQ := windowCompression_isHermitian volume ψ (Ioc 0 s)
  have hp (i : Fin n) : hQ.eigenvalues i ≤ 1 :=
    (windowCompression_eigenvalues_mem_Icc volume ψ (feature_memLp hn)
      (orthonormal_integrals hn) (I := Ioc 0 s) measurableSet_Ioc i).2
  have hd : (1 - windowGram n s).det =
      ((∏ i, (1 - hQ.eigenvalues i) : ℝ) : ℂ) := by
    change (1 - windowCompression volume ψ (Ioc 0 s)).det = _
    simpa only [Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
      neg_one_smul, neg_one_mul, ← sub_eq_add_neg] using
      hQ.det_one_add_smul_eq_prod_complex (-1 : ℂ)
  have ht : (∑ i, hQ.eigenvalues i) = ∫ t in Ioc 0 s, bulkKernel n t t := by
    have h := hQ.trace_eq_sum_eigenvalues.symm.trans
      (windowCompression_trace volume ψ (feature_memLp hn) (Ioc 0 s))
    simp only [ψ, complex_kernel] at h
    have hi := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioc (0 : ℝ) s))
      (f := fun t => bulkKernel n t t)
    simpa using congrArg Complex.re (h.trans hi)
  rw [hd, Complex.ofReal_re, ← ht]
  exact ⟨Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i),
    SoftEdge.gapProduct_le Finset.univ hQ.eigenvalues hp⟩

theorem diagonal_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => ∫ t in Ioc 0 s, bulkKernel n t t) atTop (𝓝 s) := by
  have h := bulkLimitOn_hermite s
  have hi : (∫ _t in Ioc (0 : ℝ) s, (1 : ℝ)) = s := by
    simp [Measure.real, Real.volume_Ioc, hs]
  conv => rhs; rw [← hi]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (2 : ℝ))
  · apply Eventually.of_forall
    intro n
    have hc : Continuous (fun t => bulkKernel n t t) :=
      continuous_finsetSum _ fun i _ => (continuous_feature n i).mul (continuous_feature n i)
    exact hc.aestronglyMeasurable
  · filter_upwards [eventual_diag h] with n hn
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := s))] with t ht
    have ht0 : 0 ≤ bulkKernel n t t := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg ht0]
    exact hn t (Ioc_subset_Icc_self ht)
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := s))] with t ht
    have ht' := Ioc_subset_Icc_self ht
    have hh : Tendsto (fun n => bulkKernel n t t) atTop (𝓝 (Real.sinc (Real.pi * (t-t)))) :=
      h.tendsto_at (x := (t,t)) ⟨ht',ht'⟩
    simpa using hh

end RiemannResearch.Analysis.GUEHermite.Ordinary

namespace RiemannResearch.Analysis.PrimeCountingWindow
open GUEHermite.Ordinary

/-- The ordinary sine void is nonnegative and at most the unit-intensity
Poisson void, including the endpoint at zero. -/
theorem sineFredholmVoid_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ sineFredholmVoid s ∧ sineFredholmVoid s ≤ Real.exp (-s) := by
  have he : Tendsto (fun n => (1 - windowGram n s).det.re) atTop (𝓝 (sineFredholmVoid s)) :=
    (Complex.continuous_re.tendsto (sineFredholmVoid s : ℂ)).comp
      (windowDet_tendsto_sine hs (GUEHermite.PalmGap.bulkLimitOn_hermite s))
  constructor
  · exact ge_of_tendsto he ((eventually_gt_atTop 0).mono fun n hn => (windowDet_bounds hn s).1)
  · exact le_of_tendsto_of_tendsto he (diagonal_tendsto hs).neg.rexp
      ((eventually_gt_atTop 0).mono fun n hn => (windowDet_bounds hn s).2)

theorem sineFredholmVoid_tendsto : Tendsto sineFredholmVoid atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    ((eventually_ge_atTop 0).mono fun _ hs => (sineFredholmVoid_bounds hs).1)
    ((eventually_ge_atTop 0).mono fun _ hs => (sineFredholmVoid_bounds hs).2)

end RiemannResearch.Analysis.PrimeCountingWindow
