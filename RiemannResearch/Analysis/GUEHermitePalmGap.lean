import RiemannResearch.Analysis.GUEHermiteProjection
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.LinearAlgebra.DeterminantTraceBounds
import RiemannResearch.Probability.ContinuousProjectionFredholm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix

/-!
# First gaps from finite GUE window determinants

We unfold the probabilists' Hermite projection at the bulk center and remove
its evaluation direction there. The order of the window Gram matrix is the
GUE matrix size. The Fredholm coefficients have a separate integration order.

For the classical, locally uniform Hermite asymptotic used in `BulkLimitOn`,
see Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*,
§3.5, or T. Kemp, *Random Matrix Theory*, Proposition 17.5,
https://mathweb.ucsd.edu/~tkemp/RMT.Notes.pdf. The latter uses intensity
1/π before the additional dilation by π. The reduced Palm formula is the
Schur complement of the anchor (Shirai and Takahashi, 2003).
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.GUEHermite.PalmGap
open RiemannResearch.RH.Pareto.ResidueMellin
open ProbabilityTheory.ContinuousProjectionDPP

/-- The unscaled Hermite weight is exp(-x²/2). At the center its microscopic
length for unit limiting intensity is π/√n. -/
def feature (n : ℕ) (i : Fin n) (x : ℝ) : ℝ :=
  scaledMode (Real.pi / Real.sqrt n) i.val x

def bulkKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ i : Fin n, feature n i x * feature n i y

theorem bulkKernel_eq_hermiteKernel (n : ℕ) (x y : ℝ) :
    bulkKernel n x y = GUEHermite.kernel (Real.pi / Real.sqrt n) n x y := by
  exact Fin.sum_univ_eq_sum_range (fun k => scaledMode (Real.pi / Real.sqrt n) k x *
    scaledMode (Real.pi / Real.sqrt n) k y) n

/-- Every positive matrix size has positive intensity at the bulk anchor. -/
theorem bulkKernel_origin_pos {n : ℕ} (hn : 0 < n) : 0 < bulkKernel n 0 0 := by
  have hm : 0 < mode 0 0 := by
    change 0 < (((Polynomial.hermite 0).map (Int.castRingHom ℝ)).eval 0 *
      Real.exp (-(1/4 : ℝ) * (0 : ℝ)^2)) /
      Real.sqrt (((0 : ℕ).factorial : ℝ) * Real.sqrt (Real.pi / (1/2)))
    have hp : (((Polynomial.hermite 0).map (Int.castRingHom ℝ)).eval 0) = 1 := by simp
    rw [hp]
    positivity
  let i : Fin n := ⟨0, hn⟩
  have hf : 0 < feature n i 0 := by
    change 0 < Real.sqrt (Real.pi / Real.sqrt n) * mode 0 ((Real.pi / Real.sqrt n) * 0)
    rw [mul_zero]
    exact mul_pos (by positivity) hm
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (feature n j 0))
    ⟨i, Finset.mem_univ _, mul_pos hf hf⟩

private theorem bulkKernel_symm (n : ℕ) (x y : ℝ) : bulkKernel n x y = bulkKernel n y x := by
  unfold bulkKernel
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem continuous_feature (n : ℕ) (i : Fin n) : Continuous (feature n i) := by
  unfold feature scaledMode mode
  fun_prop

/-- Hermite features after subtracting their component in the anchor direction. -/
def palmFeature (n : ℕ) (i : Fin n) (x : ℝ) : ℝ :=
  feature n i x - (bulkKernel n x 0 / bulkKernel n 0 0) * feature n i 0

def palmKernel (n : ℕ) (x y : ℝ) : ℝ :=
  bulkKernel n x y - bulkKernel n x 0 * bulkKernel n 0 y / bulkKernel n 0 0

/-- The projected features give exactly the Schur-complement kernel. -/
theorem palmFeature_gram (n : ℕ) (x y : ℝ) :
    ∑ i : Fin n, palmFeature n i x * palmFeature n i y = palmKernel n x y := by
  let c (t : ℝ) := bulkKernel n t 0 / bulkKernel n 0 0
  calc
    _ = ∑ i : Fin n, ((feature n i x * feature n i y -
          c y * (feature n i x * feature n i 0)) - c x * (feature n i 0 * feature n i y) +
          (c x * c y) * (feature n i 0 * feature n i 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            dsimp [palmFeature, c]
            ring
    _ = bulkKernel n x y - c y * bulkKernel n x 0 - c x * bulkKernel n 0 y +
          (c x * c y) * bulkKernel n 0 0 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              bulkKernel]
    _ = _ := by
      unfold palmKernel
      rw [bulkKernel_symm n 0 y]
      by_cases h : bulkKernel n 0 0 = 0
      · simp [c, h]
      · dsimp [c]
        field_simp [h]
        ring

private theorem continuous_palmFeature (n : ℕ) (i : Fin n) : Continuous (palmFeature n i) := by
  unfold palmFeature bulkKernel
  exact (continuous_feature n i).sub (((continuous_finsetSum _ fun j _ =>
    (continuous_feature n j).mul continuous_const).div_const _).mul continuous_const)

private theorem palmKernel_diag_le (n : ℕ) (x : ℝ) : palmKernel n x x ≤ bulkKernel n x x := by
  unfold palmKernel
  rw [bulkKernel_symm n 0 x]
  apply sub_le_self
  apply div_nonneg (mul_self_nonneg _)
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The finite matrix whose determinant is the right Palm hole probability. -/
def windowGram (n : ℕ) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  featureCrossGram (volume.restrict (Ioc 0 s)) (fun i x => (palmFeature n i x : ℂ))

private theorem complex_kernel (n : ℕ) (x y : ℝ) :
    ProbabilityTheory.ContinuousProjectionDPP.kernel (fun i t => (palmFeature n i t : ℂ)) x y =
      (palmKernel n x y : ℂ) := by
  rw [← palmFeature_gram]
  simp [ProbabilityTheory.ContinuousProjectionDPP.kernel]

private def cube (s : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  univ.pi fun _ => Ioc 0 s

private def tupleDet (K : ℝ → ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (Matrix.of fun i j => K (x i) (x j)).det

private def moment (K : ℝ → ℝ → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  (∫ x in cube s k, tupleDet K x) / (k.factorial : ℝ)

/-- The integrated order-k correlation determinant divided by k factorial. -/
def windowMoment (n : ℕ) (s : ℝ) (k : ℕ) : ℝ := moment (palmKernel n) s k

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
    Integrable (fun x => conj (palmFeature n i x : ℂ) * (palmFeature n j x : ℂ))
      (volume.restrict (Ioc 0 s)) := by
  have hc : Continuous (fun x => conj (palmFeature n i x : ℂ) * (palmFeature n j x : ℂ)) :=
    (Complex.continuous_conj.comp (Complex.continuous_ofReal.comp (continuous_palmFeature n i))).mul
      (Complex.continuous_ofReal.comp (continuous_palmFeature n j))
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem det_ofReal {k : ℕ} (K : ℝ → ℝ → ℝ) (x : Fin k → ℝ) :
    (Matrix.of (fun i j => (K (x i) (x j) : ℂ))).det = (tupleDet K x : ℂ) :=
  (RingHom.map_det Complex.ofRealHom (Matrix.of fun i j => K (x i) (x j))).symm

/-- Exact finite Fredholm expansion of the n by n compression. -/
theorem windowDet_eq_series (n : ℕ) (s : ℝ) :
    (1 - windowGram n s).det =
      ∑' k : ℕ, (((-1 : ℝ)^k * windowMoment n s k : ℝ) : ℂ) := by
  have he := finiteKernelFredholmSeries_eq_det
    (fun (i : Fin n) (x : ℝ) => (palmFeature n i x : ℂ)) (cross_integrable n s) (-1 : ℂ)
  simp only [neg_one_smul, ← sub_eq_add_neg] at he
  unfold windowGram
  rw [← he]
  unfold finiteKernelFredholmSeries
  apply tsum_congr
  intro k
  simp_rw [complex_kernel, det_ofReal]
  have hi := integral_ofReal (𝕜 := ℂ)
    (μ := Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Ioc 0 s)))
    (f := fun x : Fin k → ℝ => tupleDet (palmKernel n) x)
  have hm := congrArg (fun z : ℂ => (-1 : ℂ)^k * (z / (k.factorial : ℂ))) hi
  simp only [windowMoment, moment, cube_pi, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast] at hm ⊢
  convert! hm using 6 <;> first | rfl | (funext x; rfl) | infer_instance

private theorem tuple_continuous (n k : ℕ) :
    Continuous (fun x : Fin k → ℝ => tupleDet (palmKernel n) x) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun x : Fin k → ℝ => palmKernel n (x i) (x j))
  simp_rw [← palmFeature_gram]
  exact continuous_finsetSum _ fun l _ =>
    ((continuous_palmFeature n l).comp (continuous_apply i)).mul
    ((continuous_palmFeature n l).comp (continuous_apply j))

/-- The matrix size disappears from the bound on each fixed correlation order. -/
private theorem tuple_norm_le (n k : ℕ) (x : Fin k → ℝ)
    (hd : ∀ i, bulkKernel n (x i) (x i) ≤ 2) :
    ‖tupleDet (palmKernel n) x‖ ≤ (Real.exp 1) ^ k := by
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => palmKernel n (x i) (x j)
  let V : Matrix (Fin n) (Fin k) ℝ := fun l i => palmFeature n l (x i)
  have hv : V.conjTranspose * V = A := by
    ext i j
    change (∑ l : Fin n, star (palmFeature n l (x i)) * palmFeature n l (x j)) =
      palmKernel n (x i) (x j)
    simpa only [star_trivial] using palmFeature_gram n (x i) (x j)
  have hA : A.PosSemidef := hv ▸ Matrix.posSemidef_conjTranspose_mul_self V
  have htr : A.trace ≤ ∑ _i : Fin k, (2 : ℝ) :=
    Finset.sum_le_sum fun i _ => (palmKernel_diag_le n (x i)).trans (hd i)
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
    ‖moment (palmKernel n) s k‖ ≤ (Real.exp 1 * s)^k / (k.factorial : ℝ) := by
  let _ : IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict (cube s k)) :=
    ⟨by simp [cube, Real.volume_pi_Ioc]⟩
  have hb : ∀ᵐ x ∂(volume.restrict (cube s k)),
      ‖tupleDet (palmKernel n) x‖ ≤ (Real.exp 1)^k := by
    filter_upwards [ae_restrict_mem (μ := volume) (cube_measurable s k)] with x hx
    exact tuple_norm_le n k x fun i => hd (x i) (Ioc_subset_Icc_self (hx i (mem_univ i)))
  have hi := norm_integral_le_of_norm_le_const hb
  rw [measureReal_restrict_apply_univ, cube_vol hs k] at hi
  unfold moment
  rw [norm_div, Real.norm_natCast, mul_pow]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

/-- The classical bulk Hermite asymptotic is required only on the chosen
window, including the anchor on its boundary. -/
def BulkLimitOn (s : ℝ) : Prop :=
  TendstoUniformlyOn (fun n (p : ℝ × ℝ) => bulkKernel n p.1 p.2)
    (fun p => Real.sinc (Real.pi * (p.1 - p.2))) atTop (Icc 0 s ×ˢ Icc 0 s)

private theorem palmKernel_tendsto {s : ℝ} (hs : 0 ≤ s) (h : BulkLimitOn s)
    {x y : ℝ} (hx : x ∈ Icc 0 s) (hy : y ∈ Icc 0 s) :
    Tendsto (fun n => palmKernel n x y) atTop (𝓝 (reducedSineKernel x y)) := by
  have hp (a b : ℝ) (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
      Tendsto (fun n => bulkKernel n a b) atTop (𝓝 (Real.sinc (Real.pi * (a-b)))) :=
    h.tendsto_at (x := (a,b)) ⟨ha, hb⟩
  have hz : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  have h00 : Tendsto (fun n => bulkKernel n 0 0) atTop (𝓝 1) := by
    simpa using hp 0 0 hz hz
  have hxy := (hp x y hx hy).sub (((hp x 0 hx hz).mul (hp 0 y hz hy)).div h00 one_ne_zero)
  simpa [palmKernel, reducedSineKernel] using hxy

private theorem eventual_diag {s : ℝ} (h : BulkLimitOn s) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 s, bulkKernel n t t ≤ 2 := by
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) 1 zero_lt_one] with n hn
  intro t ht
  have hb := hn (t,t) ⟨ht, ht⟩
  simp only [sub_self, mul_zero, Real.sinc_zero, Real.dist_eq] at hb
  rcases abs_lt.mp hb with ⟨h₁, h₂⟩
  linarith

private theorem moment_tendsto {s : ℝ} (hs : 0 ≤ s) (h : BulkLimitOn s) (k : ℕ) :
    Tendsto (fun n => moment (palmKernel n) s k) atTop
      (𝓝 (PrimeCountingWindow.palmWindowMoment 0 s k)) := by
  simp only [PrimeCountingWindow.palmWindowMoment, neg_zero]
  unfold moment
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Fin k → ℝ => (Real.exp 1)^k)
  · exact Eventually.of_forall fun n => (tuple_continuous n k).aestronglyMeasurable
  · filter_upwards [eventual_diag h] with n hn
    filter_upwards [ae_restrict_mem (μ := volume) (cube_measurable s k)] with x hx
    exact tuple_norm_le n k x fun i => hn (x i) (Ioc_subset_Icc_self (hx i (mem_univ i)))
  · exact integrableOn_const (by simp [cube, Real.volume_pi_Ioc])
  · filter_upwards [ae_restrict_mem (μ := volume) (cube_measurable s k)] with x hx
    have hm : Tendsto (fun n => Matrix.of (fun i j => palmKernel n (x i) (x j))) atTop
        (𝓝 (Matrix.of fun i j => reducedSineKernel (x i) (x j))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      exact palmKernel_tendsto hs h (Ioc_subset_Icc_self (hx i (mem_univ i)))
        (Ioc_subset_Icc_self (hx j (mem_univ j)))
    exact (continuous_id.matrix_det.tendsto _).comp hm

/-- The n by n reduced Hermite window determinant tends to the same sine-Palm
Fredholm survival used for the arithmetic first-gap comparison. -/
theorem windowDet_tendsto_sinePalm {s : ℝ} (hs : 0 ≤ s) (h : BulkLimitOn s) :
    Tendsto (fun n => (1 - windowGram n s).det) atTop
      (𝓝 (PrimeCountingWindow.palmTwoGapVoid 0 s : ℂ)) := by
  simp_rw [windowDet_eq_series]
  simp only [windowMoment]
  rw [PrimeCountingWindow.palmTwoGapVoid, Complex.ofReal_tsum]
  apply tendsto_tsum_of_dominated_convergence
    (NormedSpace.expSeries_div_hasSum_exp (Real.exp 1 * s)).summable
  · intro k
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((moment_tendsto hs h k).const_mul ((-1 : ℝ)^k))
  · filter_upwards [eventual_diag h] with n hn
    intro k
    simpa only [Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      using moment_bound hs hn k

open OrdinateLagPhase SinePalmFirstGapContour AriasRodgersSpacing ThreePrimeFirstGap
open SinePalmGapBlockSieve

private theorem continuous_windowDet (n : ℕ) :
    Continuous (fun s : ℝ => (1 - windowGram n s).det) := by
  apply Continuous.matrix_det
  apply continuous_const.sub
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let f (x : ℝ) := conj (palmFeature n i x : ℂ) * (palmFeature n j x : ℂ)
  have hf : Continuous f :=
    (Complex.continuous_conj.comp (Complex.continuous_ofReal.comp (continuous_palmFeature n i))).mul
      (Complex.continuous_ofReal.comp (continuous_palmFeature n j))
  have he (s : ℝ) : windowGram n s i j = ∫ x in (0 : ℝ)..max 0 s, f x := by
    change (∫ x in Ioc (0 : ℝ) s, f x) = _
    rcases le_total (0 : ℝ) s with h | h
    · rw [max_eq_right h, intervalIntegral.integral_of_le h]
    · simp [max_eq_left h, Ioc_eq_empty (not_lt.mpr h)]
  simp_rw [he]
  exact (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0).comp
    (continuous_const.max continuous_id)

private theorem windowDet_bound {n : ℕ} {s R : ℝ} (hs : 0 ≤ s) (hsR : s ≤ R)
    (hd : ∀ t ∈ Icc 0 R, bulkKernel n t t ≤ 2) :
    ‖(1 - windowGram n s).det‖ ≤ Real.exp (Real.exp 1 * R) := by
  let f (k : ℕ) : ℂ := (((-1 : ℝ)^k * windowMoment n s k : ℝ) : ℂ)
  let b (k : ℕ) : ℝ := (Real.exp 1 * R)^k / (k.factorial : ℝ)
  have hb : HasSum b (Real.exp (Real.exp 1 * R)) := by
    simpa only [b, ← Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (Real.exp 1 * R)
  have hf (k : ℕ) : ‖f k‖ ≤ b k := by
    simp only [f, Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    apply (moment_bound hs (fun t ht => hd t ⟨ht.1, ht.2.trans hsR⟩) k).trans
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos 1).le hs)
      (mul_le_mul_of_nonneg_left hsR (Real.exp_pos 1).le) k) (Nat.cast_nonneg _)
  have hsum : Summable f := hb.summable.of_norm_bounded hf
  rw [windowDet_eq_series]
  change ‖∑' k, f k‖ ≤ _
  calc
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' k, b k := hsum.norm.tsum_le_tsum hf hb.summable
    _ = _ := hb.tsum_eq

/-- Fixed-width Fourier integral of the finite reduced GUE determinant. -/
def windowDetIntegral (n : ℕ) (ξ R : ℝ) : ℂ :=
  1 + (ξ : ℂ) * Complex.I *
    ∫ u in (0 : ℝ)..R, (1 - windowGram n u).det * phase ξ u

theorem windowDetIntegral_tendsto {R : ℝ} (hR : 0 ≤ R) (h : BulkLimitOn R) (ξ : ℝ) :
    Tendsto (fun n => windowDetIntegral n ξ R) atTop (𝓝 (fredholmIntegral ξ R)) := by
  have hφ : Continuous (phase ξ) := by unfold phase; fun_prop
  have hi : Tendsto (fun n => ∫ u in Ioc (0 : ℝ) R, (1 - windowGram n u).det * phase ξ u)
      atTop (𝓝 (∫ u in Ioc (0 : ℝ) R,
        (PrimeCountingWindow.palmTwoGapVoid 0 u : ℂ) * phase ξ u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (Real.exp 1 * R))
    · exact Eventually.of_forall fun n => ((continuous_windowDet n).mul hφ).aestronglyMeasurable
    · filter_upwards [eventual_diag h] with n hn
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := R))] with u hu
      rw [norm_mul, norm_phase, mul_one]
      exact windowDet_bound hu.1.le hu.2 hn
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := R))] with u hu
      have huR : Icc (0 : ℝ) u ⊆ Icc 0 R := Icc_subset_Icc_right hu.2
      exact (windowDet_tendsto_sinePalm hu.1.le (h.mono (Set.prod_mono huR huR))).mul_const _
  simpa only [windowDetIntegral, fredholmIntegral, intervalIntegral.integral_of_le hR] using
    (hi.const_mul ((ξ : ℂ) * Complex.I)).const_add (1 : ℂ)

/-- Taking matrix size to infinity first and then removing the width cutoff
evaluates the model side of the dyadic critical-frequency comparison. -/
theorem iterated_windowDetIntegral {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) (h : ∀ R, 0 ≤ R → BulkLimitOn R) (ξ : ℝ) :
    Tendsto (fun R : ℝ => limUnder atTop (fun n => windowDetIntegral n ξ R)) atTop
      (𝓝 (charFun (firstPalmLaw P : Measure ℝ) ξ)) := by
  apply (fredholmIntegral_tendsto hP ξ id tendsto_id).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (windowDetIntegral_tendsto hR (h R hR) ξ).limUnder_eq.symm

/-- info: 'RiemannResearch.Analysis.GUEHermite.PalmGap.windowDet_eq_series' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms windowDet_eq_series

/-- info: 'RiemannResearch.Analysis.GUEHermite.PalmGap.windowDet_tendsto_sinePalm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms windowDet_tendsto_sinePalm

/-- info: 'RiemannResearch.Analysis.GUEHermite.PalmGap.iterated_windowDetIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iterated_windowDetIntegral

end RiemannResearch.Analysis.GUEHermite.PalmGap
