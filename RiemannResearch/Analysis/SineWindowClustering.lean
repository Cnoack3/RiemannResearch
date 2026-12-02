import RiemannResearch.Analysis.DysonFourPointCluster
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Separated clusters of the stationary sine process -/
noncomputable section
open Filter Function Matrix MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.DysonFourPoint

/-- The finite correlation matrix of the unit-intensity sine process. -/
def sineGram {ι : Type*} (x : ι → ℝ) : Matrix ι ι ℝ := fun i j => S (x i - x j)

/-- The finite-density factorization in the cluster argument of Soshnikov,
*Determinantal random point fields*, Theorem 7 and Lemma 5,
https://arxiv.org/pdf/math/0002099. -/
theorem sineGram_separated_det {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (x : ι → ℝ) (y : κ → ℝ) :
    Tendsto (fun t : ℝ => (sineGram (Sum.elim x (fun j => y j + t))).det)
      atTop (𝓝 ((sineGram x).det * (sineGram y).det)) := by
  have cross (a b : ℝ) : Tendsto (fun t : ℝ => S ((b+t)-a)) atTop (𝓝 0) := by
    have h := S_tendsto.comp (tendsto_atTop_add_const_right atTop (b-a) tendsto_id)
    exact h.congr fun t => congrArg S (by dsimp; ring)
  have back (a b : ℝ) : Tendsto (fun t : ℝ => S (a-(b+t))) atTop (𝓝 0) := by
    convert cross a b using 1
    funext t
    change Real.sinc (Real.pi * (a-(b+t))) = Real.sinc (Real.pi * ((b+t)-a))
    rw [show Real.pi * (a-(b+t)) = -(Real.pi * ((b+t)-a)) by ring, Real.sinc_neg]
  let D := Matrix.fromBlocks (sineGram x) 0 0 (sineGram y)
  have hm : Tendsto (fun t : ℝ => sineGram (Sum.elim x (fun j => y j + t))) atTop (𝓝 D) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact tendsto_const_nhds
      | inr j => exact back (x i) (y j)
    | inr i =>
      cases j with
      | inl j => exact cross (x j) (y i)
      | inr j => simp [sineGram, D]
  have hd := (continuous_id.matrix_det.tendsto _).comp hm
  simpa only [D, Matrix.det_fromBlocks_zero₂₁, Function.comp_def, id_eq] using hd

theorem norm_sineGram_det_le_one {d : Type*} [Fintype d] [DecidableEq d] (z : d → ℝ) :
    ‖(sineGram z).det‖ ≤ 1 := by
  let e := Fintype.equivFin d
  have he : sineGram z =
      (PrimeCountingWindow.stationarySineGram (z ∘ e.symm)).submatrix e e := by
    ext i j
    simp [sineGram, S, PrimeCountingWindow.stationarySineGram]
  rw [he, Matrix.det_submatrix_equiv_self]
  have h := PrimeCountingWindow.stationarySineGram_det_bounds (z ∘ e.symm)
  simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

/-- All separated-cluster integrals against an integrable weight factor in
the limit, with arbitrary fixed cluster sizes. -/
theorem integral_sineGram_separated {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ι → ℝ) (y : Ω → κ → ℝ) (hx : Measurable x) (hy : Measurable y)
    (w : Ω → ℝ) (hw : Integrable w μ) :
    Tendsto (fun n : ℕ => ∫ a, w a *
      (sineGram (Sum.elim (x a) (fun j => y a j + n))).det ∂μ) atTop
        (𝓝 (∫ a, w a * ((sineGram (x a)).det * (sineGram (y a)).det) ∂μ)) := by
  have hc : Continuous (fun z : (ι ⊕ κ) → ℝ => (sineGram z).det) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Real.continuous_sinc.comp
      (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))
  let z (n : ℕ) (a : Ω) : ι ⊕ κ → ℝ := Sum.elim (x a) (fun j => y a j + n)
  have hz (n : ℕ) : Measurable (z n) := by
    apply measurable_pi_lambda
    intro i
    cases i with
    | inl i => exact (measurable_pi_apply i).comp hx
    | inr j => exact ((measurable_pi_apply j).comp hy).add_const (n : ℝ)
  have hsm (n : ℕ) : AEStronglyMeasurable (fun a => w a * (sineGram (z n a)).det) μ :=
    hw.aestronglyMeasurable.mul (hc.measurable.comp (hz n)).aestronglyMeasurable
  apply tendsto_integral_of_dominated_convergence (fun a => ‖w a‖) hsm hw.norm
  · intro n
    exact ae_of_all _ fun a => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg (w a)) (norm_sineGram_det_le_one (z n a))
  · exact ae_of_all _ fun a => tendsto_const_nhds.mul
      ((sineGram_separated_det (x a) (y a)).comp tendsto_natCast_atTop_atTop)

/-- The unshifted Fredholm coefficient, integrating independently sampled
positions in a window with probability law μ. -/
def windowMean (μ : ProbabilityMeasure ℝ) (k : ℕ) : ℝ :=
  ∫ z, (sineGram z).det ∂Measure.pi (fun _ : Fin k => (μ : Measure ℝ))

private def weight (a : ℝ) (k : ℕ) := (-a)^k / k.factorial

private theorem summable_weight (a : ℝ) : Summable (fun k => ‖weight a k‖) := by
  simpa [weight, Real.norm_eq_abs, abs_div, abs_pow] using Real.summable_pow_div_factorial |a|

/-- For normalized Lebesgue measure on a window of length a this is its
ordinary sine Fredholm void series. -/
def windowSeries (μ : ProbabilityMeasure ℝ) (a : ℝ) : ℝ :=
  ∑' k, weight a k * windowMean μ k

def twoWindowMean (μ ν : ProbabilityMeasure ℝ) (r s n : ℕ) : ℝ :=
  ∫ z : (Fin r → ℝ) × (Fin s → ℝ),
    (sineGram (Sum.elim z.1 (fun j => z.2 j + n))).det
    ∂(Measure.pi fun _ : Fin r => (μ : Measure ℝ)).prod
      (Measure.pi fun _ : Fin s => (ν : Measure ℝ))

/-- The mixed Fredholm series with the second window translated n units. -/
def twoWindowSeries (μ ν : ProbabilityMeasure ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, (weight a p.1 * weight b p.2) * twoWindowMean μ ν p.1 p.2 n

private theorem mean_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (z : Ω → ι → ℝ) :
    ‖∫ w, (sineGram (z w)).det ∂P‖ ≤ 1 := by
  simpa using (norm_integral_le_of_norm_le (μ := P) (integrable_const (1 : ℝ))
    (ae_of_all _ fun w => norm_sineGram_det_le_one (z w)))

/-- The two-window Fredholm series converges to the product of the one-window
series. The exponential majorants control all orders simultaneously. -/
theorem twoWindowSeries_tendsto (μ ν : ProbabilityMeasure ℝ) (a b : ℝ) :
    Tendsto (twoWindowSeries μ ν a b) atTop (𝓝 (windowSeries μ a * windowSeries ν b)) := by
  have hc (r s : ℕ) : Tendsto (twoWindowMean μ ν r s) atTop
      (𝓝 (windowMean μ r * windowMean ν s)) := by
    let M := Measure.pi (fun _ : Fin r => (μ : Measure ℝ))
    let N := Measure.pi (fun _ : Fin s => (ν : Measure ℝ))
    have h := integral_sineGram_separated (M.prod N) Prod.fst Prod.snd
      measurable_fst measurable_snd (fun _ => (1 : ℝ)) (integrable_const _)
    have he := integral_prod_mul (μ := M) (ν := N)
      (fun z : Fin r → ℝ => (sineGram z).det) (fun z : Fin s → ℝ => (sineGram z).det)
    simp only [one_mul] at h
    rw [he] at h
    exact h
  have hs (η : ProbabilityMeasure ℝ) (c : ℝ) :
      Summable (fun k => ‖weight c k * windowMean η k‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_weight c)
    intro k
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mean_bound _ id)
  unfold windowSeries
  rw [tsum_mul_tsum_of_summable_norm (hs μ a) (hs ν b)]
  apply tendsto_tsum_of_dominated_convergence (bound := fun p : ℕ × ℕ =>
      ‖weight a p.1‖ * ‖weight b p.2‖)
  · simpa only [norm_norm] using summable_mul_of_summable_norm
      (f := fun k => ‖weight a k‖) (g := fun k => ‖weight b k‖)
      (by simpa using summable_weight a) (by simpa using summable_weight b)
  · intro p
    convert (hc p.1 p.2).const_mul (weight a p.1 * weight b p.2) using 2 <;> ring
  · apply Eventually.of_forall
    intro n p
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (mean_bound _ _)

end RiemannResearch.Analysis.DysonFourPoint
