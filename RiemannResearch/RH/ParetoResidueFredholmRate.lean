import RiemannResearch.RH.ParetoResidueWindowFredholm
import RiemannResearch.Analysis.FredholmGramPerturbation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! # Linear Fredholm error for bounded residue windows
Entrywise perturbation is applied to each complex Gram determinant before summation. -/

noncomputable section
open Filter MeasureTheory Matrix Set
open scoped BigOperators ENNReal ComplexOrder
namespace RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.Analysis.FredholmGramPerturbation
open ProbabilityTheory.ContinuousProjectionDPP

theorem windowFredholm_kernel_error {W : Set ℝ} (hW : MeasurableSet W) (hvol : volume W < ⊤)
    (K G : ℝ → ℝ → ℂ)
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (pK : ∀ k (x : Fin k → ℝ), (Matrix.of fun i j => K (x i) (x j)).PosSemidef)
    (pG : ∀ k (x : Fin k → ℝ), (Matrix.of fun i j => G (x i) (x j)).PosSemidef)
    {M e : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e)
    (dK : ∀ x ∈ W, (K x x).re ≤ M) (dG : ∀ x ∈ W, (G x x).re ≤ M)
    (hk : ∀ x ∈ W, ∀ y ∈ W, ‖K x y - G x y‖ ≤ e) (u : ℂ) :
    let s := ‖u‖ * volume.real W
    ‖windowFredholm W K u - windowFredholm W G u‖ ≤ e * (s * (1 + M * s) * Real.exp (M * s)) := by
  classical
  let μ := volume.restrict W
  let w := volume.real W
  let s := ‖u‖ * w
  let ν := fun k : ℕ => Measure.pi (fun _ : Fin k => μ)
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hvol⟩
  have hν (k : ℕ) : (ν k).real univ = w ^ k := by
    simp [ν, μ, w, Measure.real, Measure.pi_univ, ENNReal.toReal_pow]
  have aeW (k : ℕ) : ∀ᵐ x ∂ν k, ∀ i, x i ∈ W := by
    have heq : ν k = (volume : Measure (Fin k → ℝ)).restrict (univ.pi fun _ => W) :=
      (Measure.restrict_pi_pi _ _).symm
    rw [heq]
    exact (ae_restrict_mem (MeasurableSet.univ_pi fun _ => hW)).mono fun x hx i => hx i (mem_univ i)
  let detK := fun (B : ℝ → ℝ → ℂ) (k : ℕ) (x : Fin k → ℝ) =>
    (Matrix.of fun i j => B (x i) (x j)).det
  have int (B : ℝ → ℝ → ℂ) (hB : Continuous (fun p : ℝ × ℝ => B p.1 p.2))
      (pB : ∀ k (x : Fin k → ℝ), (Matrix.of fun i j => B (x i) (x j)).PosSemidef)
      (dB : ∀ x ∈ W, (B x x).re ≤ M) (k : ℕ) : Integrable (detK B k) (ν k) := by
    apply (integrable_const (M ^ k)).mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.matrix_det
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      change Continuous (fun x : Fin k → ℝ => B (x i) (x j))
      have hpair : Continuous (fun x : Fin k → ℝ => (x i, x j)) :=
        (continuous_apply i).prodMk (continuous_apply j)
      exact hB.comp hpair
    · exact (aeW k).mono fun x hx => det_bound hM (pB _ _) (fun i => dB _ (hx i))
  let f := fun (B : ℝ → ℝ → ℂ) (k : ℕ) => u ^ k * ((∫ x, detK B k x ∂ν k) / (k.factorial : ℂ))
  have hg : Summable (f G) := by
    apply (NormedSpace.expSeries_div_hasSum_exp (M * s)).summable.of_norm_bounded
    intro k
    have hpoint : ∀ᵐ x ∂ν k, ‖detK G k x‖ ≤ M ^ k :=
      (aeW k).mono fun x hx => det_bound hM (pG k x) (fun i => dG _ (hx i))
    have h := norm_integral_le_of_norm_le_const hpoint
    dsimp only [f]
    rw [norm_mul, norm_pow, norm_div, Complex.norm_natCast, ← mul_div_assoc]
    rw [hν] at h
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
      (by positivity : 0 ≤ (k.factorial : ℝ))).trans_eq ?_
    simp only [s, mul_pow]
    ring
  have hcoef (k : ℕ) : ‖f K k - f G k‖ ≤
      e * ((k : ℝ) ^ 2 * M ^ (k - 1) * s ^ k / (k.factorial : ℝ)) := by
    have hpoint : ∀ᵐ x ∂ν k, ‖detK K k x - detK G k x‖ ≤ (k : ℝ) ^ 2 * e * M ^ (k - 1) :=
      (aeW k).mono fun x hx => det_difference hM (pK k x) (pG k x)
        (fun i => dK _ (hx i)) (fun i => dG _ (hx i)) (fun i j => hk _ (hx i) _ (hx j))
    have h := norm_integral_le_of_norm_le_const hpoint
    rw [hν] at h
    dsimp only [f]
    rw [← mul_sub, ← sub_div, ← integral_sub (int K hK pK dK k) (int G hG pG dG k),
      norm_mul, norm_pow, norm_div, Complex.norm_natCast, ← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
      (by positivity : 0 ≤ (k.factorial : ℝ))).trans_eq ?_
    simp only [s, mul_pow]
    ring
  have hsum := (weighted_exp_sum M s).mul_left e
  have hd : Summable (fun k => f K k - f G k) := hsum.summable.of_norm_bounded hcoef
  have hf : Summable (f K) := by simpa using hd.add hg
  change ‖(∑' k, f K k) - (∑' k, f G k)‖ ≤ _
  rw [← hf.tsum_sub hg]
  exact (norm_tsum_le_tsum_norm hd.norm).trans
    ((hd.norm.tsum_le_tsum hcoef hsum.summable).trans_eq hsum.tsum_eq)

/-- Put the finite-stage count on the exact probability law into the
Fredholm comparison. The limiting row can be chosen in a different space. -/
theorem actualClass_generating_error {N : ℕ} {c : ℝ} (S : Submodule ℂ (ClassFiber N))
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (u : ℝ → U) (hu : Continuous u) {W : Set ℝ} (hW : MeasurableSet W) (hv : volume W < ⊤)
    {M e : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e)
    (hd : ∀ x ∈ W, (kernel (actualClassMode N c S) x x).re ≤ M)
    (huD : ∀ x ∈ W, (inner ℂ (u x) (u x)).re ≤ M)
    (hk : ∀ x ∈ W, ∀ y ∈ W, ‖kernel (actualClassMode N c S) x y - inner ℂ (u x) (u y)‖ ≤ e)
    (z : ℂ) :
    let s := ‖z - 1‖ * volume.real W
    ‖(∫ p, z ^ windowCount W p ∂actualClassLaw N c S) -
      windowFredholm W (fun x y => inner ℂ (u x) (u y)) (z - 1)‖ ≤
      e * (s * (1 + M * s) * Real.exp (M * s)) := by
  rw [show (∫ p, z ^ windowCount W p ∂actualClassLaw N c S) =
      windowFredholm W (kernel (actualClassMode N c S)) (z - 1) from
    windowCount_generating_fredholm _ (actualClassMode_memLp c S) (actualClassMode_gram c S) hW z]
  apply windowFredholm_kernel_error hW hv
  · simp only [actualClassMode_kernel]
    exact ((S.starProjection.continuous.comp (chartClassVector_continuous N c)).comp continuous_fst).inner
      ((S.starProjection.continuous.comp (chartClassVector_continuous N c)).comp continuous_snd)
  · exact (hu.comp continuous_fst).inner (hu.comp continuous_snd)
  · intro k x
    simp only [actualClassMode_kernel]
    exact Matrix.posSemidef_gram ℂ _
  · exact fun k x => Matrix.posSemidef_gram ℂ _
  · exact hM
  · exact he
  · exact hd
  · exact huD
  · exact hk

end RiemannResearch.RH.Pareto.ResidueMellin
