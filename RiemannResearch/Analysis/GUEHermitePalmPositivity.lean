import RiemannResearch.Analysis.GUEHermiteOrdinaryVoid
import RiemannResearch.Analysis.GUEHermitePalmGap
import RiemannResearch.Analysis.GUEHermiteBulkRate
import RiemannResearch.Probability.GramNormalizedWindowLaw
import RiemannResearch.LinearAlgebra.WindowCompressionComparison
import RiemannResearch.Probability.ContinuousProjectionCompression

/-!
# Positivity of the reduced sine Fredholm survival

Removing the evaluation direction from the finite Hermite projection
preserves the contraction bound. The established uniform bulk limit then
transfers nonnegativity to the reduced Fredholm series.
-/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped BigOperators Topology ComplexConjugate ComplexOrder
namespace RiemannResearch.Analysis.GUEHermite.PalmGap
open ProbabilityTheory.ContinuousProjectionDPP

/-- Removing the evaluation direction gives another positive contraction. -/
private theorem palm_contraction {n : ℕ} (hn : 0 < n) (s : ℝ) :
    (∀ i, MemLp (fun x => (palmFeature n i x : ℂ)) 2 volume) ∧
      (1 - windowGram n s).PosSemidef := by
  let a := fun i : Fin n => feature n i 0
  let c := bulkKernel n 0 0
  have hc : c ≠ 0 := (bulkKernel_origin_pos hn).ne'
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ((a i * a j / c : ℝ) : ℂ)
  have hP : Pᴴ = P := by
    funext i j
    change conj ((a j * a i / c : ℝ) : ℂ) = ((a i * a j / c : ℝ) : ℂ)
    rw [Complex.conj_ofReal, mul_comm (a j)]
  have hp : P * P = P := by
    funext i j
    have e : (∑ k, (a i * a k / c) * (a k * a j / c)) = a i * a j / c := by
      calc
        _ = (∑ k, a k * a k) * (a i * a j / (c * c)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by
          change c * (a i * a j / (c * c)) = _
          field_simp
    simpa only [Matrix.mul_apply, P, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_div] using congrArg Complex.ofReal e
  let ψ := fun (i : Fin n) (x : ℝ) => (feature n i x : ℂ)
  let J := 1 - P
  have hψ : (fun (i : Fin n) (x : ℝ) => (palmFeature n i x : ℂ)) = combineFeatures ψ J := by
    funext i x
    have e : (∑ k, (a k * a i / c) * feature n k x) = bulkKernel n x 0 / c * a i := by
      unfold bulkKernel
      rw [Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      change _ = feature n k x * a k / c * a i
      ring
    have he := congrArg Complex.ofReal e
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div] at he
    simp only [combineFeatures, J, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      ψ, P, Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_div]
    rw [he]
    simp [palmFeature, a, c, Matrix.one_apply, ite_mul]
  constructor
  · change ∀ i, MemLp ((fun (j : Fin n) (x : ℝ) => (palmFeature n j x : ℂ)) i) 2 volume
    rw [hψ]
    exact combineFeatures_memLp ψ (Ordinary.feature_memLp hn) J
  let Q := windowCompression volume ψ (Ioc 0 s)
  have hQ : (1 - Q).PosSemidef :=
    one_sub_windowCompression_posSemidef volume ψ (Ordinary.feature_memLp hn)
      (Ordinary.orthonormal_integrals hn) measurableSet_Ioc
  have hw : windowGram n s = Jᴴ * Q * J := by
    change windowCompression volume (fun (i : Fin n) (x : ℝ) => (palmFeature n i x : ℂ))
      (Ioc 0 s) = _
    rw [hψ]
    exact windowCompression_combineFeatures ψ (Ordinary.feature_memLp hn) J (Ioc 0 s)
  have e : 1 - windowGram n s = Pᴴ * P + Jᴴ * (1 - Q) * J := by
    rw [Matrix.mul_sub Jᴴ 1 Q, Matrix.mul_one, Matrix.sub_mul Jᴴ (Jᴴ * Q) J, hw, hP, hp]
    have hJ : Jᴴ * J = 1 - P := by
      unfold J
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP, Matrix.sub_mul 1 P (1 - P),
        Matrix.one_mul, Matrix.mul_sub P 1 P, Matrix.mul_one, hp, sub_self, sub_zero]
    rw [hJ]
    abel
  rw [e]
  exact (Matrix.posSemidef_conjTranspose_mul_self P).add (hQ.conjTranspose_mul_mul_same J)

theorem one_sub_windowGram_posSemidef {n : ℕ} (hn : 0 < n) (s : ℝ) :
    (1 - windowGram n s).PosSemidef :=
  (palm_contraction hn s).2

private theorem gram_mono {n : ℕ} (hn : 0 < n) {s t : ℝ} (hst : s ≤ t) :
    (windowGram n t - windowGram n s).PosSemidef := by
  let ψ := fun (i : Fin n) (x : ℝ) => (palmFeature n i x : ℂ)
  have hψ : ∀ i, MemLp (ψ i) 2 volume := (palm_contraction hn s).1
  have he : windowGram n t - windowGram n s =
      windowCompression volume ψ (Ioc 0 t \ Ioc 0 s) := by
    funext i j
    exact (setIntegral_sdiff measurableSet_Ioc (s := Ioc 0 t)
      (integrable_cross_of_memLp ψ hψ i j).integrableOn (Ioc_subset_Ioc_right hst)).symm
  rw [he]
  exact windowCompression_posSemidef volume ψ hψ _

theorem windowDet_antitone {n : ℕ} (hn : 0 < n) :
    Antitone (fun s => (1 - windowGram n s).det.re) := by
  intro s t hst
  have hs := one_sub_windowGram_posSemidef hn s
  have ht := one_sub_windowGram_posSemidef hn t
  have hm : (1 - windowGram n s - (1 - windowGram n t)).PosSemidef := by
    rw [sub_sub_sub_cancel_left]
    exact gram_mono hn hst
  have hle (i : Fin n) : ht.isHermitian.eigenvalues i ≤ hs.isHermitian.eigenvalues i :=
    ht.isHermitian.eigenvalues₀_le_of_sub_posSemidef hs.isHermitian hm _
  change (1 - windowGram n t).det.re ≤ (1 - windowGram n s).det.re
  rw [ht.isHermitian.det_eq_prod_eigenvalues, hs.isHermitian.det_eq_prod_eigenvalues]
  change (∏ i, (ht.isHermitian.eigenvalues i : ℂ)).re ≤
    (∏ i, (hs.isHermitian.eigenvalues i : ℂ)).re
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, Complex.ofReal_re, Complex.ofReal_re]
  exact Finset.prod_le_prod (fun i _ => ht.eigenvalues_nonneg i) (fun i _ => hle i)

end RiemannResearch.Analysis.GUEHermite.PalmGap

namespace RiemannResearch.Analysis.PrimeCountingWindow
open GUEHermite.PalmGap

theorem palmTwoGapVoid_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ palmTwoGapVoid 0 s := by
  have he : Tendsto (fun n => (1 - windowGram n s).det.re) atTop (𝓝 (palmTwoGapVoid 0 s)) :=
    (Complex.continuous_re.tendsto (palmTwoGapVoid 0 s : ℂ)).comp
      (windowDet_tendsto_hermite hs)
  apply ge_of_tendsto he
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (RCLike.nonneg_iff.mp (one_sub_windowGram_posSemidef hn s).det_nonneg).1

theorem palm_survival_antitone : AntitoneOn (palmTwoGapVoid 0) (Ici 0) := by
  intro s hs t ht hst
  exact le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp (windowDet_tendsto_hermite ht))
    ((Complex.continuous_re.tendsto _).comp (windowDet_tendsto_hermite hs))
    ((eventually_gt_atTop 0).mono fun n hn => windowDet_antitone hn hst)

end RiemannResearch.Analysis.PrimeCountingWindow
