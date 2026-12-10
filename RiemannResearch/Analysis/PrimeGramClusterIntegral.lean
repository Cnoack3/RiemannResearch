import RiemannResearch.Analysis.PrimeGramOrderedSimplex
import RiemannResearch.Analysis.PrimeGramShape

/-! # Rescaling the anchored Vandermonde and its physical determinant -/
noncomputable section
open Matrix MeasureTheory Finset Set
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

def anchoredNodes {n : ℕ} (q : ℝ) (x : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons 0 (fun j ↦ q*x j)
def anchorWeight {n : ℕ} (x : Fin n → ℝ) := ((∏ j, x j)*(Matrix.vandermonde x).det)^2

private theorem vandermondeFactor_det {k : ℕ} (u : Fin k → ℝ) :
    vandermondeFactor u = (Matrix.vandermonde u).det := (Matrix.det_vandermonde _).symm

private theorem anchored_vandermonde {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.vandermonde (Fin.cons 0 x)).det = (∏ i,x i)*(Matrix.vandermonde x).det := by
  classical
  let A := Matrix.vandermonde (Fin.cons 0 x)
  have hrow (j : Fin n) : A 0 j.succ = 0 := by simp [A,Matrix.vandermonde_apply]
  have h00 : A 0 0 = 1 := by simp [A,Matrix.vandermonde_apply]
  have hm : A.submatrix Fin.succ Fin.succ = Matrix.diagonal x * Matrix.vandermonde x := by
    ext i j
    simp only [Matrix.submatrix_apply, A,Matrix.diagonal_mul,Matrix.vandermonde_apply,Fin.cons_succ,Fin.val_succ,pow_succ,mul_comm]
  have hj : (0 : Fin (n+1)).succAbove = Fin.succ := by funext i; simp
  change A.det = _
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp only [hrow,h00,hj,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,hm,
    Matrix.det_mul,Matrix.det_diagonal]

private theorem scaled_vandermonde {n : ℕ} (q : ℝ) (x : Fin n → ℝ) :
    (Matrix.vandermonde (fun i ↦ q*x i)).det =
      (Matrix.vandermonde x).det * ∏ j : Fin n,q^j.val := by
  have he : Matrix.vandermonde (fun i ↦ q*x i) =
      Matrix.vandermonde x * Matrix.diagonal (fun j : Fin n ↦ q^j.val) := by
    ext i j; simp [Matrix.vandermonde_apply,Matrix.mul_diagonal,mul_pow,mul_comm]
  rw [he,Matrix.det_mul,Matrix.det_diagonal]

private theorem power_degree (n : ℕ) (q : ℝ) :
    (q^n*(∏ j : Fin n,q^j.val))^2 = q^(n*(n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [show q^(n+1)*((∏ j : Fin n,q^j.val)*q^n) = q^(n+1)*(q^n*∏ j : Fin n,q^j.val) by ring,
      mul_pow,ih, ← pow_mul, ← pow_add]
    congr 1
    ring

theorem anchored_vandermonde_scaling {n : ℕ} (q : ℝ) (x : Fin n → ℝ) :
    (vandermondeFactor (anchoredNodes q x))^2 = q^(n*(n+1))*anchorWeight x := by
  rw [vandermondeFactor_det,anchoredNodes,anchored_vandermonde,scaled_vandermonde,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← power_degree n q]
  unfold anchorWeight
  ring

/-- The model integral on the physical simplex after substituting u_j = q x_j. -/
def anchoredClusterIntegral (n : ℕ) (T q : ℝ) :=
  q^n * ∫ x in orderChamber n,(primeGram T (anchoredNodes q x)).det.re ∂cubeVolume n

theorem cube_coordinates (n : ℕ) :
    ∀ᵐ x ∂cubeVolume n, ∀ i, x i ∈ Icc (0:ℝ) 1 := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  apply ae_all_iff.mpr
  intro i
  have he : Filter.Tendsto (fun x : Fin n → ℝ ↦ x i) (Filter.pi (fun _ ↦ ae μ)) (ae μ) :=
    (Filter.tendsto_pi.mp Filter.tendsto_id) i
  have hi := he.mono_left (Measure.ae_pi_le_pi (μ:=fun _ : Fin n ↦ μ))
  have hμ : ∀ᵐ t ∂μ,t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have H : ∀ᵐ x ∂cubeVolume n, x i ∈ Ioc (0:ℝ) 1 := hi hμ
  exact H.mono fun x hx ↦ ⟨hx.1.le,hx.2⟩

theorem anchorWeight_integrable (n : ℕ) : Integrable (anchorWeight (n:=n)) (cubeVolume n) := by
  by_contra h
  have he := integral_undef h
  change (∫ x : Fin n → ℝ,((∏ j,x j)*(Matrix.vandermonde x).det)^2 ∂cubeVolume n)=0 at he
  rw [anchored_vandermonde_cube] at he
  exact (mul_pos (by positivity) (hilbert_det_pos n (by norm_num : 0 < (3:ℝ)))).ne' he

/-- Joint continuity permits both integration over ordered nodes and integration in the width. -/
theorem continuous_anchored_primeGram (n : ℕ) (T : ℝ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (primeGram T (anchoredNodes p.1 p.2)).det.re) := by
  apply Complex.continuous_re.comp
  apply Continuous.matrix_det
  apply continuous_pi; intro i; apply continuous_pi; intro j
  have ha (j : Fin (n+1)) : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ anchoredNodes p.1 p.2 j) := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa [anchoredNodes] using (continuous_const : Continuous (fun _ : ℝ × (Fin n → ℝ) ↦ (0:ℝ)))
    · change Continuous (fun p : ℝ × (Fin n → ℝ) ↦ p.1 * p.2 j)
      fun_prop
  simp only [primeGram,Matrix.of_apply]
  unfold MontgomeryPrimeTrace.primeOnlyKernel MontgomeryPrimeTrace.centeredLogPhase
  fun_prop

theorem continuous_anchored_primeGram_at_width (n : ℕ) (T q : ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ (primeGram T (anchoredNodes q x)).det.re) := by
  have hs : Continuous (fun x : Fin n → ℝ ↦ (q, x)) := by fun_prop
  have H := (continuous_anchored_primeGram n T).comp hs
  simpa only [Function.comp_def] using H

theorem integrated_cluster_error (n : ℕ) {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) :
    let k := n+1
    let p := n+n*(n+1)
    let J := (hilbertMoment 3 n).det
    |anchoredClusterIntegral n T q - confluentCoefficient k*J*q^p| ≤
      phaseScale k*k.factorial*(k*(2/Real.log T)+2*Real.pi^2*k^2*q^2)*J*q^p := by
  dsimp only
  let k := n+1
  let m := n*(n+1)
  let C := confluentCoefficient k
  let E := phaseScale k*k.factorial*(k*(2/Real.log T)+2*Real.pi^2*k^2*q^2)
  let J := (hilbertMoment 3 n).det
  let μ := (cubeVolume n).restrict (orderChamber n)
  let f := fun x : Fin n → ℝ ↦ (primeGram T (anchoredNodes q x)).det.re
  have hE : 0 ≤ E := by
    have hl := Real.log_pos ht
    dsimp [E,phaseScale,squaredInverseFactorials]; positivity
  have hb : ∀ᵐ x ∂μ, |f x - C*q^m*anchorWeight x| ≤ E*q^m*anchorWeight x := by
    filter_upwards [(cube_coordinates n).filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    let u := fun i : ℕ ↦ if hi : i < k then anchoredNodes q x ⟨i,hi⟩ else 0
    have hu (i : ℕ) (hi : i < k) : u i ∈ Icc (0:ℝ) (0+q) := by
      simp only [u,dif_pos hi,zero_add]
      generalize (⟨i,hi⟩ : Fin (n+1)) = j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa [anchoredNodes] using hq
      · simp only [anchoredNodes,Fin.cons_succ]
        exact ⟨mul_nonneg hq (hx j).1,(mul_le_of_le_one_right hq (hx j).2)⟩
    have H := physical_cluster_diameter ht u 0 hq hu
    have he : (fun j : Fin k ↦ u j.val) = anchoredNodes q x := by funext j; simp [u,j.isLt]
    dsimp only at H
    rw [he,anchored_vandermonde_scaling] at H
    change |f x - C * (q ^ m * anchorWeight x)| ≤
      phaseScale k * (q ^ m * anchorWeight x) * k.factorial *
        (k * (2 / Real.log T) + 2 * Real.pi^2 * k^2 * q^2) at H
    rw [mul_assoc C]
    exact H.trans_eq (by dsimp only [E]; ac_rfl)
  have hm : Integrable (anchorWeight (n:=n)) μ := (anchorWeight_integrable n).restrict
  have hj : (∫ x,anchorWeight x ∂μ)=J := all_rank_anchored_simplex n
  have hmeas : Continuous f := continuous_anchored_primeGram_at_width n T q
  have hpred := hm.const_mul (C*q^m)
  have hbound := hm.const_mul (E*q^m)
  have hdiff : Integrable (fun x ↦ f x-C*q^m*anchorWeight x) μ :=
    hbound.mono' (hmeas.aestronglyMeasurable.sub hpred.aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs] using hb)
  have hfi : Integrable f μ := by
    have H : Integrable (fun x ↦ (f x-C*q^m*anchorWeight x)+C*q^m*anchorWeight x) μ := hdiff.add hpred
    simpa only [sub_add_cancel] using H
  have H : |(∫ x,f x ∂μ)-C*q^m*J| ≤ E*q^m*J := by
    rw [← hj,← integral_const_mul,← integral_const_mul,← integral_sub hfi hpred]
    exact (abs_integral_le_integral_abs).trans (integral_mono_ae hdiff.abs hbound hb)
  have H' := mul_le_mul_of_nonneg_left H (pow_nonneg hq n)
  change |q^n*(∫ x,f x ∂μ)-C*J*q^(n+m)| ≤ E*J*q^(n+m)
  rw [pow_add,show C*J*(q^n*q^m)=q^n*(C*q^m*J) by ring,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hq _)]
  exact H'.trans_eq (by ring)

end RiemannResearch.Analysis.PrimeGramCurvature
