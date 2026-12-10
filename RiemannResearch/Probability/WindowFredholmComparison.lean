import RiemannResearch.Probability.WindowOddsStatistics
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Transfer of finite Fredholm determinants from spectral displacement

The estimate is uniform in the rank. On bounded sets of the complex parameter,
bounded window traces and vanishing total displacement of the ordered spectra
suffice to transfer any given Fredholm determinant limit. In particular this
applies to a sine determinant if the reference dictionaries have that limit.
No convergence of eigenvectors or identification of infinite operators is asserted.
-/

noncomputable section
open Matrix RHLinalg Finset Filter
open scoped ComplexOrder BigOperators Topology
namespace RiemannResearch.WindowComparison

private theorem product_difference_bound {ι : Type*} (S : Finset ι) (f g : ι → ℂ)
    (L : ι → ℝ) (hL : ∀ i, 1 ≤ L i) (hf : ∀ i, ‖f i‖ ≤ L i) (hg : ∀ i, ‖g i‖ ≤ L i) :
    ‖(∏ i ∈ S, f i) - (∏ i ∈ S, g i)‖ ≤ (∑ i ∈ S, ‖f i - g i‖) * (∏ i ∈ S, L i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let P := ∏ j ∈ S, f j
    let Q := ∏ j ∈ S, g j
    let d := ∑ j ∈ S, ‖f j - g j‖
    let c := ∏ j ∈ S, L j
    have hc : 0 ≤ c := prod_nonneg fun j _ => zero_le_one.trans (hL j)
    have hq : ‖Q‖ ≤ c := (Finset.norm_prod_le S g).trans
      (prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hg j))
    rw [prod_insert hi, prod_insert hi, prod_insert hi, sum_insert hi]
    change ‖f i * P - g i * Q‖ ≤ (‖f i - g i‖ + d) * (L i * c)
    calc
      _ = ‖f i * (P - Q) + (f i - g i) * Q‖ := by congr 1; ring
      _ ≤ ‖f i‖ * ‖P - Q‖ + ‖f i - g i‖ * ‖Q‖ := by
        simpa only [norm_mul] using (norm_add_le (f i * (P - Q)) ((f i - g i) * Q))
      _ ≤ L i * (d * c) + ‖f i - g i‖ * c := add_le_add
        (mul_le_mul (hf i) ih (norm_nonneg _) (zero_le_one.trans (hL i)))
        (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
      _ ≤ _ := by nlinarith only
          [mul_nonneg (mul_nonneg (norm_nonneg (f i - g i)) (sub_nonneg.mpr (hL i))) hc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral perturbation bound for every complex Fredholm parameter. -/
theorem fredholm_difference_le {A B : Mat ι} (a : A.PosSemidef) (b : B.PosSemidef) (w : ℂ) :
    ‖(1 + w • B).det - (1 + w • A).det‖ ≤
      ‖w‖ * (∑ i, |b.isHermitian.eigenvalues i - a.isHermitian.eigenvalues i|) *
        Real.exp (‖w‖ * (rtrace A + rtrace B)) := by
  let p := a.isHermitian.eigenvalues
  let q := b.isHermitian.eigenvalues
  let f := fun i => 1 + w * (q i : ℂ)
  let g := fun i => 1 + w * (p i : ℂ)
  let L := fun i => Real.exp (‖w‖ * (p i + q i))
  have hl (i) : 1 ≤ L i := Real.one_le_exp_iff.mpr (mul_nonneg (norm_nonneg _)
    (add_nonneg (a.eigenvalues_nonneg i) (b.eigenvalues_nonneg i)))
  have bound (e t : ℝ) (hn : 0 ≤ e) (het : e ≤ t) :
      ‖1 + w * (e : ℂ)‖ ≤ Real.exp (‖w‖ * t) := calc
    _ ≤ 1 + ‖w‖ * e := by
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] using
        (norm_add_le (1 : ℂ) (w * (e : ℂ)))
    _ ≤ 1 + ‖w‖ * t := by linarith only [mul_le_mul_of_nonneg_left het (norm_nonneg w)]
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (‖w‖ * t)
  have hf (i) : ‖f i‖ ≤ L i := bound _ _ (b.eigenvalues_nonneg i)
    (le_add_of_nonneg_left (a.eigenvalues_nonneg i))
  have hg (i) : ‖g i‖ ≤ L i := bound _ _ (a.eigenvalues_nonneg i)
    (le_add_of_nonneg_right (b.eigenvalues_nonneg i))
  have hd (i) : ‖f i - g i‖ = ‖w‖ * |q i - p i| := by
    have he : f i - g i = w * ((q i - p i : ℝ) : ℂ) := by simp [f, g]; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [a.isHermitian.det_one_add_smul_eq_prod_complex, b.isHermitian.det_one_add_smul_eq_prod_complex]
  have h := product_difference_bound univ f g L hl hf hg
  simp_rw [hd] at h
  simpa only [f, g, L, p, q, ← Real.exp_sum, ← mul_sum, sum_add_distrib,
    rtrace_eq_sum_eigenvalues a.isHermitian, rtrace_eq_sum_eigenvalues b.isHermitian] using h

/-- For nested positive representatives the signed trace is the full spectral
displacement. Only the larger trace appears in the exponential factor. -/
theorem ordered_fredholm_difference_le {A B : Mat ι} (a : A.PosSemidef) (b : B.PosSemidef)
    (hAB : (B-A).PosSemidef) (w : ℂ) :
    ‖(1+w • A).det-(1+w • B).det‖ ≤
      ‖w‖ * rtrace (B-A) * Real.exp (‖w‖ * rtrace B) := by
  let p := a.isHermitian.eigenvalues
  let q := b.isHermitian.eigenvalues
  have hpq (i : ι) : p i ≤ q i := by
    simpa only [p,q,← RHLinalg.eigenvalues_eigEquiv,Equiv.apply_symm_apply] using
      a.isHermitian.eigenvalues₀_le_of_sub_posSemidef b.isHermitian hAB
        ((RHLinalg.eigEquiv (n := ι)).symm i)
  let f := fun i => 1+w*(p i : ℂ)
  let g := fun i => 1+w*(q i : ℂ)
  let L := fun i => Real.exp (‖w‖*q i)
  have hl (i) : 1 ≤ L i := Real.one_le_exp_iff.mpr (mul_nonneg (norm_nonneg _) (b.eigenvalues_nonneg _))
  have bound (v : ℝ) (hv : 0 ≤ v) (i : ι) (hi : v ≤ q i) : ‖1+w*(v:ℂ)‖ ≤ L i := calc
    _ ≤ 1+‖w‖*v := by
      simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv] using
        (norm_add_le (1:ℂ) (w*(v:ℂ)))
    _ ≤ 1+‖w‖*q i := by gcongr
    _ ≤ _ := by simpa [L,add_comm] using Real.add_one_le_exp (‖w‖*q i)
  have h := product_difference_bound univ f g L hl
    (fun i => bound _ (a.eigenvalues_nonneg i) i (hpq i))
    (fun i => bound _ (b.eigenvalues_nonneg i) i le_rfl)
  have hd (i) : ‖f i-g i‖ = ‖w‖*(q i-p i) := by
    rw [norm_sub_rev]
    have eq : g i-f i = w*((q i-p i : ℝ):ℂ) := by simp [f,g]; ring
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hpq i))]
  have ht : ∑ i, (q i-p i) = rtrace (B-A) := by
    rw [Finset.sum_sub_distrib,← rtrace_eq_sum_eigenvalues b.isHermitian,
      ← rtrace_eq_sum_eigenvalues a.isHermitian]
    simp [rtrace,Matrix.trace_sub]
  simp_rw [hd] at h
  rw [← Finset.mul_sum,ht] at h
  rw [a.isHermitian.det_one_add_smul_eq_prod_complex,b.isHermitian.det_one_add_smul_eq_prod_complex]
  simpa only [f,g,L,q,← Real.exp_sum,← Finset.mul_sum,rtrace_eq_sum_eigenvalues b.isHermitian] using h

/-- Sufficient subspace estimate for a nonzero Fredholm limit. The indexing of
the two spectra is the common descending ordering reindexed by `eigEquiv`. -/
theorem fredholm_tendsto_of_spectral_displacement {n : ℕ → ℕ}
    {A B : (m : ℕ) → Mat (Fin (n m))} (a : ∀ m, (A m).PosSemidef) (b : ∀ m, (B m).PosSemidef)
    {C : ℝ} (hC : ∀ m, rtrace (A m) + rtrace (B m) ≤ C)
    (hd : Tendsto (fun m =>
      ∑ i, |(b m).isHermitian.eigenvalues i - (a m).isHermitian.eigenvalues i|) atTop (𝓝 0)) (w D : ℂ) (hp : Tendsto (fun m => (1 + w • A m).det) atTop (𝓝 D)) :
    Tendsto (fun m => (1 + w • B m).det) atTop (𝓝 D) := by
  have hzero : Tendsto (fun m => (1 + w • B m).det - (1 + w • A m).det) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (by simpa using (hd.const_mul ‖w‖).mul_const (Real.exp (‖w‖ * C)))
    intro m
    exact (fredholm_difference_le (a m) (b m) w).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hC m) (norm_nonneg w)))
      (mul_nonneg (norm_nonneg w) (sum_nonneg fun i _ => abs_nonneg _)))
  simpa only [sub_add_cancel, zero_add] using hzero.add hp

/-- Relative window/complement comparison supplies the spectral-displacement
hypothesis whenever `(K-1) * Var` tends to zero. -/
theorem fredholm_tendsto_of_odds_variance {n : ℕ → ℕ} {A B : (m : ℕ) → Mat (Fin (n m))}
    (a : ∀ m, (A m).PosSemidef) (b : ∀ m, (B m).PosSemidef) {K : ℕ → ℝ}
    (hk : ∀ m, 1 ≤ K m)
    (he : ∀ m j, OddsBounds (K m) ((a m).isHermitian.eigenvalues₀ j)
      ((b m).isHermitian.eigenvalues₀ j))
    {C : ℝ} (hC : ∀ m, rtrace (A m) + rtrace (B m) ≤ C)
    (hd : Tendsto (fun m => (K m - 1) * windowVariance (A m)) atTop (𝓝 0))
    (w D : ℂ) (hp : Tendsto (fun m => (1 + w • A m).det) atTop (𝓝 D)) :
    Tendsto (fun m => (1 + w • B m).det) atTop (𝓝 D) :=
  fredholm_tendsto_of_spectral_displacement a b hC
    (squeeze_zero (fun _ => sum_nonneg fun _ _ => abs_nonneg _)
      (fun m => eigenvalue_displacement_sum (a m).isHermitian (b m).isHermitian (hk m) (he m)) hd)
    w D hp

end RiemannResearch.WindowComparison
