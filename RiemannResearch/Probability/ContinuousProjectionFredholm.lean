import RiemannResearch.Probability.ContinuousProjectionGenerating
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The finite continuous projection law and its determinant-integral series

Source: the owner-requested DPP/Fredholm research program. This module proves
the representation step by finite multilinearity and product integration.
It neither assumes correlations nor takes a Fredholm representation as input.

First the order-k kernel determinant integral is expressed as the sum of
principal minors indexed by all maps Fin k → Fin n. Noninjective maps vanish;
each k-element image occurs k! times. The resulting coefficients are exactly
those of det(1+XQ). The existing actual-law generating determinant then gives
the count PGF representation.

No infinite-rank process or arithmetic kernel limit is supplied here.
-/

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Classical

namespace ProbabilityTheory.ContinuousProjectionDPP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {n : ℕ}

def featureCrossGram (μ : Measure X) (ψ : Fin n → X → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∫ t, conj (ψ i t) * ψ j t ∂μ

private theorem kernel_tupleDet_rows (ψ : Fin n → X → ℂ) (k : ℕ)
    (x : Fin k → X) :
    (Matrix.of (fun i j => kernel ψ (x i) (x j))).det =
      ∑ f : Fin k → Fin n, (∏ i, ψ (f i) (x i)) *
        (Matrix.of (fun i j => star (ψ (f i) (x j)))).det := by
  let g : Fin k → Fin n → (Fin k → ℂ) :=
    fun i l j => ψ l (x i) * star (ψ l (x j))
  have h := (Matrix.detRowAlternating (n := Fin k) (R := ℂ)).toMultilinearMap.map_sum g
  change (Matrix.of (fun i => ∑ l, g i l)).det =
    ∑ f : Fin k → Fin n, (Matrix.of (fun i => g i (f i))).det at h
  have hrows : Matrix.of (fun i : Fin k => ∑ l, g i l) =
      Matrix.of (fun i j => kernel ψ (x i) (x j)) := by
    funext i j
    simp only [Finset.sum_apply, g, kernel, Matrix.of_apply]
  rw [hrows] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro f hf
  exact Matrix.det_mul_column (fun i => ψ (f i) (x i))
    (Matrix.of (fun i j => star (ψ (f i) (x j))))

private theorem kernel_tupleDet_expansion (ψ : Fin n → X → ℂ) (k : ℕ)
    (x : Fin k → X) :
    (Matrix.of (fun i j => kernel ψ (x i) (x j))).det =
      ∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k),
        (((Equiv.Perm.sign σ : ℤ) : ℂ)) *
          ∏ i, conj (ψ (f (σ i)) (x i)) * ψ (f i) (x i) := by
  rw [kernel_tupleDet_rows]
  simp only [Matrix.det_apply', Finset.mul_sum, Matrix.of_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Finset.prod_mul_distrib]
  ring

/-- Direct product integration, valid for every order, including k > n. -/
theorem integral_kernel_tupleDet_eq_sum_submatrix (ψ : Fin n → X → ℂ)
    (hc : ∀ i j, Integrable (fun t => conj (ψ i t) * ψ j t) μ) (k : ℕ) :
    (∫ x : Fin k → X, (Matrix.of (fun i j => kernel ψ (x i) (x j))).det
      ∂(Measure.pi fun _ : Fin k => μ)) =
      ∑ f : Fin k → Fin n, ((featureCrossGram μ ψ).submatrix f f).det := by
  have hint (f : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
      Integrable (fun x : Fin k → X =>
        (((Equiv.Perm.sign σ : ℤ) : ℂ)) *
          ∏ i, conj (ψ (f (σ i)) (x i)) * ψ (f i) (x i))
        (Measure.pi fun _ : Fin k => μ) :=
    (Integrable.fintype_prod (fun i => hc (f (σ i)) (f i))).const_mul _
  have hprod (f : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
      (∫ x : Fin k → X, ∏ i, conj (ψ (f (σ i)) (x i)) * ψ (f i) (x i)
        ∂(Measure.pi fun _ : Fin k => μ)) =
        ∏ i, featureCrossGram μ ψ (f (σ i)) (f i) :=
    integral_fintype_prod_eq_prod (fun i t => conj (ψ (f (σ i)) t) * ψ (f i) t)
  simp_rw [kernel_tupleDet_expansion]
  rw [integral_finsetSum Finset.univ (fun f _ =>
    integrable_finsetSum _ (fun σ _ => hint f σ))]
  simp_rw [integral_finsetSum Finset.univ (fun σ _ => hint _ σ), integral_const_mul,
    hprod, Matrix.det_apply', Matrix.submatrix_apply]

private def minorRange {n k : ℕ} (f : Fin k → Fin n) : Finset (Fin n) :=
  Finset.univ.image f

private abbrev minorRangeFiber {n k : ℕ} (s : Finset (Fin n)) :=
  {f : Fin k → Fin n // minorRange f = s}

private def minorRangeFiberEquiv {n k : ℕ} (s : Finset (Fin n))
    (hs : s.card = k) : minorRangeFiber (k := k) s ≃ (Fin k ≃ s) where
  toFun f := by
    let g : Fin k → s := fun i => ⟨f.val i, by
      exact (congrArg (fun t : Finset (Fin n) => f.val i ∈ t) f.property).mp
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
    have hg : Function.Surjective g := by
      intro j
      have hj : j.val ∈ minorRange f.val :=
        (congrArg (fun t : Finset (Fin n) => j.val ∈ t) f.property).mpr j.property
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
      refine ⟨i, ?_⟩
      exact Subtype.ext he
    exact Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hg, by simp [hs]⟩)
  invFun e := ⟨fun i => (e i).val, by
    ext j
    simp only [minorRange, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      exact ⟨i, congrArg Subtype.val hi⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    rfl
  right_inv e := by
    ext i
    rfl

private theorem minorRangeFiber_card {n k : ℕ} (s : Finset (Fin n))
    (hs : s.card = k) : Fintype.card (minorRangeFiber (k := k) s) = k.factorial := by
  let e : Fin k ≃ s := Fintype.equivOfCardEq (by simp [hs])
  calc
    _ = Fintype.card (Fin k ≃ s) := Fintype.card_congr (minorRangeFiberEquiv s hs)
    _ = _ := by simpa using Fintype.card_equiv e

private theorem minorRangeFiber_det {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset (Fin n)) (hs : s.card = k) (f : minorRangeFiber (k := k) s) :
    (A.submatrix f.val f.val).det =
      (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
  let e : Fin k ≃ s := minorRangeFiberEquiv s hs f
  have he : (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).submatrix e e =
      A.submatrix f.val f.val := by
    ext i j
    rfl
  rw [← he]
  exact Matrix.det_submatrix_equiv_self e _

private theorem minorRangeFiber_det_zero {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset (Fin n)) (hs : s.card ≠ k) (f : minorRangeFiber (k := k) s) :
    (A.submatrix f.val f.val).det = 0 := by
  have hni : ¬Function.Injective f.val := by
    intro hf
    apply hs
    calc
      s.card = (Finset.univ.image f.val).card := congrArg Finset.card f.property.symm
      _ = (Finset.univ : Finset (Fin k)).card := Finset.card_image_of_injective _ hf
      _ = k := Fintype.card_fin k
  simp only [Function.Injective, not_forall, _root_.not_imp] at hni
  obtain ⟨i, j, he, hne⟩ := hni
  apply Matrix.det_zero_of_row_eq hne
  funext l
  change A (f.val i) (f.val l) = A (f.val j) (f.val l)
  rw [he]

/-- Every k-element principal minor occurs once per permutation of its labels. -/
theorem sum_submatrix_det_eq_factorial_sum_minors {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (∑ f : Fin k → Fin n, (A.submatrix f f).det) =
      (k.factorial : ℂ) *
        ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
  have hsets : Finset.powersetCard k (Finset.univ : Finset (Fin n)) =
      (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = k) := by
    ext s
    simp [Finset.mem_powersetCard]
  calc
    _ = ∑ s : Finset (Fin n), ∑ f : minorRangeFiber (k := k) s,
        (A.submatrix f.val f.val).det :=
      (Fintype.sum_fiberwise (minorRange (n := n) (k := k))
        (fun f => (A.submatrix f f).det)).symm
    _ = ∑ s : Finset (Fin n), if s.card = k then (k.factorial : ℂ) *
        (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det else 0 := by
      apply Finset.sum_congr rfl
      intro s hmem
      by_cases hs : s.card = k
      · rw [if_pos hs]
        simp_rw [minorRangeFiber_det A s hs]
        rw [Finset.sum_const, Finset.card_univ, minorRangeFiber_card s hs, nsmul_eq_mul]
      · rw [if_neg hs]
        exact Finset.sum_eq_zero (fun f _ => minorRangeFiber_det_zero A s hs f)
    _ = _ := by
      rw [hsets, Finset.sum_filter, Finset.mul_sum]
      simp only [mul_ite, mul_zero]

def compressionPolynomial {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) : Polynomial ℂ :=
  (1 + (Polynomial.X : Polynomial ℂ) • Q.map Polynomial.C).det

/-- The exact order-k coefficient of the finite compression determinant. -/
theorem kernel_tupleDet_coefficient (ψ : Fin n → X → ℂ)
    (hc : ∀ i j, Integrable (fun t => conj (ψ i t) * ψ j t) μ) (k : ℕ) :
    (∫ x : Fin k → X, (Matrix.of (fun i j => kernel ψ (x i) (x j))).det
      ∂(Measure.pi fun _ : Fin k => μ)) / (k.factorial : ℂ) =
      (compressionPolynomial (featureCrossGram μ ψ)).coeff k := by
  rw [integral_kernel_tupleDet_eq_sum_submatrix ψ hc k,
    sum_submatrix_det_eq_factorial_sum_minors,
    compressionPolynomial, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast k.factorial_ne_zero)

def finiteKernelFredholmSeries (μ : Measure X) (ψ : Fin n → X → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k *
    ((∫ x : Fin k → X, (Matrix.of (fun i j => kernel ψ (x i) (x j))).det
      ∂(Measure.pi fun _ : Fin k => μ)) / (k.factorial : ℂ))

private theorem compressionPolynomial_eval {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (compressionPolynomial Q).eval z = (1 + z • Q).det := by
  change (Polynomial.evalRingHom z) ((1 + (Polynomial.X : Polynomial ℂ) • Q.map Polynomial.C).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp only [Polynomial.eval_one, Polynomial.eval_zero] <;> ring

/-- The determinant-integral series is a finite compression determinant. -/
theorem finiteKernelFredholmSeries_eq_det (ψ : Fin n → X → ℂ)
    (hc : ∀ i j, Integrable (fun t => conj (ψ i t) * ψ j t) μ) (z : ℂ) :
    finiteKernelFredholmSeries μ ψ z = (1 + z • featureCrossGram μ ψ).det := by
  let p := compressionPolynomial (featureCrossGram μ ψ)
  unfold finiteKernelFredholmSeries
  simp_rw [kernel_tupleDet_coefficient ψ hc]
  change (∑' k : ℕ, z ^ k * p.coeff k) = _
  rw [tsum_eq_sum (s := p.support) (fun k hk => by
    have hzero : p.coeff k = 0 := by simpa using hk
    rw [hzero, mul_zero])]
  calc
    _ = p.eval z := by
      simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, mul_comm]
    _ = _ := compressionPolynomial_eval _ z

/-- No correlation or Fredholm-representation premise: this is the actual law. -/
theorem windowCount_generating_fredholm (ψ : Fin n → X → ℂ)
    (hψ : ∀ i, MemLp (ψ i) 2 μ)
    (ho : ∀ i j, (∫ t, conj (ψ i t) * ψ j t ∂μ) = if i = j then 1 else 0)
    {I : Set X} (hI : MeasurableSet I) (z : ℂ) :
    (∫ x, z ^ windowCount I x ∂law μ ψ) =
      finiteKernelFredholmSeries (μ.restrict I) ψ (z - 1) := by
  rw [finiteKernelFredholmSeries_eq_det ψ
    (fun i j => (integrable_cross_of_memLp ψ hψ i j).integrableOn)]
  exact windowCount_generating_det ψ hψ ho hI z

end ProbabilityTheory.ContinuousProjectionDPP
