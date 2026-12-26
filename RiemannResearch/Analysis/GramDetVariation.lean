import Lean.Util.CollectAxioms
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Noncommuting perturbations of gap determinants. Source: user-provided
cofactor argument, 26 December 2026. The real parameter permits complex
Hermitian matrices. No invertibility or spectral separation is required.
-/

open Matrix Finset Unitary
open scoped ComplexOrder

namespace RiemannResearch.Analysis.GramDetVariation
noncomputable section

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

omit [Fintype n] [DecidableEq n] in
private theorem moves_another (σ : Equiv.Perm n) (h : σ ≠ 1) (i : n) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! hn
  apply h
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (hn (σ i) hi))
  exact hn j hj

/-- Real directional derivative at a diagonal base, with arbitrary direction. -/
theorem diagonal_variation (a : n → 𝕜) (V : Matrix n n 𝕜) :
    HasDerivAt (fun u : ℝ => (diagonal a - u • V).det)
      (-(∑ i, (∏ j ∈ univ.erase i, a j) * V i i)) 0 := by
  classical
  let f (σ : Equiv.Perm n) (i : n) (u : ℝ) := (diagonal a - u • V) (σ i) i
  have hf (σ : Equiv.Perm n) (i : n) : HasDerivAt (f σ i) (-V (σ i) i) 0 := by
    simpa [f] using (((hasDerivAt_id' (0 : ℝ)).smul_const (V (σ i) i)).const_sub
      (diagonal a (σ i) i))
  let d (σ : Equiv.Perm n) :=
    ∑ i, (∏ j ∈ univ.erase i, f σ j 0) • (-V (σ i) i)
  have hp (σ : Equiv.Perm n) :
      HasDerivAt (fun u => ∏ i, f σ i u) (d σ) 0 :=
    HasDerivAt.fun_finsetProd (f := f σ) (f' := fun i => -V (σ i) i)
      (fun i _ => hf σ i)
  have hs := HasDerivAt.fun_sum (u := univ) (fun σ _ =>
    (hp σ).const_mul ((Equiv.Perm.sign σ : ℤ) : 𝕜))
  rw [sum_eq_single (1 : Equiv.Perm n)] at hs
  · simpa only [Matrix.det_apply', d, f, zero_smul, sub_zero, Equiv.Perm.one_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul, mul_neg, sum_neg_distrib,
      map_one, Units.val_one, Int.cast_one, one_mul] using hs
  · intro σ _ hσ
    suffices d σ = 0 by simp [this]
    apply sum_eq_zero
    intro i _
    obtain ⟨j,hj,hj'⟩ := moves_another σ hσ i
    rw [prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩) (by simp [f, hj']), zero_smul]
  · simp

variable {K V : Matrix n n 𝕜}

/-- The diagonal of the perturbation in the orthonormal eigenbasis of K. -/
def marks (h : K.IsHermitian) (V : Matrix n n 𝕜) (i : n) : 𝕜 :=
  (conjStarAlgAut 𝕜 _ (star h.eigenvectorUnitary) V) i i

theorem det_conj (U : Matrix.unitaryGroup n 𝕜) (B : Matrix n n 𝕜) :
    (conjStarAlgAut 𝕜 _ U B).det = B.det := by
  rw [conjStarAlgAut_apply, det_mul, det_mul, mul_comm _ B.det, mul_assoc,
    ← det_mul, ← coe_star, coe_mul_star_self, det_one, mul_one]

/-- Signed cofactor derivative at every Hermitian base. -/
theorem hermitian_variation (h : K.IsHermitian) (V : Matrix n n 𝕜) :
    HasDerivAt (fun u : ℝ => (1 - K - u • V).det)
      (-(∑ i, (∏ j ∈ univ.erase i, (1 - (h.eigenvalues j : 𝕜))) * marks h V i)) 0 := by
  let U := star h.eigenvectorUnitary
  have eq (u : ℝ) : (1 - K - u • V).det =
      (diagonal (fun i => 1 - (h.eigenvalues i : 𝕜)) -
        u • conjStarAlgAut 𝕜 _ U V).det := by
    rw [← det_conj U, map_sub, map_sub, map_one, h.conjStarAlgAut_star_eigenvectorUnitary]
    congr 1
    rw [show (1 : Matrix n n 𝕜) - diagonal (RCLike.ofReal ∘ h.eigenvalues) =
        diagonal (fun i => 1 - (h.eigenvalues i : 𝕜)) by
      ext i j
      by_cases hij : i = j <;> simp [hij]]
    simp only [conjStarAlgAut_apply, mul_smul_comm, smul_mul_assoc]
  simp_rw [eq]
  exact diagonal_variation _ _

/-- Trace norm of a Hermitian matrix in spectral coordinates. -/
def traceSize (hv : V.IsHermitian) : ℝ := ∑ i, |hv.eigenvalues i|

theorem unitary_diagonal (U : Matrix.unitaryGroup n 𝕜) (a : n → ℝ) (i : n) :
    (conjStarAlgAut 𝕜 _ U (diagonal (RCLike.ofReal ∘ a))) i i =
      ∑ j, (‖U.val i j‖ ^ 2 : ℝ) • (a j : 𝕜) := by
  rw [conjStarAlgAut_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply, mul_right_comm,
    show star (U.val i j) = starRingEnd 𝕜 (U.val i j) from rfl, RCLike.mul_conj,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, RCLike.ofReal_pow]

theorem sum_marks_le (h : K.IsHermitian) (hv : V.IsHermitian) :
    ∑ i, ‖marks h V i‖ ≤ traceSize hv := by
  let U := star h.eigenvectorUnitary * hv.eigenvectorUnitary
  have he (i : n) : marks h V i =
      ∑ j, (‖U.val i j‖ ^ 2 : ℝ) • (hv.eigenvalues j : 𝕜) := by
    rw [← unitary_diagonal]
    unfold marks U
    rw [conjStarAlgAut_mul_apply, ← hv.spectral_theorem]
  have col (j : n) : ∑ i, ‖U.val i j‖ ^ 2 = 1 := by
    have heq := congrArg (fun B : Matrix n n 𝕜 => B j j) (coe_star_mul_self U)
    have hh (z : 𝕜) : star z * z = (‖z‖ : 𝕜) ^ 2 := RCLike.conj_mul z
    apply RCLike.ofReal_injective (K := 𝕜)
    simpa only [Matrix.mul_apply, Matrix.star_apply, hh,
      RCLike.ofReal_pow, RCLike.ofReal_sum, Matrix.one_apply_eq,
      RCLike.ofReal_one] using heq
  calc
    _ ≤ ∑ i, ∑ j, ‖U.val i j‖ ^ 2 * |hv.eigenvalues j| := by
      apply sum_le_sum
      intro i _
      rw [he]
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro j _
      rw [norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖U.val i j‖)]
    _ = _ := by rw [sum_comm]; simp [← sum_mul, col, traceSize]

theorem eigen_le_one (h : K.IsHermitian) (hc : (1 - K).PosSemidef) (i : n) :
    h.eigenvalues i ≤ 1 := by
  have h' : (conjStarAlgAut 𝕜 _ (star h.eigenvectorUnitary) (1 - K)).PosSemidef := by
    rw [conjStarAlgAut_star_apply]
    exact hc.conjTranspose_mul_mul_same _
  rw [map_sub, map_one, h.conjStarAlgAut_star_eigenvectorUnitary] at h'
  have hi := h'.diag_nonneg (i := i)
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
    Function.comp_apply, sub_nonneg, ← RCLike.ofReal_one, RCLike.ofReal_le_ofReal] at hi
  exact hi

theorem variation_bound (h : K.PosSemidef) (hc : (1 - K).PosSemidef)
    (hv : V.IsHermitian) :
    ‖deriv (fun u : ℝ => (1 - K - u • V).det) 0‖ ≤ traceSize hv := by
  rw [(hermitian_variation h.1 V).deriv, norm_neg]
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_marks_le h.1 hv))
  apply sum_le_sum
  intro i _
  rw [norm_mul, norm_prod]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro j _
  rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
    abs_of_nonneg (sub_nonneg.mpr (eigen_le_one h.1 hc j))]
  exact sub_le_self _ (h.eigenvalues_nonneg j)

variable {A B : Matrix n n 𝕜}

/-- Dimension-independent trace norm stability between positive contractions. -/
theorem det_stability (ha : A.PosSemidef) (ha' : (1 - A).PosSemidef)
    (hb : B.PosSemidef) (hb' : (1 - B).PosSemidef) :
    ‖(1 - B).det - (1 - A).det‖ ≤ traceSize (hb.1.sub ha.1) := by
  let V := B - A
  let F := fun u : ℝ => (1 - A - u • V).det
  have seg (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ F x ∧ ‖deriv F x‖ ≤ traceSize (hb.1.sub ha.1) := by
    let K := A + x • V
    have hk : K.PosSemidef := by
      rw [show K = (1 - x) • A + x • B by
        unfold K V
        rw [smul_sub, sub_smul, one_smul]
        abel]
      exact (ha.smul (sub_nonneg.mpr hx.2)).add (hb.smul hx.1)
    have hc : (1 - K).PosSemidef := by
      rw [show 1 - K = (1 - x) • (1 - A) + x • (1 - B) by
        unfold K V
        simp only [sub_smul, one_smul, smul_sub]
        abel]
      exact (ha'.smul (sub_nonneg.mpr hx.2)).add (hb'.smul hx.1)
    let G := fun u : ℝ => (1 - K - u • V).det
    have hd : DifferentiableAt ℝ G 0 := (hermitian_variation hk.1 V).differentiableAt
    have hd' : HasDerivAt F (deriv G 0) x := by
      rw [show F = fun u => G (u - x) by
        funext u
        unfold F G K
        rw [sub_smul]
        congr 1
        abel]
      exact HasDerivAt.comp_sub_const x x (by rw [sub_self]; exact hd.hasDerivAt)
    exact ⟨hd'.differentiableAt, by rw [hd'.deriv]; exact variation_bound hk hc (hb.1.sub ha.1)⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F) (f' := deriv F)
    (C := traceSize (hb.1.sub ha.1))
    (fun x hx => (seg x hx).1.hasDerivAt.hasDerivWithinAt)
    (fun x hx => (seg x ⟨hx.1, hx.2.le⟩).2)
  simpa [F, V, show (1 : Matrix n n 𝕜) - A - (B - A) = 1 - B by abel] using h

omit [Fintype n] in
private theorem marked_estimate (s : Finset n) (a v : n → ℝ) {M t : ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hv : ∀ i, v i ≤ M) (hm : 0 ≤ M) (ht : t ≤ M) :
    (∏ j ∈ s, (1 - a j)) * t +
      ∑ i ∈ s, (∏ j ∈ s.erase i, (1 - a j)) * (a i * v i) ≤ M := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | @insert i s hi ih =>
    have hz : 0 ≤ ∏ j ∈ s, (1 - a j) := prod_nonneg fun j _ => sub_nonneg.mpr (ha j).2
    have h1 : (∏ j ∈ s, (1 - a j)) ≤ 1 :=
      prod_le_one (fun j _ => sub_nonneg.mpr (ha j).2) (fun j _ => sub_le_self _ (ha j).1)
    have hv' : (∏ j ∈ s, (1 - a j)) * v i ≤ M :=
      (mul_le_mul_of_nonneg_left (hv i) hz).trans (mul_le_of_le_one_left hm h1)
    have he (j : n) (hj : j ∈ s) :
        (∏ k ∈ (insert i s).erase j, (1 - a k)) * (a j * v j) =
          (1 - a i) * ((∏ k ∈ s.erase j, (1 - a k)) * (a j * v j)) := by
      rw [erase_insert_of_ne (show i ≠ j by rintro rfl; contradiction),
        prod_insert (fun h => hi (mem_of_mem_erase h)), mul_assoc]
    rw [prod_insert hi, sum_insert hi, erase_insert hi, sum_congr rfl he, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (ha i).2),
      mul_le_mul_of_nonneg_left hv' (ha i).1]

/-- One-sided bound retaining the signs of the trace and of every mark. -/
theorem signed_upper {K V : Matrix n n ℝ} (hk : K.PosSemidef) (hc : (1 - K).PosSemidef)
    {M : ℝ} (hm : 0 ≤ M) (ht : V.trace ≤ M) (hv : ∀ i, marks hk.1 V i ≤ M) :
    -deriv (fun u : ℝ => (1 - K - u • V).det) 0 ≤ M := by
  let a := hk.1.eigenvalues
  let v := marks hk.1 V
  have htr : ∑ i, v i = V.trace := by
    change (conjStarAlgAut ℝ _ (star hk.1.eigenvectorUnitary) V).trace = _
    rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]
  rw [(hermitian_variation hk.1 V).deriv, neg_neg]
  change ∑ i, (∏ j ∈ univ.erase i, (1 - a j)) * v i ≤ M
  refine le_trans (le_of_eq ?_) (marked_estimate univ a v
    (fun i => ⟨hk.eigenvalues_nonneg i, eigen_le_one hk.1 hc i⟩) hv hm ht)
  rw [← htr, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_prod_erase univ (fun j => 1 - a j) (mem_univ i)]
  ring

end
end RiemannResearch.Analysis.GramDetVariation

run_cmd do
  for decl in [
      ``RiemannResearch.Analysis.GramDetVariation.diagonal_variation,
      ``RiemannResearch.Analysis.GramDetVariation.marks,
      ``RiemannResearch.Analysis.GramDetVariation.det_conj,
      ``RiemannResearch.Analysis.GramDetVariation.hermitian_variation,
      ``RiemannResearch.Analysis.GramDetVariation.traceSize,
      ``RiemannResearch.Analysis.GramDetVariation.unitary_diagonal,
      ``RiemannResearch.Analysis.GramDetVariation.sum_marks_le,
      ``RiemannResearch.Analysis.GramDetVariation.eigen_le_one,
      ``RiemannResearch.Analysis.GramDetVariation.variation_bound,
      ``RiemannResearch.Analysis.GramDetVariation.det_stability,
      ``RiemannResearch.Analysis.GramDetVariation.signed_upper] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
