import RiemannResearch.Analysis.HilbertNuclearComparison
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Positive operators under weak convergence and convergence of mass

The columns can vary in rank and dimension. Finite compression controls the
retained block by finitely many matrix entries. The discarded blocks are
estimated in the nuclear norm on the original Hilbert space.
Source for the criterion: B. Simon, *Trace Ideals and Their Applications*,
and Soshnikov, *Determinantal random point fields*, proof of Theorem 5.
-/
noncomputable section
open Filter
open scoped ENNReal Topology BigOperators
namespace RiemannResearch.Analysis.HilbertNuclear
open SquareSummableSynthesis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem projection_rankOne (V W : Submodule ℂ H)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (a b : H) :
    V.starProjection * rankOne a b * W.starProjection =
      rankOne (V.starProjection a) (W.starProjection b) := by
  ext x
  change V.starProjection (inner ℂ b (W.starProjection x) • a) =
    inner ℂ (W.starProjection b) x • V.starProjection a
  rw [map_smul, W.inner_starProjection_left_eq_right]

omit [CompleteSpace H] in
private theorem projection_sum {ι : Type*} (V W : Submodule ℂ H)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (a b : ι → H)
    {B : H →L[ℂ] H} (h : HasSum (fun i => rankOne (a i) (b i)) B) :
    HasSum (fun i => rankOne (V.starProjection (a i)) (W.starProjection (b i)))
      (V.starProjection * B * W.starProjection) := by
  simpa only [projection_rankOne] using (h.mul_left V.starProjection).mul_right W.starProjection

omit [CompleteSpace H] in
private theorem head_mass {ι : Type*} (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (u : ι → H) {B : H →L[ℂ] H} (h : HasSum (fun i => rankOne (u i) (u i)) B) :
    HasSum (fun i => ‖V.starProjection (u i)‖ ^ 2) (finiteTrace V B).re := by
  have h' := projected_inner_hasSum V h
  have he (i : ι) : (inner ℂ (V.orthogonalProjectionOnto (u i))
      (V.orthogonalProjectionOnto (u i))).re = ‖V.starProjection (u i)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (V.orthogonalProjectionOnto (u i))).symm
  simpa only [he] using h'

omit [CompleteSpace H] in
private theorem tail_mass {ι : Type*} (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (u : ι → H) {B : H →L[ℂ] H} {m : ℝ}
    (hu : HasSum (fun i => ‖u i‖ ^ 2) m) (h : HasSum (fun i => rankOne (u i) (u i)) B) :
    HasSum (fun i => ‖Vᗮ.starProjection (u i)‖ ^ 2) (m - (finiteTrace V B).re) := by
  have he (i : ι) : ‖Vᗮ.starProjection (u i)‖ ^ 2 = ‖u i‖ ^ 2 - ‖V.starProjection (u i)‖ ^ 2 := by
    linarith only [Submodule.norm_sq_eq_add_norm_sq_starProjection (u i) V]
  simpa only [he] using hu.sub (head_mass V u h)

omit [CompleteSpace H] in
/-- The squared trace norm of the off-diagonal block is bounded by the
product of the two diagonal masses, with no rank factor. -/
theorem traceNorm_offDiagonal_le {ι : Type*} [Countable ι]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (u : ι → H)
    {B : H →L[ℂ] H} {m : ℝ} (hu : HasSum (fun i => ‖u i‖ ^ 2) m)
    (h : HasSum (fun i => rankOne (u i) (u i)) B) :
    traceNorm (V.starProjection * B * Vᗮ.starProjection) ≤
      ENNReal.ofReal (Real.sqrt ((finiteTrace V B).re * (m - (finiteTrace V B).re))) := by
  have h1 := head_mass V u h
  have h2 := tail_mass V u hu h
  simpa only [h1.tsum_eq, h2.tsum_eq] using
    traceNorm_cross_le _ _ h1.summable h2.summable (projection_sum V Vᗮ u u h)

private theorem discard_identity {E : Type*} [Ring E] (P B : E) :
    B - P*B*P = (P*B*(1-P) + (1-P)*B*P) + (1-P)*B*(1-P) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  abel

omit [CompleteSpace H] in
private theorem traceNorm_blocks_le (D₁ D₂ D₃ : H →L[ℂ] H) (p t : ℝ) (ht : 0 ≤ t)
    (h₁ : traceNorm D₁ ≤ ENNReal.ofReal (Real.sqrt (p*t)))
    (h₂ : traceNorm D₂ ≤ ENNReal.ofReal (Real.sqrt (p*t)))
    (h₃ : traceNorm D₃ = ENNReal.ofReal t) :
    traceNorm ((D₁ + D₂) + D₃) ≤ ENNReal.ofReal (2 * Real.sqrt (p*t) + t) := by
  calc
    _ ≤ (traceNorm D₁ + traceNorm D₂) + traceNorm D₃ :=
      (traceNorm_add_le (D₁ + D₂) D₃).trans (add_le_add (traceNorm_add_le D₁ D₂) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add h₁ h₂) h₃.le).trans_eq (by
      rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht, two_mul])

omit [CompleteSpace H] in
private theorem discard_decompose (V : Submodule ℂ H) [FiniteDimensional ℂ V] (B : H →L[ℂ] H) :
    let P := V.starProjection
    let Q := Vᗮ.starProjection
    B - P*B*P = (P*B*Q + Q*B*P) + Q*B*Q := by
  let P := V.starProjection
  let Q := Vᗮ.starProjection
  have hp : (1 : H →L[ℂ] H) - P = Q :=
    ContinuousLinearMap.ext (fun x => (Submodule.starProjection_orthogonal_val (K := V) x).symm)
  exact (discard_identity P B).trans (congrArg (fun q => P*B*q + q*B*P + q*B*q) hp)

omit [CompleteSpace H] in
private theorem traceNorm_reverseBlock_le {ι : Type*} [Countable ι]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (u : ι → H)
    {B : H →L[ℂ] H} {m : ℝ} (hu : HasSum (fun i => ‖u i‖ ^ 2) m)
    (h : HasSum (fun i => rankOne (u i) (u i)) B) :
    traceNorm (Vᗮ.starProjection * B * V.starProjection) ≤
      ENNReal.ofReal (Real.sqrt ((finiteTrace V B).re * (m - (finiteTrace V B).re))) := by
  have hh := head_mass V u h
  have ht := tail_mass V u hu h
  have he := traceNorm_cross_le (fun i => Vᗮ.starProjection (u i)) (fun i => V.starProjection (u i))
    ht.summable hh.summable (projection_sum Vᗮ V u u h)
  simpa only [ht.tsum_eq, hh.tsum_eq, mul_comm (m - (finiteTrace V B).re)] using he

/-- Quantitative error of retaining one finite-dimensional test space. -/
theorem traceNorm_discard_le {ι : Type*} [Countable ι]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (u : ι → H)
    {B : H →L[ℂ] H} {m : ℝ} (hu : HasSum (fun i => ‖u i‖ ^ 2) m)
    (h : HasSum (fun i => rankOne (u i) (u i)) B) :
    let p := (finiteTrace V B).re
    traceNorm (B - V.starProjection * B * V.starProjection) ≤
      ENNReal.ofReal (2 * Real.sqrt (p * (m-p)) + (m-p)) := by
  have ht := tail_mass V u hu h
  have hn : 0 ≤ m - (finiteTrace V B).re := by
    rw [← ht.tsum_eq]
    exact tsum_nonneg fun _ => sq_nonneg _
  have hQQ := traceNorm_eq_mass (fun i => Vᗮ.starProjection (u i)) ht (projection_sum Vᗮ Vᗮ u u h)
  exact (congrArg traceNorm (discard_decompose V B)).le.trans
    (traceNorm_blocks_le _ _ _ _ _ hn (traceNorm_offDiagonal_le V u hu h)
      (traceNorm_reverseBlock_le V u hu h) hQQ)

private def basisVec (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (i : Fin (Module.finrank ℂ V)) : H := stdOrthonormalBasis ℂ V i

omit [CompleteSpace H] in
private theorem finite_compression_eq (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (D : H →L[ℂ] H) :
    V.starProjection * D * V.starProjection =
      ∑ ij : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
        rankOne (inner ℂ (basisVec V ij.1) (D (basisVec V ij.2)) • basisVec V ij.1)
          (basisVec V ij.2) := by
  classical
  let b := stdOrthonormalBasis ℂ V
  have expn (x : H) : V.starProjection x =
      ∑ i, inner ℂ (basisVec V i) x • basisVec V i := by
    have h := congrArg ((↑) : V → H) (b.sum_repr (V.orthogonalProjectionOnto x))
    simpa [b, basisVec, OrthonormalBasis.repr_apply_apply,
      V.inner_orthogonalProjectionOnto_eq_of_mem_left] using h.symm
  have eval (a b x : H) : rankOne a b x = inner ℂ b x • a := rfl
  ext x
  change V.starProjection (D (V.starProjection x)) = _
  rw [expn x, map_sum, map_sum]
  simp only [map_smul, expn (D _), Finset.smul_sum, smul_smul, Fintype.sum_prod_type,
    sum_apply, eval, smul_smul]
  rw [Finset.sum_comm]

omit [CompleteSpace H] in
private theorem head_bound (V : Submodule ℂ H) [FiniteDimensional ℂ V] (D : H →L[ℂ] H) :
    traceNorm (V.starProjection * D * V.starProjection) ≤ ENNReal.ofReal
      (∑ ij : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
        ‖inner ℂ (basisVec V ij.1) (D (basisVec V ij.2))‖) := by
  classical
  rw [finite_compression_eq]
  let a := fun ij : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) =>
    inner ℂ (basisVec V ij.1) (D (basisVec V ij.2)) • basisVec V ij.1
  let b := fun ij : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) => basisVec V ij.2
  apply traceNorm_le_rep a b _ (hasSum_fintype _)
  have he (i : Fin (Module.finrank ℂ V)) : ‖basisVec V i‖ = 1 :=
    (stdOrthonormalBasis ℂ V).orthonormal.1 i
  simpa only [a, b, norm_smul, he, mul_one] using hasSum_fintype (fun ij :
    Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) =>
      ‖inner ℂ (basisVec V ij.1) (D (basisVec V ij.2))‖)

/-- Weak operator convergence and convergence of the actual positive masses imply
trace-norm convergence. A common dominating operator is unnecessary. -/
theorem traceNorm_tendsto_of_weak_of_mass {α : Type*} {l : Filter α}
    {ι : α → Type*} [∀ n, Countable (ι n)] {κ : Type*} [Countable κ]
    (A : α → H →L[ℂ] H) (T : H →L[ℂ] H) (a : (n : α) → ι n → H) (u : κ → H)
    {m : α → ℝ} {s : ℝ}
    (ha : ∀ n, HasSum (fun i => rankOne (a n i) (a n i)) (A n))
    (hu : HasSum (fun i => rankOne (u i) (u i)) T)
    (hma : ∀ n, HasSum (fun i => ‖a n i‖ ^ 2) (m n))
    (hmu : HasSum (fun i => ‖u i‖ ^ 2) s)
    (hw : ∀ x y, Tendsto (fun n => inner ℂ x (A n y)) l (𝓝 (inner ℂ x (T y))))
    (hm : Tendsto m l (𝓝 s)) :
    Tendsto (fun n => traceNorm (A n - T)) l (𝓝 0) := by
  classical
  let err := fun p : ℝ => 2 * Real.sqrt (p * (s-p)) + (s-p)
  have herr : Continuous err := by dsimp [err]; fun_prop
  have hz : err s = 0 := by simp [err]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.mp hδ
  -- Choose a finite span capturing enough of the limiting mass.
  have hnear : ∀ᶠ p in 𝓝 s, 2 * err p < δ := by
    have ht : Tendsto (fun p => 2 * err p) (𝓝 s) (𝓝 0) := by
      simpa only [hz, mul_zero] using (herr.tendsto s).const_mul 2
    exact ht.eventually (gt_mem_nhds hδ0)
  obtain ⟨η,hη,hηs⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨F,hF⟩ := (hmu.eventually (Metric.ball_mem_nhds s hη)).exists
  let V := Submodule.span ℂ (u '' (F : Set κ))
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image u)
  let p := (finiteTrace V T).re
  have hp := head_mass V u hu
  have htail := tail_mass V u hmu hu
  have hp_le : p ≤ s := sub_nonneg.mp (htail.tsum_eq ▸ tsum_nonneg (fun i => sq_nonneg _))
  have hF_le : ∑ i ∈ F, ‖u i‖ ^ 2 ≤ p := by
    dsimp only [p]
    rw [← hp.tsum_eq]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (hp.summable.sum_le_tsum F (fun i _ => sq_nonneg _))
    rw [Submodule.starProjection_eq_self_iff.mpr (show u i ∈ V from Submodule.subset_span ⟨i,hi,rfl⟩)]
  have hperr : 2 * err p < δ := by
    apply hηs
    change dist (∑ i ∈ F, ‖u i‖ ^ 2) s < η at hF
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hp_le)]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hF_le.trans hp_le))] at hF
    linarith
  let pA := fun n => (finiteTrace V (A n)).re
  have hpA : Tendsto pA l (𝓝 p) := by
    apply Complex.continuous_re.continuousAt.tendsto.comp
    simpa [finiteTrace, basisVec] using (tendsto_finsetSum Finset.univ
      (fun (i : Fin (Module.finrank ℂ V)) _ => hw (basisVec V i) (basisVec V i)))
  let head := fun n => ∑ ij : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V),
    ‖inner ℂ (basisVec V ij.1) ((A n - T) (basisVec V ij.2))‖
  have hhead : Tendsto head l (𝓝 0) := by
    have hf (ij : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) :=
      ((hw (basisVec V ij.1) (basisVec V ij.2)).sub_const
        (inner ℂ (basisVec V ij.1) (T (basisVec V ij.2)))).norm
    simpa [head, inner_sub_right] using tendsto_finsetSum Finset.univ (fun i _ => hf i)
  let eA := fun n => 2 * Real.sqrt (pA n * (m n-pA n)) + (m n-pA n)
  have heA : Tendsto eA l (𝓝 (err p)) := by
    exact (((hpA.mul (hm.sub hpA)).sqrt.const_mul 2).add (hm.sub hpA))
  have he := (heA.add hhead).add_const (err p)
  have hev : ∀ᶠ n in l, (eA n + head n) + err p < δ := he.eventually
    (gt_mem_nhds (by simpa [two_mul] using hperr))
  filter_upwards [hev] with n hn
  let P := V.starProjection
  have b1 := traceNorm_discard_le V (a n) (hma n) (ha n)
  have b2 := head_bound V (A n - T)
  have b3 := traceNorm_discard_le V u hmu hu
  change traceNorm (A n - P*A n*P) ≤ ENNReal.ofReal (eA n) at b1
  change traceNorm (T - P*T*P) ≤ ENNReal.ofReal (err p) at b3
  rw [mul_sub, sub_mul] at b2
  rw [traceNorm_sub_comm T] at b3
  have h1 := traceNorm_triangle (A n) (P*A n*P) T
  have h2 := traceNorm_triangle (P*A n*P) (P*T*P) T
  refine (h1.trans (add_le_add b1 (h2.trans (add_le_add b2 b3)))).trans ?_
  have ht0 : 0 ≤ s-p := sub_nonneg.mpr hp_le
  have he0 : 0 ≤ err p := by dsimp [err]; positivity
  have ha0 : 0 ≤ m n - pA n := (tail_mass V (a n) (hma n) (ha n)).tsum_eq ▸ tsum_nonneg (fun _ => sq_nonneg _)
  have heA0 : 0 ≤ eA n := by dsimp only [eA]; positivity
  have hh0 : 0 ≤ head n := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  change ENNReal.ofReal (eA n) + (ENNReal.ofReal (head n) + ENNReal.ofReal (err p)) ≤ ε
  rw [← add_assoc, ← ENNReal.ofReal_add heA0 hh0, ← ENNReal.ofReal_add (add_nonneg heA0 hh0) he0]
  exact (ENNReal.ofReal_le_ofReal hn.le).trans hδε.le

end RiemannResearch.Analysis.HilbertNuclear
