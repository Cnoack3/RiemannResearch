import RiemannResearch.RH.ParetoLegalCriticalPalmOrder

/-! Identification of the actual complex legal projection kernel's diagonal
with the previously used real quotient projection diagonal. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace RiemannResearch.RH.Pareto.ResidueMellin

private abbrev RealClassFiber (N : ℕ) := EuclideanSpace ℝ (Fin (N+1))

private def liftReal {N : ℕ} (v : RealClassFiber N) : ClassFiber N :=
  WithLp.toLp 2 fun r => ((v r.castSucc : ℝ) : ℂ)

private def pairReal {N : ℕ} (v w : RealClassFiber N) : ClassFiber N :=
  liftReal v - Complex.I • liftReal w

private theorem legal_last_zero {N : ℕ} {v : RealClassFiber N}
    (hv : v ∈ quotientLegalSpace N) : v (Fin.last N) = 0 := by
  obtain ⟨f, hf, rfl⟩ := hv
  change Real.sqrt _ * hilbertSequence f (N+1) = 0
  rw [← trial_sequence_mod hf (N+1), Nat.mod_self, hilbertSequence_zero, mul_zero]

private theorem liftReal_mem {N : ℕ} {v : RealClassFiber N} (hv : v ∈ quotientLegalSpace N) :
    liftReal v ∈ complexLegalClassSpace N := by
  obtain ⟨f, hf, rfl⟩ := hv
  exact Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩

private theorem inner_liftReal {N : ℕ} (v z : RealClassFiber N) (hz : z (Fin.last N) = 0) :
    inner ℂ (liftReal v) (liftReal z) = ((inner ℝ v z : ℝ) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ r : Fin N, (z r.castSucc : ℂ) * star (v r.castSucc : ℂ)) =
    ((∑ r : Fin (N+1), z r * star (v r) : ℝ) : ℂ)
  rw [Fin.sum_univ_castSucc, hz, zero_mul, add_zero, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp [Complex.star_def]

private theorem inner_pairReal {N : ℕ} (v w z : RealClassFiber N)
    (hz : z (Fin.last N) = 0) :
    inner ℂ (pairReal v w) (liftReal z) =
      (inner ℝ v z : ℂ) + Complex.I * (inner ℝ w z : ℂ) := by
  rw [pairReal, inner_sub_left, inner_smul_left, inner_liftReal v z hz, inner_liftReal w z hz]
  simp only [Complex.conj_I, neg_mul, sub_neg_eq_add]

private theorem evaluation_eq_pair {N : ℕ} (t : ℝ) :
    classEvaluationVector N t =
      pairReal (paddedFeaturePart (fun r => classFrequencyFeature N r t) Complex.re)
        (paddedFeaturePart (fun r => classFrequencyFeature N r t) Complex.im) := by
  ext r
  change star (classFrequencyFeature N r t) =
    (((Fin.snoc (α := fun _ : Fin (N+1) => ℝ) (fun j : Fin N => (classFrequencyFeature N j t).re) 0) r.castSucc : ℝ) : ℂ) -
      Complex.I * (((Fin.snoc (α := fun _ : Fin (N+1) => ℝ) (fun j : Fin N => (classFrequencyFeature N j t).im) 0) r.castSucc : ℝ) : ℂ)
  simp only [Fin.snoc_castSucc, Complex.star_def]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem legal_projection_pair {N : ℕ} (u w : RealClassFiber N) :
    (complexLegalClassSpace N).starProjection (pairReal u w) =
      pairReal ((quotientLegalSpace N).starProjection u) ((quotientLegalSpace N).starProjection w) := by
  let V := quotientLegalSpace N
  let W := complexLegalClassSpace N
  let p := pairReal (V.starProjection u) (V.starProjection w)
  have hp : p ∈ W := W.sub_mem (liftReal_mem (V.starProjection_apply_mem u))
    (W.smul_mem _ (liftReal_mem (V.starProjection_apply_mem w)))
  have hperp : W ≤ (ℂ ∙ (pairReal u w - p))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    let z := quotientEval N f.val
    have hz : z ∈ V := ⟨f.val,f.property,rfl⟩
    have hl := legal_last_zero hz
    have hu : inner ℝ u z = inner ℝ (V.starProjection u) z := by
      exact sub_eq_zero.mp (by simpa only [inner_sub_left] using V.starProjection_inner_eq_zero u z hz)
    have hw : inner ℝ w z = inner ℝ (V.starProjection w) z := by
      exact sub_eq_zero.mp (by simpa only [inner_sub_left] using V.starProjection_inner_eq_zero w z hz)
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change inner ℂ (pairReal u w - p) (liftReal z) = 0
    dsimp only [p]
    rw [inner_sub_left, inner_pairReal u w z hl, inner_pairReal _ _ z hl, hu, hw, sub_self]
  apply W.eq_starProjection_of_mem_of_inner_eq_zero hp
  intro z hz
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hperp hz)

private theorem norm_pairReal {N : ℕ} (v w : RealClassFiber N)
    (hv : v (Fin.last N) = 0) (hw : w (Fin.last N) = 0) :
    ‖pairReal v w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_castSucc (f := fun r => v r ^ 2),
    Fin.sum_univ_castSucc (f := fun r => w r ^ 2), hv, hw]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  change ‖(v r.castSucc : ℂ) - Complex.I * (w r.castSucc : ℂ)‖ ^ 2 = _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  <;> ring

theorem legalClassKernel_diag_eq_legalQuotientDiagonal (N : ℕ) (c x : ℝ) :
    (legalClassKernel N c x x).re = legalQuotientDiagonal N c x := by
  let L := Real.log ((N : ℝ)+1)
  let t := c + 2 * Real.pi * x / L
  let V := quotientLegalSpace N
  let u := paddedFeaturePart (fun r => classFrequencyFeature N r t) Complex.re
  let w := paddedFeaturePart (fun r => classFrequencyFeature N r t) Complex.im
  let W := complexLegalClassSpace N
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hp : W.starProjection (classEvaluationVector N t) = pairReal (V.starProjection u) (V.starProjection w) := by
    rw [evaluation_eq_pair, legal_projection_pair]
  have hn := norm_pairReal (V.starProjection u) (V.starProjection w)
    (legal_last_zero (V.starProjection_apply_mem u)) (legal_last_zero (V.starProjection_apply_mem w))
  change (inner ℂ (W.starProjection (((Real.sqrt L : ℂ)⁻¹) • classEvaluationVector N t))
    (W.starProjection (((Real.sqrt L : ℂ)⁻¹) • classEvaluationVector N t))).re =
      (‖V.starProjection u‖ ^ 2 + ‖V.starProjection w‖ ^ 2) / L
  rw [map_smul, hp]
  change RCLike.re (inner ℂ _ _) = _
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), norm_smul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), inv_pow, Real.sq_sqrt hL, hn]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

end RiemannResearch.RH.Pareto.ResidueMellin
