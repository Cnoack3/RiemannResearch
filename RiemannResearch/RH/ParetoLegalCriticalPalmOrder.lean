import RiemannResearch.RH.ParetoLegalQuotientPalm
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Actual finite class features and reduced-Palm order on finite spatial samples.
The coefficient space is the complex span of the weighted coordinates of all
physical full-divisor trials. The origin row is taken from the unrestricted
class kernel. Source: finite feature projection argument for the user's
legal-to-Palm comparison, with the class Mellin zero identity from the project. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)

abbrev ClassFiber (N : ℕ) := EuclideanSpace ℂ (Fin N)

/-- Actual weighted legal coordinates, omitting the identically zero multiples coordinate. -/
def legalClassVector (N : ℕ) (f : ThresholdHilbert) : ClassFiber N :=
  WithLp.toLp 2 fun r => ((quotientEval N f r.castSucc : ℝ) : ℂ)

theorem legalClassVector_norm_sq {N : ℕ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N+1)) : ‖legalClassVector N f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hlast : quotientEval N f (Fin.last N) = 0 := by
    change Real.sqrt _ * hilbertSequence f (N+1) = 0
    rw [← trial_sequence_mod hf (N+1), Nat.mod_self, hilbertSequence_zero, mul_zero]
  rw [← quotientEval_norm_sq_of_trial hf, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_castSucc, hlast, zero_pow (by decide : 2 ≠ 0), add_zero,
    EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro r _
  change ‖((quotientEval N f r.castSucc : ℝ) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

def complexLegalClassSpace (N : ℕ) : Submodule ℂ (ClassFiber N) :=
  Submodule.span ℂ (Set.range fun f : trialSpace (N+1) => legalClassVector N f.val)

def classEvaluationVector (N : ℕ) (t : ℝ) : ClassFiber N :=
  WithLp.toLp 2 fun r => star (classFrequencyFeature N r t)

theorem classEvaluationVector_inner_legal {N : ℕ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N+1)) (t : ℝ) :
    inner ℂ (classEvaluationVector N t) (legalClassVector N f) =
      paretoMellin f (criticalPoint t) := by
  rw [legalMellin_eq_quotientFeature hf, EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro r _
  change ((quotientEval N f r.castSucc : ℝ) : ℂ) *
    star (star (classFrequencyFeature N r t)) = _
  rw [star_star, mul_comm]

theorem legalMellin_critical_zero {N : ℕ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N+1)) {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0) :
    paretoMellin f (criticalPoint c) = 0 := by
  have hperiod (r : Fin (N+1)) (k : ℕ) :
      hilbertSequence f (r.val + (N+1)*k+1) = hilbertSequence f (r.val+1) := by
    rw [← trial_sequence_mod hf (r.val + (N+1)*k+1), ← trial_sequence_mod hf (r.val+1)]
    congr 1
    rw [show r.val + (N+1)*k+1 = (r.val+1) + (N+1)*k by omega]
    simp
  let B := ∑ r : Fin (N+1), |hilbertSequence f r.val|
  have hB (n : ℕ) : |hilbertSequence f n| ≤ B := by
    rw [← trial_sequence_mod hf n]
    let r : Fin (N+1) := ⟨n % (N+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    exact Finset.single_le_sum (f := fun i : Fin (N+1) => |hilbertSequence f i.val|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
  have h := trial_class_pairing_zero hf (criticalPoint c) (by simp)
    (MellinFrequency.criticalPoint_ne_one c) hz
  rw [class_pairing_eq_mellin N f hperiod hB (criticalPoint c) (by simp)] at h
  exact (mul_eq_zero.mp h).resolve_left (MellinFrequency.criticalPoint_ne_zero c)

def chartClassVector (N : ℕ) (c x : ℝ) : ClassFiber N :=
  (((Real.sqrt (Real.log ((N : ℝ)+1)) : ℝ) : ℂ)⁻¹) •
    classEvaluationVector N (c + 2 * Real.pi * x / Real.log ((N : ℝ)+1))

theorem chartClassVector_continuous (N : ℕ) (c : ℝ) : Continuous (chartClassVector N c) := by
  let t := fun x : ℝ => c + 2 * Real.pi * x / Real.log ((N : ℝ) + 1)
  have ht : Continuous t := by dsimp [t]; fun_prop
  have h : Continuous (fun x : ℝ => WithLp.toLp 2 (fun r : Fin N =>
      star (classFrequencyFeature N r (t x)))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N => ℂ)).comp
      (continuous_pi fun r => ((continuous_star.comp (continuous_classFrequencyFeature N r)).comp ht))
  exact h.const_smul (((Real.sqrt (Real.log ((N : ℝ)+1)) : ℝ) : ℂ)⁻¹)

def palmClassSpace (N : ℕ) (c : ℝ) : Submodule ℂ (ClassFiber N) :=
  (ℂ ∙ chartClassVector N c 0)ᗮ

theorem complexLegalClassSpace_le_palm {N : ℕ} {c : ℝ}
    (hz : riemannZeta (criticalPoint c) = 0) :
    complexLegalClassSpace N ≤ palmClassSpace N c := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  simp only [chartClassVector, mul_zero, zero_div, add_zero, inner_smul_left,
    classEvaluationVector_inner_legal f.property, legalMellin_critical_zero f.property hz, mul_zero]

theorem classEvaluationVector_inner (N : ℕ) (t u : ℝ) :
    inner ℂ (classEvaluationVector N t) (classEvaluationVector N u) =
      classFrequencyKernel N t u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro r _
  change star (classFrequencyFeature N r u) * star (star (classFrequencyFeature N r t)) = _
  rw [star_star, mul_comm]

theorem chartClassVector_inner (N : ℕ) (c x y : ℝ) :
    inner ℂ (chartClassVector N c x) (chartClassVector N c y) =
      unfoldedResidueKernel N c x y := by
  let L := Real.log ((N : ℝ)+1)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hs : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hL]
  simp only [chartClassVector, inner_smul_left, inner_smul_right, map_inv₀,
    Complex.conj_ofReal, classEvaluationVector_inner, unfoldedResidueKernel,
    phaseStrippedCross_eq_classFrequencyKernel_div]
  change (Real.sqrt L : ℂ)⁻¹ * ((Real.sqrt L : ℂ)⁻¹ * _) = _ / (L : ℂ)
  rw [← mul_assoc, ← mul_inv, hs, mul_comm]
  exact (div_eq_mul_inv _ _).symm

theorem inner_projected_orthogonal_singleton {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] (w x y : E) :
    let P := (𝕜 ∙ w)ᗮ
    inner 𝕜 (P.starProjection x) (P.starProjection y) =
      inner 𝕜 x y - inner 𝕜 x w * inner 𝕜 w y / inner 𝕜 w w := by
  let P := (𝕜 ∙ w)ᗮ
  have hid : P.starProjection (P.starProjection y) = P.starProjection y :=
    Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)
  have hnorm : ((‖w‖ ^ 2 : ℝ) : 𝕜) = inner 𝕜 w w := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  change inner 𝕜 (P.starProjection x) (P.starProjection y) = _
  rw [P.inner_starProjection_left_eq_right, hid]
  change inner 𝕜 x ((𝕜 ∙ w)ᗮ.starProjection y) = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    inner_sub_right, inner_smul_right, hnorm]
  ring

theorem palmClassSpace_inner (N : ℕ) (c x y : ℝ) :
    inner ℂ ((palmClassSpace N c).starProjection (chartClassVector N c x))
      ((palmClassSpace N c).starProjection (chartClassVector N c y)) =
        palmAtOrigin (unfoldedResidueKernel N c) x y := by
  unfold palmClassSpace palmAtOrigin
  rw [inner_projected_orthogonal_singleton (𝕜 := ℂ)
    (chartClassVector N c 0) (chartClassVector N c x) (chartClassVector N c y)]
  simp only [chartClassVector_inner]

/-- Physical legal sample kernel, from the complex span of actual full-divisor trial vectors. -/
def legalClassKernel (N : ℕ) (c x y : ℝ) : ℂ :=
  inner ℂ ((complexLegalClassSpace N).starProjection (chartClassVector N c x))
    ((complexLegalClassSpace N).starProjection (chartClassVector N c y))

theorem gram_sub_gram_classProjection {ι : Type*} [Fintype ι] {N : ℕ}
    (W : Submodule ℂ (ClassFiber N)) (v : ι → ClassFiber N) :
    (Matrix.gram ℂ v - Matrix.gram ℂ (fun i => W.starProjection (v i))).PosSemidef := by
  by_cases hz : W = ⊥
  · subst W
    have hg : Matrix.gram ℂ (fun _ : ι => (0 : ClassFiber N)) = 0 := by
      ext i j
      change inner ℂ (0 : ClassFiber N) 0 = 0
      exact inner_zero_left _
    simpa [hg] using Matrix.posSemidef_gram ℂ v
  · simpa only [W.norm_starProjection hz, one_pow, one_smul, Function.comp_def] using
      Matrix.posSemidef_opNorm_smul_gram_sub_gram (𝕜 := ℂ) v W.starProjection

theorem legalSample_posSemidef {ι : Type*} [Fintype ι]
    (N : ℕ) (c : ℝ) (x : ι → ℝ) :
    (Matrix.of (fun i j => legalClassKernel N c (x i) (x j))).PosSemidef :=
  Matrix.posSemidef_gram ℂ (fun i => (complexLegalClassSpace N).starProjection
    (chartClassVector N c (x i)))

/-- The coefficient-space order remains valid on any common family of test vectors. -/
theorem legalPalm_projectedGram_order {ι : Type*} [Fintype ι]
    (N : ℕ) (c : ℝ) (hz : riemannZeta (criticalPoint c) = 0) (v : ι → ClassFiber N) :
    (Matrix.gram ℂ (fun i => (palmClassSpace N c).starProjection (v i)) -
     Matrix.gram ℂ (fun i => (complexLegalClassSpace N).starProjection (v i))).PosSemidef := by
  let W := complexLegalClassSpace N
  let P := palmClassSpace N c
  have hle : W ≤ P := complexLegalClassSpace_le_palm hz
  have hcomp (i : ι) : W.starProjection (P.starProjection (v i)) = W.starProjection (v i) :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) (v i)
  have h := gram_sub_gram_classProjection W (fun i => P.starProjection (v i))
  simp_rw [hcomp] at h
  exact h

/-- Every finite spatial restriction has the Loewner order. No hypothesis on
the operator order and no choice of substitute features is used. -/
theorem actualLegalSample_le_reducedPalm {ι : Type*} [Fintype ι]
    (N : ℕ) (c : ℝ) (hz : riemannZeta (criticalPoint c) = 0) (x : ι → ℝ) :
    (Matrix.of (fun i j => palmAtOrigin (unfoldedResidueKernel N c) (x i) (x j)) -
      Matrix.of (fun i j => legalClassKernel N c (x i) (x j))).PosSemidef := by
  let P := palmClassSpace N c
  let v := fun i => chartClassVector N c (x i)
  have h := legalPalm_projectedGram_order N c hz v
  have hp : Matrix.gram ℂ (fun i => P.starProjection (v i)) =
      Matrix.of (fun i j => palmAtOrigin (unfoldedResidueKernel N c) (x i) (x j)) := by
    ext i j
    exact palmClassSpace_inner N c (x i) (x j)
  rw [hp] at h
  exact h

end RiemannResearch.RH.Pareto.ResidueMellin
