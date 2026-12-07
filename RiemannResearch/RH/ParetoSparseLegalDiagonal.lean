import RiemannResearch.RH.ParetoSparseInverseGram
import RiemannResearch.RH.ParetoLegalQuotientPalm
import RiemannResearch.RH.ParetoPrimeFeatureEscape

/-! # Exact Mellin quadratic form for the full legal diagonal
The same formula works with the unscaled divisor basis of a running LCM and
with the rescaled basis of a sparse enlargement. Only the latter receives a
uniform upper bound here. The auxiliary Schur kernel is a separate object.
-/
noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.SparseComposite
open RiemannResearch.Analysis.FiniteHilbertGram
open ResidueMellin
open MellinFrequency (criticalPoint criticalPoint_re criticalPoint_ne_zero criticalPoint_ne_one)
variable {ι : Type*} [Fintype ι]

def mellinSymbol (k : ℕ) (a t : ℝ) : ℂ :=
  (a:ℂ)*(1/(k:ℂ) - (k:ℂ)^(-criticalPoint t))

def gramForm (B : Matrix ι ι ℝ) (z : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, B i j * (z i * star (z j)).re

def chartHeight (N : ℕ) (c x : ℝ) := c + 2 * Real.pi * x / Real.log ((N:ℝ)+1)

theorem gramForm_components (B : Matrix ι ι ℝ) (z : ι → ℂ) :
    gramForm B z = (fun i => (z i).re) ⬝ᵥ (B *ᵥ fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ (B *ᵥ fun i => (z i).im) := by
  simp only [gramForm,dotProduct,Matrix.mulVec,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem gramForm_scale (B : Matrix ι ι ℝ) (z : ι → ℂ) (w : ℂ) :
    gramForm B (fun i => z i*w) = ‖w‖^2 * gramForm B z := by
  simp only [gramForm,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [star_mul]
  have he : z i*w*(star w*star (z j)) = (z i*star (z j))*(w*star w) := by ring
  have hw : w * star w = ((‖w‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he,hw]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

theorem gramForm_le (B : Matrix ι ι ℝ) (z : ι → ℂ) {M : ℝ} (h : ∀ i, ‖z i‖ ≤ M) :
    gramForm B z ≤ M^2 * ∑ i, ∑ j, |B i j| := by
  simp only [gramForm,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  calc
    _ ≤ |B i j * (z i * star (z j)).re| := le_abs_self _
    _ ≤ |B i j| * ‖z i * star (z j)‖ := by
      rw [abs_mul]; gcongr; exact Complex.abs_re_le_norm _
    _ ≤ M^2 * |B i j| := by
      rw [norm_mul,norm_star,mul_comm (M^2),sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h i) (h j) (norm_nonneg _) ((norm_nonneg _).trans (h i))) (abs_nonneg _)

private theorem scaled_mellin {k : ℕ} (hk : 0 < k) (a t : ℝ) :
    paretoMellin (a • actualPrimeGenerator k) (criticalPoint t) =
      mellinSymbol k a t * (riemannZeta (criticalPoint t)/criticalPoint t) := by
  have h := actualPrimeGenerator_mellin_zeta k hk (criticalPoint t)
    (by rw [criticalPoint_re]; norm_num) (criticalPoint_ne_one t)
  rw [paretoMellin_smul,mellinSymbol]
  change (a:ℂ)*paretoMellin (actualPrimeGenerator k) _ = _
  field_simp [criticalPoint_ne_zero t]
  linear_combination (a:ℂ)*h

theorem symbol_norm_le_two {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a)
    (ha2 : a^2 ≤ k) (t : ℝ) : ‖mellinSymbol k a t‖ ≤ 2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkC : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  let w := (k:ℂ)^(-criticalPoint t)
  have hw : ‖w‖^2 = 1/(k:ℝ) := by
    dsimp only [w]; rw [← norm_pow,pow_two,← Complex.cpow_add _ _ hkC,
      Complex.norm_natCast_cpow_of_pos hk,Complex.add_re,Complex.neg_re,criticalPoint_re]
    norm_num [Real.rpow_neg_one,one_div]
  have h1 : a*(1/(k:ℝ)) ≤ 1 := by
    rw [mul_one_div,div_le_one hk']; nlinarith [sq_nonneg (a-1)]
  have h2 : a*‖w‖ ≤ 1 := by
    have hh : (a*‖w‖)^2 ≤ 1 := by
      rw [mul_pow,hw,mul_one_div,div_le_one hk']; exact ha2
    nlinarith only [hh,sq_nonneg (a*‖w‖-1)]
  rw [mellinSymbol,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have h := norm_sub_le (1/(k:ℂ)) w
  rw [norm_div,norm_one,Complex.norm_natCast] at h
  exact (mul_le_mul_of_nonneg_left h ha).trans (by linarith only [h1,h2])

private theorem gram_space (N : ℕ) (k : ι → ℕ) (r : ι → ℝ)
    (hk : ∀ i, 1 < k i ∧ k i ∣ N+1) (hr : ∀ i, r i ≠ 0)
    (hc : ∀ d, 1 < d → d ∣ N+1 → ∃ i, k i = d) :
    synthesisSpan (fun i => r i • actualPrimeGenerator (k i)) = trialSpace (N+1) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.smul_mem
    rw [actualPrimeGenerator_eq_normalizedResidue _ (by have := (hk i).1; omega)]
    exact atom_mem_trial _ _ (Nat.succ_pos _) (by have := (hk i).1; omega) (hk i).2
  · apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    have hd := Nat.pos_of_mem_divisors d.property
    change normalizedResidueHilbert d.val hd ∈ synthesisSpan (fun i => r i • actualPrimeGenerator (k i))
    rw [← actualPrimeGenerator_eq_normalizedResidue _ hd]
    by_cases h : d.val = 1
    · have hz : actualPrimeGenerator 1 = 0 := by
        apply hilbertSequence_injective
        rw [actualPrimeGenerator_sequence]
        funext n
        simp [ArithmeticCumulative.residueFraction,Nat.mod_one,show hilbertSequence (0:ThresholdHilbert) =
          0 from hilbertSequenceLinear.map_zero]
      rw [h,hz]; exact Submodule.zero_mem _
    · obtain ⟨i,hi⟩ := hc d.val (by omega) (Nat.dvd_of_mem_divisors d.property)
      rw [← hi]
      have hh : r i • actualPrimeGenerator (k i) ∈
          synthesisSpan (fun j => r j • actualPrimeGenerator (k j)) :=
        Submodule.subset_span ⟨i,rfl⟩
      simpa only [smul_smul,inv_mul_cancel₀ (hr i),one_smul] using
        (Submodule.smul_mem _ (r i)⁻¹ hh)

variable [DecidableEq ι]

/-- Exact expression for the actual full-divisor diagonal, for any scaled
enumeration of the nontrivial divisors. The factor from zeta is explicit. -/
theorem legal_diagonal_eq_gramForm (N : ℕ) (c x : ℝ) (k : ι → ℕ) (r : ι → ℝ)
    (hk : ∀ i, 1 < k i ∧ k i ∣ N+1) (hr : ∀ i, r i ≠ 0)
    (hc : ∀ d, 1 < d → d ∣ N+1 → ∃ i, k i = d)
    (hi : LinearIndependent ℝ (fun i => r i • actualPrimeGenerator (k i))) :
    let t := chartHeight N c x
    let G := gramMatrix (fun i => r i • actualPrimeGenerator (k i))
    legalQuotientDiagonal N c x =
      ‖riemannZeta (criticalPoint t)/criticalPoint t‖^2 *
        gramForm G⁻¹ (fun i => mellinSymbol (k i) (r i) t) / Real.log ((N:ℝ)+1) := by
  let f (i : ι) := r i • actualPrimeGenerator (k i)
  let v (i : ι) := quotientEval N (f i)
  let t := chartHeight N c x
  let z (i : ι) := paretoMellin (f i) (criticalPoint t)
  let a := fun j : Fin N => classFrequencyFeature N j t
  have hs : synthesisSpan f = trialSpace (N+1) := gram_space N k r hk hr hc
  have hm (i : ι) : f i ∈ trialSpace (N+1) := hs ▸ Submodule.subset_span ⟨i,rfl⟩
  have hvs : quotientLegalSpace N = synthesisSpan v := by
    rw [quotientLegalSpace,← hs,synthesisSpan,Submodule.map_span,← Set.range_comp]
    rfl
  have hv : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro b hb
    have hsum : (∑ i, b i • f i) ∈ trialSpace (N+1) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)
    have hz : quotientEval N (∑ i, b i • f i) = 0 := by
      simpa only [map_sum,map_smul,v] using hb
    have he := quotientEval_norm_sq_of_trial hsum
    rw [hz,norm_zero,zero_pow (by decide : 2≠0)] at he
    exact Fintype.linearIndependent_iff.mp hi b (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))
  have hg : gramMatrix v = gramMatrix f := by
    ext i j
    have h := quotientEval_norm_sq_of_trial ((trialSpace (N+1)).add_mem (hm i) (hm j))
    rw [map_add,norm_add_sq_real,norm_add_sq_real,
      quotientEval_norm_sq_of_trial (hm i),quotientEval_norm_sq_of_trial (hm j)] at h
    change inner ℝ (quotientEval N (f i)) (quotientEval N (f j)) = inner ℝ (f i) (f j)
    linarith only [h]
  have hre : cross v (paddedFeaturePart a Complex.re) = fun i => (z i).re := by
    funext i; rw [cross,real_inner_comm]; exact (legalMellin_components (hm i) t).1.symm
  have him : cross v (paddedFeaturePart a Complex.im) = fun i => (z i).im := by
    funext i; rw [cross,real_inner_comm]; exact (legalMellin_components (hm i) t).2.symm
  have hz : z = fun i => mellinSymbol (k i) (r i) t *
      (riemannZeta (criticalPoint t)/criticalPoint t) := by
    funext i; exact scaled_mellin (by have := (hk i).1; omega) _ _
  change (‖(quotientLegalSpace N).starProjection (paddedFeaturePart a Complex.re)‖^2 +
    ‖(quotientLegalSpace N).starProjection (paddedFeaturePart a Complex.im)‖^2) / _ = _
  rw [hvs,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    projection_inner_eq_inverseGram hv,projection_inner_eq_inverseGram hv,hre,him,hg,
    ← gramForm_components,hz,gramForm_scale]

def inverseEntrySum (B : Matrix ι ι ℝ) := ∑ i, ∑ j, |B i j|
def legalConstant (H : ℕ) := 196 * (inverseEntrySum (blockLimit H)⁻¹ + 1)

/-- Upper bound with a constant independent of p, c and x at fixed H. -/
theorem sparse_diagonal_bound {H : ℕ} (hH : 4 ≤ H) :
    ∀ᶠ p in atTop, p.Prime → ∀ c x,
      legalQuotientDiagonal (H*p-1) c x ≤ legalConstant H / Real.log ((H*p:ℕ):ℝ) := by
  have hH' : 0 < H := by omega
  have ht : Tendsto (fun p => inverseEntrySum (rescaledGram H p)⁻¹) atTop
      (𝓝 (inverseEntrySum (blockLimit H)⁻¹)) :=
    (show Continuous (fun B : Matrix (Idx H) (Idx H) ℝ => inverseEntrySum B) by
      unfold inverseEntrySum; fun_prop).continuousAt.tendsto.comp (inverseGram_tendsto H)
  filter_upwards [eventually_gt_atTop H,
    ht.eventually (gt_mem_nhds (show inverseEntrySum (blockLimit H)⁻¹ <
      inverseEntrySum (blockLimit H)⁻¹ + 1 by linarith))] with p hbig hb
  intro hp c x
  let N := H*p-1
  have hL : N+1 = H*p := Nat.sub_add_cancel (Nat.mul_pos hH' hp.pos)
  have hl : (N:ℝ)+1 = ((H*p:ℕ):ℝ) := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  let t := chartHeight N c x
  let z := fun i => mellinSymbol (conductor H p i) (scale H p i) t
  have hg : gramForm (rescaledGram H p)⁻¹ z ≤ 2^2 * inverseEntrySum (rescaledGram H p)⁻¹ :=
    gramForm_le _ z (fun i => symbol_norm_le_two (by have := conductor_gt_one (H:=H) hp i; omega)
      (scale_pos hp.pos i).le (scale_sq_le H p i) t)
  have hζ := criticalPoint_norm_zeta_div_le_seven t
  have he := legal_diagonal_eq_gramForm N c x (conductor H p) (scale H p)
    (fun i => ⟨conductor_gt_one hp i,hL.symm ▸ conductor_dvd H p i⟩)
    (fun i => (scale_pos hp.pos i).ne') (fun d hd h => conductor_covers hH' hp hd (hL ▸ h))
    (columns_independent hH' hp hbig)
  change legalQuotientDiagonal N c x = ‖riemannZeta (criticalPoint t)/criticalPoint t‖^2 *
    gramForm (rescaledGram H p)⁻¹ z / Real.log ((N:ℝ)+1) at he
  rw [he,← hl]
  apply div_le_div_of_nonneg_right _ hlog
  have hS : 0 ≤ inverseEntrySum (rescaledGram H p)⁻¹ := by
    unfold inverseEntrySum; positivity
  have hz' := pow_le_pow_left₀ (norm_nonneg _) hζ 2
  calc
    _ ≤ ‖riemannZeta (criticalPoint t)/criticalPoint t‖^2 *
        (2^2 * inverseEntrySum (rescaledGram H p)⁻¹) :=
      mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ ≤ 7^2 * (2^2 * inverseEntrySum (rescaledGram H p)⁻¹) :=
      mul_le_mul_of_nonneg_right hz' (by positivity)
    _ ≤ legalConstant H := by unfold legalConstant; linarith only [hb]

end RiemannResearch.RH.Pareto.SparseComposite
