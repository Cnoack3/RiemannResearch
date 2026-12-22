/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeOrdinatePhaseGram
import RiemannResearch.RH.ParetoResiduePalmUniform
import RiemannResearch.RH.ParetoResiduePalmSineLimit

/-!
# Prime Gram determinants and the Pareto Palm diagonal at actual neighboring gaps

The two objects are evaluated at the same unfolded displacement. A repeated
zero contributes its own label. No distributional assumption on these gaps
is used. The Pareto kernel below is the auxiliary residue kernel.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeGramPalmComparison
open RiemannResearch.RH RiemannResearch.RH.Pareto.ResidueMellin
open PrimeOrdinatePhaseGram MontgomeryPrimeTrace DyadicPrimeSineGap

private theorem kernel_dom {T : ℝ} (ht : 1 < T) (g : ℝ) :
    ‖primeOnlyKernel T g‖ ≤ ‖primeOnlyKernel T 0‖ := by
  have h0 : primeOnlyKernel T 0 =
      ((∑ n ∈ range (⌊T⌋₊+1), primeSquareWeight n / Real.log T : ℝ) : ℂ) := by
    simp [primeOnlyKernel, centeredLogPhase]
  rw [h0,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  unfold primeOnlyKernel
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  have hn : 0 ≤ primeSquareWeight n := by
    unfold primeSquareWeight
    split
    · rename_i hp
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
    · exact le_rfl
  rw [norm_mul, centeredLogPhase, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (Real.log_pos ht).le)]

private theorem square_error {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 1) :
    ‖z^2-w^2‖ ≤ 3 * ‖z-w‖ := by
  rw [sq_sub_sq, norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)

/-- The observed statistic uses the ordinary prime rows and both actual heights. -/
def observed (T : ℝ) (j : ℕ) := pairDet T (ordinate T j) (ordinate T (j+1))

def target (T : ℝ) (j : ℕ) : ℂ := reducedSineKernel (gap T j) (gap T j)

def error (T : ℝ) : ℝ :=
  (∑ j ∈ range (pairCount T), ‖observed T j - target T j‖) / pairCount T

private theorem one_error {T : ℝ} (ht : 1 < T) (hm : ‖primeOnlyKernel T 0‖ ≤ 2)
    (j : ℕ) :
    ‖observed T j - target T j‖ ≤
      3 * ‖primeOnlyKernel T 0 - 1‖ +
      3 * ‖primeOnlyKernel T (gap T j) - (Real.sinc (Real.pi * gap T j) : ℂ)‖ := by
  let z := primeOnlyKernel T (gap T j)
  let u := Real.sinc (Real.pi * gap T j)
  have hz : ‖z‖ ≤ 2 := (kernel_dom ht _).trans hm
  have hu : |u| ≤ 1 := Real.abs_sinc_le_one _
  have h₁ := square_error hm (show ‖(1:ℂ)‖ ≤ 1 by simp)
  rw [one_pow] at h₁
  have h₂ : ‖((‖z‖^2 : ℝ) : ℂ) - ((u^2 : ℝ) : ℂ)‖ ≤ 3 * ‖z - (u:ℂ)‖ := by
    have hs := square_error (z := (‖z‖ : ℂ)) (w := ((|u| : ℝ) : ℂ))
      (by simpa using hz) (by simpa using hu)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_norm_sub_norm_le z (u:ℂ)
  rw [observed,pairDet_eq_mass_sq_sub_norm ht,target,reducedSineKernel_diag,
    Complex.ofReal_sub,Complex.ofReal_one, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

/-- Mean absolute error on actual dyadic consecutive pairs, including ties. -/
theorem mean_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, error T ≤ C / Real.log T := by
  obtain ⟨A,hA,ha⟩ := dyadic_primeOnly_mean_error_rate
  obtain ⟨B,hB,hb⟩ := exists_primeOnlyKernel_sine_bound
  have hm : Tendsto (fun T => ‖primeOnlyKernel T 0‖) atTop (𝓝 1) := by
    simpa using (primeOnlyKernel_tendsto 0).norm
  refine ⟨3*B+3*A,by positivity,?_⟩
  filter_upwards [ha,eventually_gt_atTop (1:ℝ),
    hm.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with T hT ht h2
  have hlog := Real.log_pos ht
  by_cases hn : (pairCount T : ℝ) = 0
  · unfold error
    rw [hn, div_zero]
    positivity
  have hz : ‖primeOnlyKernel T 0 - 1‖ ≤ B / Real.log T := by
    simpa using hb T ht 0
  calc
    error T ≤ (∑ j ∈ range (pairCount T),
        (3 * ‖primeOnlyKernel T 0 - 1‖ +
        3 * ‖primeOnlyKernel T (gap T j) - (Real.sinc (Real.pi * gap T j) : ℂ)‖)) /
          pairCount T :=
      div_le_div_of_nonneg_right (sum_le_sum fun j _ => one_error ht h2.le j) (by positivity)
    _ = 3 * ‖primeOnlyKernel T 0 - 1‖ + 3 * meanKernelError T := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
      unfold meanKernelError gapMean
      field_simp <;> ring
    _ ≤ (3*B+3*A) / Real.log T := by
      rw [add_div,mul_div_assoc,mul_div_assoc]
      linarith

/-- In this order of limits the auxiliary kernel can be evaluated at every
observed center and its own measured gap. -/
def sampled (N : ℕ) (T : ℝ) (j : ℕ) :=
  palmAtOrigin (unfoldedResidueKernel N (ordinate T j)) (gap T j) (gap T j)

def discrepancy (T : ℝ) (N : ℕ) :=
  (∑ j ∈ range (pairCount T), ‖observed T j - sampled N T j‖) / pairCount T

theorem fixed_block (T : ℝ) :
    Tendsto (discrepancy T) atTop (𝓝 (error T)) := by
  unfold discrepancy error
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro j _
  have hp : Tendsto (fun N => sampled N T j) atTop (𝓝 (target T j)) := by
    simpa only [sampled,target,reducedSineKernel_diag,id_eq] using
      unfoldedResidueKernel_palm_diag_tendsto id tendsto_id (ordinate T j) (gap T j)
  exact (tendsto_const_nhds.sub hp).norm

theorem sampled_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ᶠ N : ℕ in atTop, discrepancy T N ≤ C / Real.log T := by
  obtain ⟨C,hC,h⟩ := mean_rate
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T he ht
  have hh := he.trans_lt (div_lt_div_of_pos_right (by linarith : C < C+1) (Real.log_pos ht))
  exact ((fixed_block T).eventually (gt_mem_nhds hh)).mono fun _ hn => hn.le

private theorem palm_sine_diag (g : ℝ) :
    palmAtOrigin residueSine g g = (reducedSineKernel g g : ℂ) := by
  have hf := (unfoldedResidue_and_palm_uniform (N := id) tendsto_id
    (c := fun _ => 0) (fixedCenter_sublog tendsto_id 0) |g|).2
  have hg : g ∈ Set.Icc (-|g|) |g| := abs_le.mp le_rfl
  have hh := hf.tendsto_at (x := (g,g)) (show (g,g) ∈
    Set.prod (Set.Icc (-|g|) |g|) (Set.Icc (-|g|) |g|) from ⟨hg,hg⟩)
  rw [reducedSineKernel_diag]
  exact tendsto_nhds_unique hh (unfoldedResidueKernel_palm_diag_tendsto id tendsto_id 0 g)

/-- A simultaneous finite comparison. The center and radius are evaluated
for each gap separately, so a moving choice of N must pay this cost. -/
theorem moving_bound {T : ℝ} {N : ℕ} (hn : 0 < pairCount T)
    (hN : 1 ≤ Real.log ((N : ℝ) + 1)) {ε : ℝ} (he : ε ≤ 1 / 2)
    (hw : ∀ j ∈ range (pairCount T),
      residueWindowError N (ordinate T j) |gap T j| ≤ ε) :
    discrepancy T N ≤ error T + 8*ε := by
  have hp : (pairCount T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    discrepancy T N ≤ (∑ j ∈ range (pairCount T),
        (‖observed T j - target T j‖ + 8*ε)) / pairCount T := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      rw [← dist_eq_norm]
      refine (dist_triangle _ (target T j) _).trans ?_
      rw [dist_eq_norm, dist_eq_norm]
      apply add_le_add le_rfl
      rw [norm_sub_rev, target, ← palm_sine_diag]
      exact (unfoldedPalm_window_error hN le_rfl le_rfl ((hw j hj).trans he)).trans
        (mul_le_mul_of_nonneg_left (hw j hj) (by norm_num))
    _ = error T + 8*ε := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hp]
      rfl

end RiemannResearch.Analysis.PrimeGramPalmComparison
