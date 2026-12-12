import RiemannResearch.Analysis.PrimeOrbitSimpleSpectrum
import RiemannResearch.Analysis.PrimeOrbitSplitting
import RiemannResearch.Analysis.PrimeOrbitResponseBound

/-! # Quantitative eigenvalue errors from the arithmetic covariance remainder

The exact diagonal cancellation and Schur estimate are proved in
`PrimeOrbitSimpleSpectrum`. This module substitutes the explicit response
budget, retaining both arithmetic and zero-count normalization errors.
Source: Christian Noack's spectral question and the covariance estimate at
commit 61692002115ff281a0676876b347c08a72ba798f.
-/

noncomputable section
open Filter MeasureTheory Zeta23 Module.End
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw

theorem scaled_error_of_bounds {h : HilbertSpace} {i : Index} {M : ℝ}
    (hg : Isolated h (mass h i) M) (hi : SimpleAt h i)
    {A F B : Operator} {z : ℂ} {T b ε : ℝ}
    (ht : 1 < T) (he : A = perturb h (step T) F)
    (hz : HasEigenvalue A.toLinearMap z)
    (hs : M * (‖A - haarOp h‖ + ‖z - (mass h i : ℂ)‖) ≤ 1 / 2)
    (hd : (A - haarOp h) (unitVec i) i = 0)
    (hb : ‖B‖ ≤ b) (hε : ‖F - B‖ ≤ ε) :
    ‖(Real.log T : ℂ)^2 * (z - (mass h i : ℂ)) - quadratic hg B‖ ≤
      4 * M^2 * step T * (b + ε)^3 + M * (2*b + ε) * ε := by
  have hb0 : 0 ≤ b := (norm_nonneg B).trans hb
  have hε0 : 0 ≤ ε := (norm_nonneg (F-B)).trans hε
  have hF : ‖F‖ ≤ b + ε := by
    linarith [norm_le_norm_sub_add F B]
  have hM := hg.1.le
  have ht0 := (step_pos ht).le
  refine (scaled_error hg hi ht he hz hs hd).trans ?_
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg F) hF 3)
      (by positivity)
  · apply mul_le_mul
    · apply mul_le_mul_of_nonneg_left _ hM
      linarith
    · exact hε
    · exact norm_nonneg _
    · positivity

theorem width_le_of_bounds {F B : Operator} {M t b ε : ℝ} {μ : ℂ}
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hb : ‖B‖ ≤ b) (hε : ‖F - B‖ ≤ ε) :
    width M t F B μ ≤ ε + t * ((b+ε+‖μ‖) * (M*b)) + t := by
  have hb0 : 0 ≤ b := (norm_nonneg B).trans hb
  have hε0 : 0 ≤ ε := (norm_nonneg (F-B)).trans hε
  have hF : ‖F‖ ≤ b + ε := by
    linarith [norm_le_norm_sub_add F B]
  unfold width
  gcongr

def simpleError (h : HilbertSpace) (M K T : ℝ) : ℝ :=
  4 * M^2 * step T * (4 * ‖h‖^2 + responseError h K T)^3 +
    M * (2 * (4 * ‖h‖^2) + responseError h K T) * responseError h K T

theorem simpleError_tendsto_zero (h : HilbertSpace) (M K : ℝ) :
    Tendsto (simpleError h M K) atTop (𝓝 0) := by
  unfold simpleError
  have he := responseError_tendsto_zero h K
  have hfirst := (step_zero.const_mul (4*M^2)).mul ((he.const_add (4*‖h‖^2)).pow 3)
  have hsecond := ((he.const_add (2*(4*‖h‖^2))).const_mul M).mul he
  simpa only [simpleError,zero_mul,mul_zero,add_zero] using hfirst.add hsecond

/-- The actual simple real branch has a fully specified arithmetic error
budget. The inverse-gap constant M is supplied by compactness at the fixed
positive level; the FMZ constant K is independent of height. -/
theorem actual_simple_quantified {h : HilbertSpace} {i : Index}
    (hs : Summable (weightedEntryMass h)) (hi : SimpleAt h i) (hp : 0 < mass h i) :
    ∃ M : ℝ, Isolated h (mass h i) M ∧ ∃ K : ℝ, 0 < K ∧
      ∃ r > 0, ∃ l : ℝ → ℝ,
        SimpleBranch (actual h) (mass h i) r (fun T => (l T : ℂ)) ∧
        Tendsto (fun T => Real.log T ^ 2 * (l T - mass h i)) atTop
          (𝓝 (∑' j, secondTerm h i j)) ∧
        ∀ᶠ T : ℝ in atTop,
          |Real.log T ^ 2 * (l T - mass h i) - ∑' j, secondTerm h i j| ≤
            simpleError h M K T := by
  obtain ⟨M,hg⟩ := isolated_of_pos h hp
  obtain ⟨K,hK,herror⟩ := canonical_response_error h hs
  have hb := canonical_response h hs
  obtain ⟨_,r,hr,l,hl,h1,h2⟩ := simple_second_order hs hi hp
  have hdelta : Tendsto (fun T => l T - mass h i) atTop (𝓝 0) := by
    have hh := step_zero.mul h1
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    have hlog : Real.log T ≠ 0 := (Real.log_pos ht).ne'
    dsimp only [step]
    field_simp
  have he : Tendsto (fun T => ‖actual h T - haarOp h‖) atTop (𝓝 0) := by
    have hh := step_zero.mul hb.norm
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [actual_perturb h,eventually_gt_atTop (1 : ℝ)] with T hT ht
    rw [hT,perturb_norm _ _ (step_pos ht)]
  have hz : Tendsto (fun T => ‖(l T : ℂ) - (mass h i : ℂ)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero,norm_zero,Complex.ofReal_sub] using
      (((Complex.continuous_ofReal.tendsto 0).comp hdelta).norm)
  have hsmall := ((he.add hz).const_mul M).eventually
    (gt_mem_nhds (show M * (0+0) < (1 : ℝ)/2 by norm_num))
  obtain ⟨_,hq⟩ := quadratic_series_real hg (response_symm hb)
  rw [columnTerm_eq hb] at hq
  refine ⟨M,hg,K,hK,r,hr,l,hl,h2,?_⟩
  filter_upwards [hl,hsmall,herror,actual_perturb h,eventually_gt_atTop (1 : ℝ)]
    with T hlT hsT heT hpT ht
  have hd : (actual h T-haarOp h) (unitVec i) i = 0 := by
    change covariance h (empiricalProbability T) (unitVec i) i -
      covariance h primeHaar (unitVec i) i = 0
    rw [covariance_diagonal,covariance_diagonal,sub_self]
  have hbound := scaled_error_of_bounds hg hi ht hpT hlT.1 hsT.le hd
    (responseOperator_norm_le h) heT
  rw [hq] at hbound
  simpa only [← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_pow,
    Complex.norm_real,Real.norm_eq_abs,simpleError] using hbound

/-- The previously verified repeated-level window is bounded by the same
explicit arithmetic remainder and the profile norm. -/
theorem actual_width_quantified (h : HilbertSpace)
    (hs : Summable (weightedEntryMass h)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ M : ℝ, 0 ≤ M → ∀ μ : ℂ,
      width M (step T) (logOp h T) (responseOperator h) μ ≤
        responseError h K T + step T *
          ((4*‖h‖^2+responseError h K T+‖μ‖)*(M*(4*‖h‖^2))) + step T := by
  obtain ⟨K,hK,he⟩ := canonical_response_error h hs
  refine ⟨K,hK,?_⟩
  filter_upwards [he,eventually_gt_atTop (1 : ℝ)] with T heT ht M hM μ
  exact width_le_of_bounds hM (step_pos ht).le (responseOperator_norm_le h) heT

end RiemannResearch.Analysis.PrimeOrbitCovariance
