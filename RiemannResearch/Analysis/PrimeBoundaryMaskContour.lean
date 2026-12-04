import RiemannResearch.Analysis.PrimeBoundaryMaskPhase
import RiemannResearch.Analysis.ActualUniformRationalLandau

/-!
# The boundary polynomial on the actual zeta contour

The right edge faces upward, the left edge faces downward, and the
horizontal correction is bottom minus top. Absolute convergence on the
right edge and the actual functional equation on the left edge give a
joint logarithmic pointwise envelope for their logarithmic derivatives.
-/

noncomputable section
open Complex Set MeasureTheory Zeta23
open scoped BigOperators
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ZeroOrdinate
open RiemannResearch.Analysis.OrdinateLagPhase

namespace RiemannResearch.Analysis.PrimeBoundaryMask

/-- The entire mask translated to height c. -/
def weight (u c : ℝ) (s : ℂ) : ℂ :=
  mask (leftRadius u : ℂ) (rightRadius u : ℂ)
    (Complex.exp ((u : ℂ) * (s - 1 / 2 - (c : ℂ) * I)))

theorem differentiable_weight (u c : ℝ) : Differentiable ℂ (weight u c) := by
  unfold weight mask
  fun_prop

theorem weight_eq_phase (u c : ℝ) (s : ℂ) :
    weight u c s = mask (leftRadius u : ℂ) (rightRadius u : ℂ)
      ((Real.exp (u * (s.re - 1 / 2)) : ℂ) * OrdinateLagPhase.phase u (s.im - c)) := by
  unfold weight OrdinateLagPhase.phase
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  apply Complex.ext <;> simp

theorem weight_on_line (u c σ t : ℝ) :
    weight u c ((σ : ℂ) + t * I) = mask (leftRadius u : ℂ) (rightRadius u : ℂ)
      ((Real.exp (u * (σ - 1 / 2)) : ℂ) * OrdinateLagPhase.phase u (t - c)) := by
  simpa using weight_eq_phase u c ((σ : ℂ) + t * I)

theorem abs_weight_re_sub_mark_le {u : ℝ} (hu : 0 ≤ u) (c : ℝ) {s : ℂ}
    (hs : s.re ≤ 1) :
    |(weight u c s).re - mark u (s.re - 1 / 2)| ≤
      curvature (leftRadius u) (rightRadius u) (Real.exp (u / 2)) *
        (u * (s.im - c)) ^ 2 := by
  rw [weight_eq_phase]
  exact abs_re_phased_mark_sub_le hu (by linarith) _

/-- Explicit edge radius and coefficient, common to the pointwise and integrated bounds. -/
def edgeRadius (u σ : ℝ) : ℝ := Real.exp (u * (σ - 1 / 2))

def edgeConstant (u σ : ℝ) : ℝ :=
  (edgeRadius u σ * (edgeRadius u σ + 1) * (leftRadius u + rightRadius u)) ^ 2

theorem norm_weight_edge_le (u c t : ℝ) {σ : ℝ} (hσ : σ = -1 ∨ σ = 2) :
    ‖weight u c ((σ : ℂ) + t * I)‖ ≤ edgeConstant u σ * (u * (t - c)) ^ 2 := by
  have hr : edgeRadius u σ = leftRadius u ∨ edgeRadius u σ = rightRadius u := by
    rcases hσ with rfl | rfl
    · left; unfold edgeRadius leftRadius; congr 1; ring
    · right; unfold edgeRadius rightRadius; congr 1; ring
  rw [weight_on_line]
  exact norm_mask_edge_phase_le (Real.exp_pos _).le (Real.exp_pos _).le hr u (t - c)

/-- Upward normalized vertical side for an entire test g. -/
def verticalOf (g : ℂ → ℂ) (σ A B : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ∫ t in A..B, g ((σ : ℂ) + t * I) * logDeriv riemannZeta ((σ : ℂ) + t * I)

/-- Complete bottom-minus-top horizontal correction for a test g. -/
def horizontalOf (g : ℂ → ℂ) (A B : ℝ) : ℂ :=
  (1 / (2 * Real.pi * I) : ℂ) *
    ((∫ σ in (-1 : ℝ)..2, g ((σ : ℂ) + A * I) * logDeriv riemannZeta ((σ : ℂ) + A * I)) -
     (∫ σ in (-1 : ℝ)..2, g ((σ : ℂ) + B * I) * logDeriv riemannZeta ((σ : ℂ) + B * I)))

def vertical (u c σ A B : ℝ) : ℂ := verticalOf (weight u c) σ A B
def horizontal (u c A B : ℝ) : ℂ := horizontalOf (weight u c) A B

theorem rectangle_eq_four_sides (g : ℂ → ℂ) (A B : ℝ) :
    RectangleIntegral' (fun s => g s * logDeriv riemannZeta s)
        ((-1 : ℂ) + A * I) ((2 : ℂ) + B * I) =
      verticalOf g 2 A B - verticalOf g (-1) A B + horizontalOf g A B := by
  simp only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, verticalOf, horizontalOf,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, zero_add, neg_zero, smul_eq_mul]
  norm_num
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ, Complex.I_ne_zero] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Signed rectangle of the actual zeta function counts the weighted analytic multiplicities. -/
theorem window_eq_four_sides_of {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    (∑ ρ ∈ (zerosIn_finite A B).toFinset, (zeroMult ρ : ℂ) * g ρ) =
      verticalOf g 2 A B - verticalOf g (-1) A B + horizontalOf g A B := by
  have hrect := RvM.rectangleIntegral'_mul_logDeriv_riemannZeta_eq_zero_sum
    (c := 2) (by norm_num) hA hAB hgoodA hgoodB g hg
  have hfin : (zetaSeam.finite_window A B).toFinset = (zerosIn_finite A B).toFinset := by
    ext ρ
    simp [zerosIn]
  rw [hfin] at hrect
  rw [← rectangle_eq_four_sides]
  convert hrect.symm using 1 <;> norm_num

theorem window_eq_four_sides {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) (u c : ℝ) :
    (∑ ρ ∈ (zerosIn_finite A B).toFinset, (zeroMult ρ : ℂ) * weight u c ρ) =
      vertical u c 2 A B - vertical u c (-1) A B + horizontal u c A B :=
  window_eq_four_sides_of hA hAB hgoodA hgoodB _ (differentiable_weight u c)

/-- Uniform prime-side norm budget from the absolutely convergent Mangoldt series. -/
theorem norm_logDeriv_two_sub_le (t : ℝ) :
    ‖logDeriv riemannZeta ((2 : ℂ) - t * I)‖ ≤ ∑' k : ℕ, mangoldtSquareCoeff k := by
  rw [← norm_neg, reflected_two_neg_logDeriv_eq_tsum]
  apply tsum_of_norm_bounded summable_mangoldtSquareCoeff.hasSum
  intro k
  have he : Complex.exp ((((Real.log k : ℝ) : ℂ) * I) * (t : ℂ)) =
      OrdinateLagPhase.phase (Real.log k) t := by
    unfold OrdinateLagPhase.phase
    congr 1
    push_cast
    ring
  rw [he, norm_mul, OrdinateLagPhase.norm_phase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg k)]

theorem norm_logDeriv_two_add_le (t : ℝ) :
    ‖logDeriv riemannZeta ((2 : ℂ) + t * I)‖ ≤ ∑' k : ℕ, mangoldtSquareCoeff k := by
  simpa only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add] using norm_logDeriv_two_sub_le (-t)

private theorem norm_left_le_chi_add (t : ℝ) (ht : 0 < t) :
    ‖logDeriv riemannZeta ((-1 : ℂ) + t * I)‖ ≤
      ‖logDeriv XiPrime.chiFE ((-1 : ℂ) + t * I)‖ + ∑' k : ℕ, mangoldtSquareCoeff k := by
  have him : ((-1 : ℂ) + t * I).im ≠ 0 := by simpa using ht.ne'
  have hz := riemannZeta_ne_zero_of_one_lt_re (by simp : 1 < ((1 : ℂ) - ((-1 : ℂ) + t * I)).re)
  rw [Zeta23.logDeriv_riemannZeta_functional him hz,
    show (1 : ℂ) - ((-1 : ℂ) + t * I) = (2 : ℂ) - t * I by ring]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_logDeriv_two_sub_le t))

/-- Large-height archimedean edge budget with the reflected Euler series included. -/
theorem norm_logDeriv_left_high_le (t : ℝ) (ht : 8 ≤ t) :
    ‖logDeriv riemannZeta ((-1 : ℂ) + t * I)‖ ≤
      (∑' k : ℕ, mangoldtSquareCoeff k) + 1 + Real.log (t + 8) := by
  have ht0 : 0 < t := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi' : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hdiv : 1 ≤ t / (2 * Real.pi) := (le_div_iff₀ hpi).mpr (by linarith [Real.pi_lt_four])
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hdiv)
    ((div_le_self ht0.le hpi').trans (by linarith : t ≤ t + 8))
  let w := logDeriv XiPrime.chiFE ((-1 : ℂ) + t * I)
  let q : ℂ := (Real.log (t / (2 * Real.pi)) : ℝ)
  have he : ‖w + q‖ ≤ 6 / t := XiPrime.Hardy.logDeriv_chiFE_neg_one_model_le t ht
  have hq : ‖q‖ = Real.log (t / (2 * Real.pi)) := by
    dsimp only [q]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hdiv)]
  have hw : ‖w‖ ≤ 1 + Real.log (t + 8) := by
    have hh := norm_sub_le (w + q) q
    rw [add_sub_cancel_right, hq] at hh
    have h6 : 6 / t ≤ 1 := (div_le_iff₀ ht0).mpr (by linarith)
    linarith
  have hh := norm_left_le_chi_add t ht0
  dsimp only [w] at hw
  linarith

/-- A common pointwise envelope on both entire vertical rays above any positive baseline. -/
theorem exists_vertical_budget {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, A ≤ t → ∀ σ : ℝ, σ = -1 ∨ σ = 2 →
      ‖logDeriv riemannZeta ((σ : ℂ) + t * I)‖ ≤ K + Real.log (t + 8) := by
  have hc : ContinuousOn (fun t : ℝ => logDeriv XiPrime.chiFE ((-1 : ℂ) + t * I)) (Icc A 8) := by
    intro t ht
    have him : ((-1 : ℂ) + t * I).im ≠ 0 := by simpa using (hA.trans_le ht.1).ne'
    have hz := XiPrime.ZeroCount.continuousAt_logDeriv_of_analyticAt
      (XiPrime.Hardy.chiFE_analyticAt him) (XiPrime.Hardy.chiFE_ne_zero him)
    exact (hz.comp (x := t) (f := fun r : ℝ => (-1 : ℂ) + r * I) (by fun_prop)).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let S := ∑' k : ℕ, mangoldtSquareCoeff k
  have hS : 0 ≤ S := tsum_nonneg mangoldtSquareCoeff_nonneg
  refine ⟨|C| + S + 1, by positivity, ?_⟩
  intro t ht σ hσ
  have hlog : 0 ≤ Real.log (t + 8) := Real.log_nonneg (by linarith)
  rcases hσ with rfl | rfl
  · rw [Complex.ofReal_neg, Complex.ofReal_one]
    by_cases hh : 8 ≤ t
    · have h := norm_logDeriv_left_high_le t hh
      dsimp only [S]
      linarith [abs_nonneg C]
    · have h := norm_left_le_chi_add t (hA.trans_le ht)
      have h' := hC t ⟨ht, (not_le.mp hh).le⟩
      dsimp only [S]
      linarith [le_abs_self C]
  · change ‖logDeriv riemannZeta ((2 : ℂ) + t * I)‖ ≤ _
    have h := norm_logDeriv_two_add_le t
    dsimp only [S]
    linarith [abs_nonneg C]

/-- A single centered cell contributes quadratically to an entire vertical edge.
The factor M bounds the actual log derivative on the cell and no estimate on
a horizontal line is assumed. -/
theorem norm_vertical_le {u c σ A B h M : ℝ} (hAB : A ≤ B) (hσ : σ = -1 ∨ σ = 2)
    (hh : ∀ t ∈ Icc A B, |t - c| ≤ h)
    (hM : ∀ t ∈ Icc A B, ‖logDeriv riemannZeta ((σ : ℂ) + t * I)‖ ≤ M) :
    ‖vertical u c σ A B‖ ≤ edgeConstant u σ * (u * h) ^ 2 * M * (B - A) := by
  have hbound : ∀ t ∈ Set.uIoc A B,
      ‖weight u c ((σ : ℂ) + t * I) * logDeriv riemannZeta ((σ : ℂ) + t * I)‖ ≤
        edgeConstant u σ * (u * h) ^ 2 * M := by
    intro t ht
    rw [uIoc_of_le hAB] at ht
    have ht' : t ∈ Icc A B := ⟨ht.1.le, ht.2⟩
    have he := norm_weight_edge_le u c t hσ
    have hsq := pow_le_pow_left₀ (abs_nonneg (t - c)) (hh t ht') 2
    rw [sq_abs] at hsq
    have hsq' : (u * (t - c)) ^ 2 ≤ (u * h) ^ 2 := by
      simpa only [mul_pow] using mul_le_mul_of_nonneg_left hsq (sq_nonneg u)
    have hw := he.trans (mul_le_mul_of_nonneg_left hsq' (sq_nonneg _))
    rw [norm_mul]
    exact mul_le_mul hw (hM t ht') (norm_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold vertical verticalOf
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) norm_landau_normalizer_le_one).trans
  simpa [abs_of_nonneg (sub_nonneg.mpr hAB)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const hbound)

end RiemannResearch.Analysis.PrimeBoundaryMask
