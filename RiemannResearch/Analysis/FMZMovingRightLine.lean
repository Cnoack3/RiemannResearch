import RiemannResearch.Analysis.ActualUniformRationalLandau

/-! # Actual prime series on a variable right vertical edge -/
noncomputable section
open Complex Set Topology Filter Real
open scoped BigOperators

namespace Zeta23.RvM

/-- Weighted argument principle for the actual Riemann zeta function on
a positive-height rectangle with independently chosen vertical edges. -/
theorem rectangleIntegral'_asymmetric_mul_logDeriv_zeta_eq_zero_sum
    {T₁ T₂ d c : ℝ} (hd : d ≤ 0) (hc : 1 < c) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂)
    (hgood₁ : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T₁)
    (hgood₂ : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T₂)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    RectangleIntegral' (fun s => g s * logDeriv riemannZeta s)
        ((d : ℝ) + T₁ * I) ((c : ℝ) + T₂ * I)
      = ∑ ρ ∈ (zetaSeam.finite_window T₁ T₂).toFinset,
          (zeroMult ρ : ℂ) * g ρ := by
  classical
  set z : ℂ := (d : ℝ) + T₁ * I with hzdef
  set w : ℂ := (c : ℝ) + T₂ * I with hwdef
  have hzre : z.re = d := by simp [z]
  have hzim : z.im = T₁ := by simp [z]
  have hwre : w.re = c := by simp [w]
  have hwim : w.im = T₂ := by simp [w]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; linarith
  have him : z.im ≤ w.im := by rw [hzim, hwim]; exact hT
  have hmem : ∀ s : ℂ, s ∈ Rectangle z w ↔
      (d ≤ s.re ∧ s.re ≤ c) ∧ (T₁ ≤ s.im ∧ s.im ≤ T₂) := by
    intro s
    simp only [Rectangle, mem_reProdIm, hzre, hzim, hwre, hwim,
      uIcc_of_le (show (d : ℝ) ≤ c by linarith), uIcc_of_le hT, mem_Icc]
  have hf : AnalyticOnNhd ℂ riemannZeta (Rectangle z w) := by
    intro s hs
    have hi : 0 < s.im := by linarith [((hmem s).mp hs).2.1]
    have hs1 : s ≠ 1 := fun h => by simp [h] at hi
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with q hq
    exact differentiableAt_riemannZeta hq
  have hga : AnalyticOnNhd ℂ g (Rectangle z w) := fun s _ => hg.analyticAt s
  have hfin := zetaSeam.finite_window T₁ T₂
  have hZ : ∀ s ∈ Rectangle z w,
      riemannZeta s = 0 ↔ s ∈ hfin.toFinset := by
    intro s hs
    rw [Set.Finite.mem_toFinset]
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp hs
    constructor
    · intro hzero
      have hnz := RiemannResearch.Analysis.ActualZeroOrdinate.positive_zero_in_strip
        hzero (by linarith)
      exact ⟨hnz, lt_of_le_of_ne hi1
        (fun h' => hgood₁ s hnz h'.symm), hi2⟩
    · rintro ⟨hnz, _⟩
      exact hnz.1
  have hZsub : ((hfin.toFinset : Finset ℂ) : Set ℂ) ⊆ Rectangle z w := by
    intro s hs
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hs
    obtain ⟨⟨_, h1, h2⟩, hi1, hi2⟩ := hs
    exact (hmem s).mpr ⟨⟨by linarith, by linarith⟩, hi1.le, hi2⟩
  have hborder : ∀ s ∈ RectangleBorder z w, riemannZeta s ≠ 0 := by
    intro s hs hzero
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ :=
      (hmem s).mp (rectangleBorder_subset_rectangle z w hs)
    have hnz := RiemannResearch.Analysis.ActualZeroOrdinate.positive_zero_in_strip
      hzero (by linarith)
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff,
      hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
    · exact hgood₁ s hnz h'
    · linarith [hnz.2.1]
    · exact hgood₂ s hnz h'
    · linarith [hnz.2.2]
  have key := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv
    hre him hf hga hborder hfin.toFinset hZ hZsub
  simpa only [analyticOrderNatAt, zeroMult] using key

end Zeta23.RvM

open Complex Filter MeasureTheory Zeta23
open scoped BigOperators ArithmeticFunction Topology
namespace RiemannResearch.Analysis.ZeroOrdinate

/-- The real Dirichlet coefficient on the line of abscissa `c`. -/
def edgeCoeff (c : ℝ) (k : ℕ) : ℝ := (Λ k : ℝ) * (k:ℝ)^(-c)

theorem edgeCoeff_nonneg (c : ℝ) (k : ℕ) : 0 ≤ edgeCoeff c k :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem edge_term (c t : ℝ) (k : ℕ) :
    LSeries.term (fun j => (Λ j : ℂ)) ((c : ℂ) + t * I) k =
      (edgeCoeff c k : ℂ) * Complex.exp (-I * (t:ℂ) * (Real.log k:ℂ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [edgeCoeff]
  have hpos : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hC : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hs : -((c : ℂ) + t*I) = ((-c : ℝ):ℂ) + -(I*t) := by push_cast; ring
  have hp : (k:ℂ)^(-(I*t)) = Complex.exp (-I * (t:ℂ) * (Real.log k:ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hC]
    congr 1
    rw [show (k:ℂ) = ((k:ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_log hpos.le]
    ring
  rw [LSeries.term_of_ne_zero hk,div_eq_mul_inv,← Complex.cpow_neg,hs,
    Complex.cpow_add _ _ hC,hp]
  unfold edgeCoeff
  rw [Complex.ofReal_mul,Complex.ofReal_cpow hpos.le,Complex.ofReal_natCast]
  push_cast
  ring

theorem summable_edgeCoeff {c : ℝ} (hc : 1 < c) : Summable (edgeCoeff c) := by
  have h : LSeriesSummable (fun j => (Λ j : ℂ)) (c:ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  have h' := summable_norm_iff.mpr h
  apply h'.congr
  intro k
  have he := edge_term c 0 k
  simp only [Complex.ofReal_zero,zero_mul,mul_zero,add_zero,Complex.exp_zero,mul_one] at he
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (edgeCoeff_nonneg _ _)]

private theorem centered_edge (c u t : ℝ) :
    Complex.exp ((u:ℂ)*((c:ℂ)+t*I-1/2)) =
      (Real.exp (u*(c-1/2)):ℂ)*Complex.exp (((u:ℂ)*I)*(t:ℂ)) := by
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem centered_edge_series {c : ℝ} (hc : 1 < c) (u t : ℝ) :
    Complex.exp ((u:ℂ)*((c:ℂ)+t*I-1/2)) * (-logDeriv riemannZeta ((c:ℂ)+t*I)) =
      ∑' k : ℕ, (Real.exp (u*(c-1/2)):ℂ)*(edgeCoeff c k:ℂ) *
        Complex.exp ((((u-Real.log k:ℝ):ℂ)*I)*(t:ℂ)) := by
  have hactual : -logDeriv riemannZeta ((c:ℂ) + t*I) =
      LSeries (fun j => (Λ j : ℂ)) ((c:ℂ) + t*I) := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s:=(c:ℂ)+t*I) (by simpa using hc)
    rw [logDeriv,Pi.div_apply,h]
    ring
  rw [hactual,LSeries,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [centered_edge,edge_term]
  have hp : ((u:ℂ)*I)*(t:ℂ) + -I*(t:ℂ)*(Real.log k:ℂ) =
      (((u-Real.log k:ℝ):ℂ)*I)*(t:ℂ) := by push_cast; ring
  rw [← hp,Complex.exp_add]
  ring

/-- Genuine finite signed-interval interchange for the actual right zeta line.
No ordering of the endpoints and no compact-test hypothesis are needed. -/
theorem integral_centered_edge_series {c : ℝ} (hc : 1 < c) (A B u : ℝ) :
    (∫ t in A..B,
      Complex.exp ((u : ℂ) * ((c : ℂ) + t * I - 1 / 2)) *
        (-logDeriv riemannZeta ((c : ℂ) + t * I))) =
      (Real.exp (u * (c - 1 / 2)) : ℂ) *
        ∑' k : ℕ, (edgeCoeff c k : ℂ) *
          finitePhaseKernel A B (u - Real.log k) := by
  let M : ℝ := Real.exp (u * (c - 1 / 2))
  let F : ℕ → ℝ → ℂ := fun k t =>
    (M : ℂ) * (edgeCoeff c k : ℂ) *
      Complex.exp ((((u - Real.log k : ℝ) : ℂ) * I) * (t : ℂ))
  have hM : 0 < M := Real.exp_pos _
  have hphase : ∀ (ω t : ℝ), ‖Complex.exp (((ω : ℂ) * I) * (t : ℂ))‖ = 1 := by
    intro ω t
    rw [Complex.norm_exp]
    simp
  have hnorm : ∀ (k : ℕ) (t : ℝ), ‖F k t‖ = M * edgeCoeff c k := by
    intro k t
    simp only [F, norm_mul, hphase, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hM, abs_of_nonneg (edgeCoeff_nonneg c k), mul_one]
  have hsum : Summable (fun k : ℕ => M * edgeCoeff c k) :=
    (summable_edgeCoeff hc).mul_left M
  have hsumF : ∀ t : ℝ, Summable (fun k : ℕ => F k t) := by
    intro t
    exact hsum.of_norm_bounded (fun k => (hnorm k t).le)
  have hswap : HasSum (fun k : ℕ => ∫ t in A..B, F k t)
      (∫ t in A..B, ∑' k : ℕ, F k t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k (_ : ℝ) => M * edgeCoeff c k)
      (fun k => (show Continuous (F k) by dsimp [F]; fun_prop).aestronglyMeasurable)
    · intro k
      exact Filter.Eventually.of_forall fun t _ => (hnorm k t).le
    · exact Filter.Eventually.of_forall fun _ _ => hsum
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t _ => (hsumF t).hasSum
  have heval : ∀ k : ℕ, (∫ t in A..B, F k t) =
      (M : ℂ) * (edgeCoeff c k : ℂ) *
        finitePhaseKernel A B (u - Real.log k) := by
    intro k
    dsimp [F]
    rw [intervalIntegral.integral_const_mul,
      integral_phase_eq_finitePhaseKernel]
  calc
    _ = ∫ t in A..B, ∑' k : ℕ, F k t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact centered_edge_series hc u t
    _ = ∑' k : ℕ, ∫ t in A..B, F k t := hswap.tsum_eq.symm
    _ = _ := by
      simp_rw [heval, mul_assoc]
      rw [tsum_mul_left]

/-- The signed right vertical side in the zeta argument principle. -/
def movingRightLine (c A B u : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ∫ t in A..B,
      Complex.exp ((u : ℂ) * ((c : ℂ) + t * I - 1 / 2)) *
        logDeriv riemannZeta ((c : ℂ) + t * I)

/-- Exact signed right-line formula. The minus sign of the prime contribution
is retained for subsequent contour assembly. -/
theorem movingRightLine_eq_series {c : ℝ} (hc : 1 < c) (A B u : ℝ) :
    movingRightLine c A B u =
      -((Real.exp (u * (c - 1 / 2)) / (2 * Real.pi) : ℝ) : ℂ) *
        ∑' k : ℕ, (edgeCoeff c k : ℂ) *
          finitePhaseKernel A B (u - Real.log k) := by
  have he : (fun t : ℝ =>
      Complex.exp ((u : ℂ) * ((c : ℂ) + t * I - 1 / 2)) *
        logDeriv riemannZeta ((c : ℂ) + t * I)) =
    fun t : ℝ => -(Complex.exp ((u : ℂ) * ((c : ℂ) + t * I - 1 / 2)) *
        (-logDeriv riemannZeta ((c : ℂ) + t * I))) := by
    funext t
    ring
  rw [movingRightLine, he, intervalIntegral.integral_neg,
    integral_centered_edge_series hc]
  push_cast
  ring


end RiemannResearch.Analysis.ZeroOrdinate

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate
/-- Bottom minus top horizontal sides in the positive rectangle orientation. -/
def movingHorizontalCorrection (c A B u : ℝ) : ℂ :=
  (1 / (2 * Real.pi * I) : ℂ) *
    ((∫ σ in (-1 : ℝ)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) + A * I - 1 / 2)) *
      logDeriv riemannZeta ((σ : ℂ) + A * I)) -
     (∫ σ in (-1 : ℝ)..c, Complex.exp ((u : ℂ) * ((σ : ℂ) + B * I - 1 / 2)) *
      logDeriv riemannZeta ((σ : ℂ) + B * I)))

theorem moving_rectangle_eq_sides (c A B u : ℝ) :
    RectangleIntegral'
      (fun s => Complex.exp ((u : ℂ) * (s - 1 / 2)) * logDeriv riemannZeta s)
      ((-1 : ℂ) + A * I) ((c : ℂ) + B * I) =
      movingRightLine c A B u - leftLandauLine A B u +
        movingHorizontalCorrection c A B u := by
  simp only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral,
    movingRightLine, leftLandauLine, movingHorizontalCorrection,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, add_zero, zero_add, neg_zero, smul_eq_mul]
  norm_num
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ, Complex.I_ne_zero]
  <;> ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

/-- Exact actual zero window, with the original centered exponential weight. -/
theorem landauSum_sub_eq_moving_sides {c : ℝ} (hc : 1 < c) (A B u : ℝ) (hA : 0 < A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) :
    landauSum B u - landauSum A u =
      movingRightLine c A B u - leftLandauLine A B u +
        movingHorizontalCorrection c A B u := by
  have hrect := RvM.rectangleIntegral'_asymmetric_mul_logDeriv_zeta_eq_zero_sum
    (d := -1) (by norm_num) hc hA hAB hgoodA hgoodB
    (fun s => Complex.exp ((u:ℂ)*(s-1/2))) (by fun_prop)
  have hfin : (zetaSeam.finite_window A B).toFinset = (zerosIn_finite A B).toFinset := by
    ext ρ
    simp [zerosIn]
  rw [hfin] at hrect
  calc
    _ = ∑ ρ ∈ (zerosIn_finite A B).toFinset,
      (zeroMult ρ : ℂ) * Complex.exp ((u : ℂ) * (ρ - 1 / 2)) :=
      landauSum_sub_eq_window_sum A B u hA.le hAB
    _ = RectangleIntegral'
      (fun s => Complex.exp ((u : ℂ) * (s - 1 / 2)) * logDeriv riemannZeta s)
      ((-1 : ℂ) + A * I) ((c : ℂ) + B * I) := by
      convert hrect.symm using 1 <;> norm_num
    _ = _ := moving_rectangle_eq_sides c A B u


end RiemannResearch.Analysis.ActualZeroOrdinate
