import RiemannResearch.Analysis.ConreyBaluyotAdaptivePadding
import RiemannResearch.Analysis.ConreyBaluyotTwistedMoment
import RiemannResearch.Analysis.ZetaDyadicPolynomialMean
import RiemannResearch.Analysis.ZetaEulerTailPlancherel
import RiemannResearch.Analysis.PowerSumCutoff
import RiemannResearch.Analysis.ConreyBaluyotEndpointGridBudget
import RiemannResearch.Analysis.ConreyBaluyotCorrectedLambertProfile

/-! # The physical diagonal in the short center average

A uniform inverse-distance plain zeta mean absorbs the full diagonal cost of
replacing the actual mollifier coefficients by the corrected compact profile. -/

noncomputable section
open Complex MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot

/-- A finite Dirichlet mean with the pole distance kept in the coefficient norm. -/
private theorem zetaPrefix_inverse_delta (N : ℕ) (hN : 0 < N) (σ S : ℝ)
    (hσ : 1 / 2 < σ) (hS : 0 < S) :
    (∫ t in S..2 * S, ‖zetaMeanPrefix N σ t‖^2) ≤
      (12 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ)) * (S + N) * (1 + 1 / (2 * σ - 1)) := by
  let d := 2 * σ - 1
  have hd : 0 < d := by dsimp [d]; linarith
  let a (n : ℕ) : ℂ := (Real.exp (-σ * Real.log n) : ℂ)
  let f (n : ℕ) := (n : ℝ) ^ (-1 - d)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith only [hd] : -1 - d < -1)
  have hmass : (∑' n, f n) ≤ 1 + 1 / d := by
    have hsplit := hf.sum_add_tsum_nat_add 1
    have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow (by linarith only [hd] : -1 - d ≠ 0)]
    rw [Finset.sum_range_one, hf0, zero_add] at hsplit
    rw [← hsplit]
    simpa only [f, Nat.cast_add, Nat.cast_one] using (PowerSumCutoff.mass_bounds hd).2
  have ha (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : ‖a n‖^2 = f n := by
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), f]
    rw [pow_two, ← Real.exp_add, Real.rpow_def_of_pos hn']
    congr 1
    dsimp only [d]
    ring
  have hamp : (∑ n ∈ Finset.Icc 1 N, ‖a n‖^2) ≤ 1 + 1 / d :=
    (Finset.sum_congr rfl ha).trans_le ((hf.sum_le_tsum _ (fun n _ =>
      Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hmass)
  have hm := dirichlet_polynomial_second_moment_window_le N a
    (show S ≤ 2 * S by linarith) hN
  rw [show 2 * S - S=S by ring] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hamp (by positivity))

/-- The uniform dyadic plain zeta moment on the open half-strip has a simple
pole-distance loss, even when the strike drifts toward the upper grid edge. -/
theorem plainZeta_dyadic_mean_inverse_delta :
    ∃ B H : ℝ, 0 ≤ B ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ σ : ℝ,
      1 / 2 < σ → σ ≤ 1 →
        (∫ t in S..2 * S, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖^2) ≤ B * S / (2 * σ - 1) := by
  obtain ⟨C, hC, htail⟩ := exists_zetaEuler_tail_dyadic_L2
  obtain ⟨B, H, hB, hH, hm⟩ := plainZeta_dyadic_mean_and_residual_of_eulerTail hC htail
  let D := 12 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨12 * D + 2 * B, H, by positivity, hH,?_⟩
  intro S hS σ hσ hσ'
  let d := 2 * σ - 1
  let N := ⌈S⌉₊
  let Z (t : ℝ) := riemannZeta ((σ : ℂ) + (t : ℂ) * I)
  let P := zetaMeanPrefix N σ
  have hd : 0 < d := by dsimp [d]; linarith
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  have hSp : 0 < S := by linarith only [hH, hS]
  have hN : 0 < N := Nat.ceil_pos.mpr hSp
  have hN' : (N : ℝ) ≤ 2 * S := (Nat.ceil_lt_add_one hSp.le).le.trans (by linarith only [hH, hS])
  have hR := (hm S hS σ ⟨hσ.le, hσ'⟩).2
  have hP := zetaPrefix_inverse_delta N hN σ S hσ hSp
  change (∫ t in S..2 * S, ‖P t‖^2) ≤ D * (S + (N : ℝ)) * (1 + 1 / d) at hP
  have hPd : (∫ t in S..2 * S, ‖P t‖^2) * d ≤ 6 * D * S := by
    have he : (1 + 1 / d) * d = d + 1 := by field_simp
    have hh := mul_le_mul_of_nonneg_right hP hd.le
    rw [mul_assoc _ (1 + 1 / d) d, he] at hh
    apply hh.trans
    have hm := mul_le_mul (show S + (N : ℝ) ≤ 3 * S by linarith only [hN'])
      (show d + 1 ≤ 2 by linarith only [hd1]) (by linarith only [hd] : 0 ≤ d + 1) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hm hD]
  have hst : S ≤ 2 * S := by linarith
  have hZ : ContinuousOn Z (uIcc S (2 * S)) := by
    rw [uIcc_of_le hst]
    intro t ht
    have hh : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro he
      have hi := congrArg Complex.im he
      simp at hi
      linarith [ht.1]
    exact (ContinuousAt.comp (g := riemannZeta)
      (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) (analyticAt_riemannZeta hh).continuousAt
      (show ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) t by fun_prop)).continuousWithinAt
  have hp : Continuous P := by
    change Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
      (Real.exp (-σ * Real.log n) : ℂ) * Complex.exp (I * t * (-Real.log n)))
    fun_prop
  have hz (t : ℝ) : ‖Z t‖^2 ≤ 2*‖P t‖^2 + 2*‖Z t - P t‖^2 := by
    have hn := norm_add_le (P t) (Z t - P t)
    rw [show P t + (Z t - P t) = Z t by abel] at hn
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg (‖P t‖-‖Z t - P t‖)]
  have hI := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t => ‖Z t‖^2) (g := fun t => 2*‖P t‖^2 + 2*‖Z t - P t‖^2) hst
    (hZ.norm.pow 2).intervalIntegrable
    ((continuousOn_const.mul (hp.continuousOn.norm.pow 2)).add
      (continuousOn_const.mul ((hZ.sub hp.continuousOn).norm.pow 2))).intervalIntegrable
    (fun t _ => hz t)
  rw [intervalIntegral.integral_add (f := fun t => 2*‖P t‖^2) (g := fun t => 2*‖Z t - P t‖^2)
    (continuousOn_const.mul (hp.continuousOn.norm.pow 2)).intervalIntegrable
    (continuousOn_const.mul ((hZ.sub hp.continuousOn).norm.pow 2)).intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  change (∫ t in S..2 * S, ‖Z t - P t‖^2) ≤ B * S at hR
  apply (le_div_iff₀ hd).mpr
  change (∫ t in S..2 * S, ‖Z t‖^2) * d ≤ (12 * D + 2 * B) * S
  have hRd := (mul_le_mul_of_nonneg_right hR hd.le).trans
    ((mul_le_mul_of_nonneg_left hd1 (mul_nonneg hB hSp.le)).trans_eq (mul_one _))
  linarith only [mul_le_mul_of_nonneg_right hI hd.le, hPd, hRd]

#print axioms plainZeta_dyadic_mean_inverse_delta

/-- Absorb the physical Gaussian window into the zeta factor, before
expanding the finite mollifier. -/
def paddedZetaFactor (l Δ S r t : ℝ) : ℂ :=
  (Real.sqrt (Real.gaussianWindow (1 / Δ ^ 2) (S - Δ * r) (2 * S + Δ * r) t) : ℂ) *
    riemannZeta ((l : ℂ) + (t : ℂ) * I)

private theorem centerZeta_continuousOn (l : ℝ) {S : ℝ} (hS : 0 < S) :
    ContinuousOn (fun t : ℝ => riemannZeta ((l : ℂ) + (t : ℂ) * I)) (uIcc S (2 * S)) := by
  rw [uIcc_of_le (show S ≤ 2 * S by linarith)]
  intro t ht
  have hs : (l : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    linarith [ht.1]
  exact (ContinuousAt.comp (g := riemannZeta)
    (f := fun t : ℝ => (l : ℂ) + (t : ℂ) * I) (analyticAt_riemannZeta hs).continuousAt
    (show ContinuousAt (fun t : ℝ => (l : ℂ) + (t : ℂ) * I) t by fun_prop)).continuousWithinAt

private theorem paddedZetaFactor_continuousOn (l Δ r : ℝ) {S : ℝ} (hS : 0 < S) :
    ContinuousOn (paddedZetaFactor l Δ S r) (uIcc S (2 * S)) :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (Real.continuous_gaussianWindow _ _ _))).continuousOn.mul (centerZeta_continuousOn l hS)

private theorem paddedZetaFactor_sq (l : ℝ) {Δ S r : ℝ}
    (hΔ : 0 < Δ) (hS : 0 < S) (hr : 0 ≤ r) (t : ℝ) :
    ‖paddedZetaFactor l Δ S r t‖^2 = Real.gaussianWindow (1 / Δ ^ 2)
      (S - Δ * r) (2 * S + Δ * r) t * ‖riemannZeta ((l : ℂ) + (t : ℂ) * I)‖^2 := by
  have hab : S - Δ * r ≤ 2 * S + Δ * r := by linarith [mul_nonneg hΔ.le hr]
  have hn := (Real.gaussianWindow_mem_Icc (show 0 < 1 / Δ ^ 2 by positivity) hab t).1
  rw [paddedZetaFactor, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hn]

/-- Removing the short-window weight bounds its plain zeta moment. -/
theorem paddedPlainZeta_le (l : ℝ) {Δ S r : ℝ} (hΔ : 0 < Δ) (hS : 0 < S) (hr : 0 ≤ r) :
    (∫ t in S..2 * S, ‖paddedZetaFactor l Δ S r t‖^2) ≤
      ∫ t in S..2 * S, ‖riemannZeta ((l : ℂ) + (t : ℂ) * I)‖^2 := by
  apply intervalIntegral.integral_mono_on (μ := volume) (show S ≤ 2 * S by linarith)
    ((paddedZetaFactor_continuousOn l Δ r hS).norm.pow 2).intervalIntegrable
    ((centerZeta_continuousOn l hS).norm.pow 2).intervalIntegrable
  intro t _
  change ‖paddedZetaFactor l Δ S r t‖^2 ≤ ‖riemannZeta ((l : ℂ) + (t : ℂ) * I)‖^2
  rw [paddedZetaFactor_sq l hΔ hS hr t]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.gaussianWindow_mem_Icc
    (show 0 < 1 / Δ ^ 2 by positivity)
    (show S - Δ * r ≤ 2 * S + Δ * r by linarith [mul_nonneg hΔ.le hr]) t).2

/-- The zero-frequency row is the squared-amplitude mass times the
actual windowed plain zeta moment. Every other row remains signed. -/
theorem shortPaddedGaussianCore_eq_physical_diagonal_add (σ y ε l : ℝ)
    {Δ S r : ℝ} (hΔ : 0 < Δ) (hS : 0 < S) (hr : 0 ≤ r) :
    shortPaddedGaussianCore σ y ε l Δ S r =
      (∑ n ∈ Finset.Icc 1 ⌊y ^ (1 + ε)⌋₊, ‖mollifierCoefficient σ y n‖^2 *
        (n : ℝ) ^ (-2 * l)) * (∫ t in S..2 * S, ‖paddedZetaFactor l Δ S r t‖^2) +
      (Complex.finiteTwistedOffDiagonal (Finset.Icc 1 ⌊y ^ (1 + ε)⌋₊) (mollifierAmplitude σ y l)
        (fun n => -Real.log n) (paddedZetaFactor l Δ S r) S (2 * S)).re := by
  let f := fun t : ℝ => ‖mollifiedZeta σ y ε ((l : ℂ) + (t : ℂ) * I)‖^2
  have hf : ContinuousOn f (uIcc S (2 * S)) :=
    (continuousOn_mollifiedZeta_vertical σ y ε l hS (by linarith)).norm.pow 2
  have hfub := Real.integral_mul_gaussianWindow (1 / Δ ^ 2) (S - Δ * r) (2 * S + Δ * r) S (2 * S) f hf
  change (∫ t in S..2 * S, f t * Real.gaussianWindow (1 / Δ ^ 2) (S - Δ * r) (2 * S + Δ * r) t) =
    shortPaddedGaussianCore σ y ε l Δ S r at hfub
  have h := congrArg Complex.re (Complex.integral_finite_sum_norm_sq_diagonal
    (Finset.Icc 1 ⌊y ^ (1 + ε)⌋₊) (mollifierAmplitude σ y l) (fun n => -Real.log n)
    (paddedZetaFactor l Δ S r) S (2 * S) (paddedZetaFactor_continuousOn l Δ r hS))
  simp only [Complex.ofReal_re, Complex.add_re, mollifierAmplitude_norm_sq] at h
  rw [← h, ← hfub]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [f]
  rw [mollifiedZeta, nonstandardMollifier_vertical_eq_sum, norm_mul, mul_pow, norm_mul, mul_pow,
    paddedZetaFactor_sq l hΔ hS hr]
  simp only [Complex.ofReal_neg]
  ring

#print axioms shortPaddedGaussianCore_eq_physical_diagonal_add

/-- The diagonal cost of the profile replacement fits the grid allowance with
a common constant for all Gaussian widths, all nonnegative padding and all
finite polynomial lengths. -/
theorem correctedProfile_physical_diagonal_budget :
    ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ {σ y S Δ r : ℝ},
      H ≤ S → 1 / 2 < σ → 2 * σ - 1 ≤ 1 / 2 → 6 ≤ y →
      1 / 3 ≤ (weight σ y).re → 0 < Δ → 0 ≤ r → ∀ N : ℕ,
      ((∑ n ∈ Finset.Icc 1 N, (‖mollifierCoefficient σ y n‖ ^ 2 -
          ‖correctedCompactMollifierCoefficient (lambertCorrectionAmplitude σ)
            (2 * σ - 1) y n‖ ^ 2) * (n : ℝ) ^ (-2 * σ)) *
        ∫ t in S..2 * S, ‖paddedZetaFactor σ Δ S r t‖ ^ 2) ≤
        C * S * y ^ (-(2 * σ - 1)) := by
  obtain ⟨B, H, hB, hH, hplain⟩ := plainZeta_dyadic_mean_inverse_delta
  refine ⟨144 * B, H, by positivity, hH, ?_⟩
  intro σ y S Δ r hS hσ hd hy hw hΔ hr N
  have hS0 : 0 < S := by linarith only [hH, hS]
  have hd0 : 0 < 2 * σ - 1 := by linarith
  have hy0 : 0 < y := by linarith
  have hM := (paddedPlainZeta_le σ hΔ hS0 hr).trans
    (hplain S hS σ hσ (by linarith only [hd]))
  have hn : 0 ≤ ∫ t in S..2 * S, ‖paddedZetaFactor σ Δ S r t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith only [hS0]) (fun t _ => sq_nonneg _)
  have hco := mollifierCoefficient_corrected_diagonal_cost hσ hd hy hw N
  apply (mul_le_mul_of_nonneg_right hco hn).trans
  apply (mul_le_mul_of_nonneg_left hM (show 0 ≤ 144 * (2 * σ - 1) * y ^ (-(2 * σ - 1))
    by positivity)).trans_eq
  field_simp


/-- A sufficient signed center bound with the compact corrected diagonal and
the actual off-diagonal. The price of replacing the diagonal has no logarithmic
loss and uses the original width and padding. -/
theorem shortPaddedGaussianCore_le_corrected_diagonal_add :
    ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ {σ y ε S Δ r : ℝ},
      H ≤ S → 1 / 2 < σ → 2 * σ - 1 ≤ 1 / 2 → 6 ≤ y →
      1 / 3 ≤ (weight σ y).re → 0 < Δ → 0 ≤ r →
      let F := Finset.Icc 1 ⌊y ^ (1 + ε)⌋₊
      shortPaddedGaussianCore σ y ε σ Δ S r ≤
        (∑ n ∈ F, ‖correctedCompactMollifierCoefficient (lambertCorrectionAmplitude σ)
          (2 * σ - 1) y n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) *
          (∫ t in S..2 * S, ‖paddedZetaFactor σ Δ S r t‖ ^ 2) +
          (Complex.finiteTwistedOffDiagonal F (mollifierAmplitude σ y σ) (fun n => -Real.log n)
            (paddedZetaFactor σ Δ S r) S (2 * S)).re +
          C * S * y ^ (-(2 * σ - 1)) := by
  obtain ⟨C, H, hC, hH, hcost⟩ := correctedProfile_physical_diagonal_budget
  refine ⟨C, H, hC, hH, ?_⟩
  intro σ y ε S Δ r hS hσ hd hy hw hΔ hr
  dsimp only
  have hc := hcost hS hσ hd hy hw hΔ hr ⌊y ^ (1 + ε)⌋₊
  simp only [sub_mul, Finset.sum_sub_distrib] at hc
  rw [shortPaddedGaussianCore_eq_physical_diagonal_add σ y ε σ hΔ (by linarith only [hS, hH]) hr]
  linarith only [hc]


/-- The corrected diagonal uses the physical window at exactly the same width
as the unchanged signed off-diagonal of the actual mollifier. -/
def correctedDiagonalSignedCore (σ y ε Δ S r : ℝ) : ℝ :=
  let F := Finset.Icc 1 ⌊y ^ (1 + ε)⌋₊
  (∑ n ∈ F, ‖correctedCompactMollifierCoefficient (lambertCorrectionAmplitude σ)
    (2 * σ - 1) y n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) *
    (∫ t in S..2 * S, ‖paddedZetaFactor σ Δ S r t‖ ^ 2) +
    (Complex.finiteTwistedOffDiagonal F (mollifierAmplitude σ y σ) (fun n => -Real.log n)
      (paddedZetaFactor σ Δ S r) S (2 * S)).re

/-- A signed grid bound using the corrected diagonal suffices for the original
endpoint budget. Replacing that diagonal only increases the diagonal constant. -/
theorem gridShortPaddedBudget_of_correctedDiagonalSignedCore {ε A B K H : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hH : 1 < H)
    (hsigned : ∀ j : ℕ, let U := (2 : ℝ) ^ j
      2 * H ≤ U → ∀ k : ℕ, A < (k : ℝ) →
        (4 / 3 - 2 * (4 / 7 : ℝ)) * (k : ℝ) < 2 * Real.log (Real.log U) →
        (k : ℝ) ≤ Real.log U / 2 →
        let S := U / 2
        let σ := 1 / 2 + (k : ℝ) / Real.log U
        let y := S ^ (4 / 7 : ℝ)
        ∃ Δ : ℝ, 0 < Δ ∧ correctedDiagonalSignedCore σ y ε Δ S (strikePadding (4 / 7) σ S)
          ≤ S + B * S * y ^ (-(2 * σ - 1)) + K * S * (Real.log U) ^ (-(12 : ℝ))) :
    GridShortPaddedBudget (4 / 7) ε A 12 := by
  obtain ⟨C, H₀, hC, hH₀, hc⟩ := shortPaddedGaussianCore_le_corrected_diagonal_add
  let H' := max H (max H₀ (Real.exp 7056))
  have ha : H ≤ H' := le_max_left _ _
  have hdH : H₀ ≤ H' := (le_max_left _ _).trans (le_max_right _ _)
  have hxH : Real.exp 7056 ≤ H' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B + C, K, H', add_nonneg hB hC, hK, hH.trans_le ha, ?_⟩
  intro j
  dsimp only
  intro hU k hk hband hkL
  let U := (2 : ℝ) ^ j
  let S := U / 2
  let y := S ^ (4 / 7 : ℝ)
  let σ := 1 / 2 + (k : ℝ) / Real.log U
  change 2 * H' ≤ U at hU
  have hS : H₀ ≤ S := by dsimp only [S]; linarith only [hdH, hU]
  have hSp : 0 < S := by linarith only [hS, hH₀]
  have hUexp : Real.exp 7056 ≤ U := by linarith only [hxH, hU, Real.exp_pos 7056]
  have h50 := (Real.exp_le_exp.mpr (by norm_num : (50 : ℝ) ≤ 7056)).trans hUexp
  have hlog : 7056 ≤ Real.log U := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hUexp
  have hkp := Nat.cast_pos.mp (hA.trans_lt hk)
  have hσ : 1 / 2 < σ := by
    exact lt_add_of_pos_right _ (div_pos (Nat.cast_pos.mpr hkp) (by linarith only [hlog]))
  have he : 2 * σ - 1 = 2 * (k : ℝ) / Real.log U := by dsimp only [σ]; ring
  have hd := he.trans_le (fourSevenths_grid_delta_le_half hlog hband)
  have hylog := (fourSevenths_grid_log_bounds k hkp h50).1
  have hypos : 0 < y := Real.rpow_pos_of_pos hSp _
  have hy : 6 ≤ y := (Real.log_le_log_iff (by norm_num) hypos).mp (by
    have h6 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<6)
    change 24 ≤ Real.log y at hylog
    linarith only [h6, hylog])
  have hw := weight_re_lower_fourSevenths_grid k hkp h50
  obtain ⟨Δ, hΔ, hb⟩ := hsigned j (by linarith only [hU, ha]) k hk hband hkL
  let r := strikePadding (4 / 7) σ S
  have hc' := hc (ε := ε) hS hσ hd hy hw hΔ (show 0 ≤ r from Real.sqrt_nonneg _)
  change shortPaddedGaussianCore σ y ε σ Δ S r ≤
    correctedDiagonalSignedCore σ y ε Δ S r + C * S * y ^ (-(2 * σ - 1)) at hc'
  change correctedDiagonalSignedCore σ y ε Δ S r ≤ S + B * S * y ^ (-(2 * σ - 1)) +
    K * S * (Real.log U) ^ (-(12 : ℝ)) at hb
  have hp : S ^ (1 - 2 * (4 / 7 : ℝ) * (σ - 1 / 2)) = S * y ^ (-(2 * σ - 1)) := by
    dsimp only [y]
    rw [← Real.rpow_mul hSp.le, show 1 - 2 * (4 / 7 : ℝ) * (σ - 1 / 2) = 1 + (4 / 7) * (-(2 * σ - 1)) by ring, Real.rpow_add hSp, Real.rpow_one]
  refine ⟨Δ, hΔ, ?_⟩
  change shortPaddedGaussianCore σ y ε σ Δ S r ≤
    S + (B + C) * S ^ (1 - 2 * (4 / 7 : ℝ) * (σ - 1 / 2)) + K * S * (Real.log U) ^ (-(12 : ℝ))
  rw [hp]
  linarith only [hc', hb]


#print axioms gridShortPaddedBudget_of_correctedDiagonalSignedCore

end RiemannResearch.Analysis.ConreyBaluyot
