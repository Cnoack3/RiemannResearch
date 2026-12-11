import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualRationalLandauRightLine
import RiemannResearch.Analysis.ActualZeroHeightTransfer
import RiemannResearch.Analysis.ActualZetaGoodLandauHorizontals
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A uniform centered Landau contour on a compact prime-power band

Ford and Zaharescu, *On the distribution of imaginary parts of zeros of the
Riemann zeta function*, Lemma 1, https://ford126.web.illinois.edu/wwwpapers/fz.pdf.
We isolate the full oscillatory integral at one conductor on the right side
of the rectangle. A uniform gap is needed only for nonzero Mangoldt terms.
-/

noncomputable section
open Complex Filter MeasureTheory Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

variable (q : ℕ)

private def bandRemainder (A B u : ℝ) (k : ℕ) : ℂ :=
  if k = q then 0 else
    (mangoldtSquareCoeff k : ℂ) * finitePhaseKernel A B (u - Real.log (k : ℝ))

private theorem norm_bandRemainder_le (A B u : ℝ) {g : ℝ} (hg : 0 < g)
    (hsep : ∀ k : ℕ, k ≠ q → mangoldtSquareCoeff k ≠ 0 → g ≤ |u - Real.log k|) (k : ℕ) :
    ‖bandRemainder q A B u k‖ ≤ (2 / g) * mangoldtSquareCoeff k := by
  by_cases hk : k = q
  · simp only [bandRemainder, hk, if_true, norm_zero]
    exact mul_nonneg (by positivity) (mangoldtSquareCoeff_nonneg q)
  by_cases hz : mangoldtSquareCoeff k = 0
  · simp [bandRemainder, hk, hz]
  have hgap := hsep k hk hz
  have hne : u - Real.log (k : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero] at hgap
    linarith
  have h := (norm_finitePhaseKernel_le hne A B).trans
    (div_le_div_of_nonneg_left (by norm_num) hg hgap)
  rw [bandRemainder, if_neg hk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mangoldtSquareCoeff_nonneg k), mul_comm (2 / g)]
  exact mul_le_mul_of_nonneg_left h (mangoldtSquareCoeff_nonneg k)

/-- The complete isolated contribution of the right contour, with its
coefficient taken positive so the contribution enters with a minus sign. -/
def primePowerLandauKernel (A B u : ℝ) : ℂ :=
  ((Real.exp (3 * u / 2) / (2 * Real.pi) : ℝ) : ℂ) *
    ((mangoldtSquareCoeff q : ℂ) * finitePhaseKernel A B (u - Real.log q))

/-- Isolate only the term at the chosen conductor, retaining every other term with its sign. -/
theorem rightLandauLine_add_primePowerLandauKernel (A B u : ℝ) {g : ℝ} (hg : 0 < g)
    (hsep : ∀ k : ℕ, k ≠ q → mangoldtSquareCoeff k ≠ 0 → g ≤ |u - Real.log k|) :
    rightLandauLine A B u + primePowerLandauKernel q A B u =
      -((Real.exp (3 * u / 2) / (2 * Real.pi) : ℝ) : ℂ) *
        ∑' k : ℕ, if k = q then 0 else
          (mangoldtSquareCoeff k : ℂ) * finitePhaseKernel A B (u - Real.log (k : ℝ)) := by
  let f (k : ℕ) : ℂ :=
    (mangoldtSquareCoeff k : ℂ) * finitePhaseKernel A B (u - Real.log (k : ℝ))
  let g := bandRemainder q A B u
  have hgs : Summable g := (summable_mangoldtSquareCoeff.mul_left _).of_norm_bounded
    (norm_bandRemainder_le q A B u hg hsep)
  let s (k : ℕ) : ℂ := if k = q then f q else 0
  have hss : Summable s := summable_of_ne_finset_zero (s := {q})
    (fun k hk => by simp [s, show k ≠ q by simpa using hk])
  have hsum : (∑' k, s k) = f q := by
    rw [tsum_eq_single q (fun k hk => by simp [s, hk])]
    simp [s]
  have hsplit : (∑' k, f k) = f q + ∑' k, g k := by
    rw [← hsum, ← hss.tsum_add hgs]
    apply tsum_congr
    intro k
    by_cases hk : k = q <;> simp [s, g, bandRemainder, f, hk]
  rw [rightLandauLine_eq_kernel_tsum, primePowerLandauKernel]
  change -_ * (∑' k, f k) + _ * f q = -_ * (∑' k, g k)
  rw [hsplit]
  ring

private theorem norm_rightLandauLine_add_primePowerLandauKernel_le (A B u b : ℝ) {g : ℝ}
    (hg : 0 < g) (hhi : u ≤ b)
    (hsep : ∀ k : ℕ, k ≠ q → mangoldtSquareCoeff k ≠ 0 → g ≤ |u - Real.log k|) :
    ‖rightLandauLine A B u + primePowerLandauKernel q A B u‖ ≤
      Real.exp (3 * b / 2) * ((2/g) * ∑' k, mangoldtSquareCoeff k) := by
  rw [rightLandauLine_add_primePowerLandauKernel q A B u hg hsep, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < Real.exp (3*u/2)/(2*Real.pi))]
  have hsum : ‖∑' k, bandRemainder q A B u k‖ ≤
      (2 / g) * ∑' k, mangoldtSquareCoeff k :=
    tsum_of_norm_bounded (summable_mangoldtSquareCoeff.hasSum.mul_left (2 / g))
      (norm_bandRemainder_le q A B u hg hsep)
  have he : Real.exp (3*u/2)/(2*Real.pi) ≤ Real.exp (3*b/2) := by
    calc
      _ ≤ Real.exp (3*u/2) := div_le_self (Real.exp_pos _).le (by linarith [Real.pi_gt_three])
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul he hsum (norm_nonneg _) (Real.exp_pos _).le

private theorem primePowerLandauKernel_add (A B C u : ℝ) :
    primePowerLandauKernel q A B u + primePowerLandauKernel q B C u =
      primePowerLandauKernel q A C u := by
  let f (t : ℝ) : ℂ := Complex.exp (((u - Real.log q : ℝ) : ℂ) * Complex.I * (t : ℂ))
  have hf : Continuous f := by unfold f; fun_prop
  have hAB : IntervalIntegrable f volume A B := hf.intervalIntegrable A B
  have hBC : IntervalIntegrable f volume B C := hf.intervalIntegrable B C
  have h := intervalIntegral.integral_add_adjacent_intervals hAB hBC
  change (∫ t in A..B, _) + (∫ t in B..C, _) = (∫ t in A..C, _) at h
  simp only [f, integral_phase_eq_finitePhaseKernel] at h
  let weight (k : ℂ) := ((Real.exp (3*u/2)/(2*Real.pi) : ℝ) : ℂ) *
    ((mangoldtSquareCoeff q : ℂ) * k)
  simpa only [primePowerLandauKernel, weight, ← mul_add] using congrArg weight h

private theorem norm_primePowerLandauKernel_le (A B : ℝ) {u b : ℝ} (hhi : u ≤ b) :
    ‖primePowerLandauKernel q A B u‖ ≤ Real.exp (3 * b / 2) *
      mangoldtSquareCoeff q * |B - A| := by
  have hkernel : ‖finitePhaseKernel A B (u - Real.log q)‖ ≤ |B - A| := by
    rw [← integral_phase_eq_finitePhaseKernel]
    simpa only [one_mul] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := A) (b := B)
        (fun t _ => by simp only [Complex.norm_exp, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
          sub_zero, zero_mul, Real.exp_zero, le_rfl]))
  have he : Real.exp (3*u/2)/(2*Real.pi) ≤ Real.exp (3*b/2) := by
    calc
      _ ≤ Real.exp (3*u/2) := div_le_self (Real.exp_pos _).le (by linarith [Real.pi_gt_three])
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [primePowerLandauKernel, norm_mul, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg q),
    abs_of_pos (by positivity : 0 < Real.exp (3*u/2)/(2*Real.pi))]
  rw [mul_assoc]
  exact mul_le_mul he (mul_le_mul_of_nonneg_left hkernel (mangoldtSquareCoeff_nonneg q))
    (mul_nonneg (mangoldtSquareCoeff_nonneg q) (norm_nonneg _)) (Real.exp_pos _).le

/-- Exact arbitrary-cutoff identity with the full moving main term. -/
theorem landauSum_add_primePowerLandauKernel_eq_complete (T A B u : ℝ)
    (hA : 0 < A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) :
    landauSum T u + primePowerLandauKernel q 0 T u =
      (landauSum A u + primePowerLandauKernel q 0 A u) +
      (rightLandauLine A B u + primePowerLandauKernel q A B u) -
      leftLandauLine A B u + horizontalLandauCorrection A B u -
      (landauSum B u - landauSum T u) - primePowerLandauKernel q T B u := by
  have h := landauSum_sub_eq_four_sides A B u hA hAB hgoodA hgoodB
  have h₁ := primePowerLandauKernel_add q 0 A B u
  have h₂ := primePowerLandauKernel_add q 0 T B u
  linear_combination h + h₂ - h₁

/-- The left-edge cost is explicit down to arbitrarily small positive frequencies.
The remaining log-squared term is uniform in the conductor and the frequency. -/
theorem exists_isolated_landau_bound_left_cost {b g : ℝ} (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T u : ℝ) (q : ℕ), 9 ≤ T → 0 < u → u ≤ b →
      (∀ k : ℕ, k ≠ q → mangoldtSquareCoeff k ≠ 0 → g ≤ |u - Real.log k|) →
      ‖landauSum T u + primePowerLandauKernel q 0 T u‖ ≤ C * (Real.log (T + 3)) ^ 2 +
        (9 + 2 * ∑' k, mangoldtSquareCoeff k) * (1 + 1 / u) * Real.log (T + 3) := by
  obtain ⟨Cg, hCg, R, hR⟩ := WeilEF.good_heights_centered_exponential_horizontals
  obtain ⟨D, hD, htransfer⟩ := exists_landauSum_short_height_bound
  let A := R 1
  let E := Real.exp (3 * b / 2)
  let S := ∑' k : ℕ, mangoldtSquareCoeff k
  let P := 2 / g
  let C := E * ((Ncount 0 A : ℝ) + 11*S + P*S + 15*Cg + 4*D) + 1
  have hE : 0 < E := Real.exp_pos _
  have hS : 0 ≤ S := tsum_nonneg mangoldtSquareCoeff_nonneg
  have hP : 0 < P := div_pos (by norm_num) hg
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T u q hT hu hhi hsep
  let M := mangoldtSquareCoeff q
  have hM : 0 ≤ M := mangoldtSquareCoeff_nonneg q
  have hMS : M ≤ S := summable_mangoldtSquareCoeff.le_tsum q (fun k _ => mangoldtSquareCoeff_nonneg k)
  let L := Real.log (T + 3)
  let j := Nat.floor T - 6
  let B := R j
  obtain ⟨_, hjT, hTB, hBT⟩ := Real.goodHeight_floor_choice R
    (fun k => ⟨(hR k).1, (hR k).2.1⟩) hT
  change (j : ℝ) ≤ T at hjT
  change T ≤ B at hTB
  change B ≤ T + 2 at hBT
  obtain ⟨hAlo, hAhi, hAgood, hAh⟩ := hR 1
  norm_num at hAlo hAhi
  change 8 ≤ A at hAlo
  change A ≤ 9 at hAhi
  obtain ⟨_, _, hBgood, hBh⟩ := hR j
  have hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A := fun ρ hρ h =>
    (hAgood ρ (Or.inl h) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])) hρ.1
  have hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B := fun ρ hρ h =>
    (hBgood ρ (Or.inl h) (by linarith [hρ.2.1]) (by linarith [hρ.2.2])) hρ.1
  have hL : 1 ≤ L := by
    rw [show L = Real.log (T+3) from rfl, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLL : L ≤ L^2 := by nlinarith only [hL]
  have hL1 : 1 ≤ L^2 := by nlinarith only [hL]
  have he : Real.exp (3*u/2) ≤ E := Real.exp_le_exp.mpr (by linarith)
  have hhalf : Real.exp (|u|/2) ≤ E := by
    rw [abs_of_pos hu]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlow : ‖landauSum A u‖ ≤ (Ncount 0 A : ℝ) * E :=
    (norm_landauSum_le_count A u).trans (mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _))
  have hcA : ‖primePowerLandauKernel q 0 A u‖ ≤ E*M*9 := by
    apply (norm_primePowerLandauKernel_le q 0 A hhi).trans
    rw [sub_zero, abs_of_nonneg (by linarith : 0 ≤ A)]
    gcongr
  have hcB : ‖primePowerLandauKernel q T B u‖ ≤ E*M*2 := by
    apply (norm_primePowerLandauKernel_le q T B hhi).trans
    rw [abs_of_nonneg (by linarith : 0 ≤ B-T)]
    gcongr
    linarith
  have hright : ‖rightLandauLine A B u + primePowerLandauKernel q A B u‖ ≤ E*(P*S) :=
    norm_rightLandauLine_add_primePowerLandauKernel_le q A B u b hg hhi hsep
  have hleft : ‖leftLandauLine A B u‖ ≤ (9+2*S)*(1+1/u)*L :=
    norm_leftLandauLine_le_log_budget A B u L hAlo (by linarith) hu hL
      (Real.log_le_log (by linarith) (by linarith))
  have hbottom := hAh u A (Or.inl rfl)
  have htop := hBh u B (Or.inl rfl)
  rw [abs_of_pos hu] at hbottom htop
  norm_num only [Nat.cast_one, show (1:ℝ)+10=11 by norm_num] at hbottom
  have hjlog := Real.log_nat_add_ten_le_two_log_add_three hT hjT
  have h11 : Real.log 11 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hhs : ‖horizontalLandauCorrection A B u‖ ≤ (15*Cg*E)*L^2 := by
    apply (norm_horizontalLandauCorrection_le A B u).trans
    have hj0 := Real.log_nonneg (show (1:ℝ) ≤ (j:ℝ)+10 by
      linarith [Nat.cast_nonneg (α := ℝ) j])
    have h110 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 11)
    have h11sq : (Real.log 11)^2 ≤ L^2 := (sq_le_sq₀ h110 (by linarith)).2 h11
    have hjsq : (Real.log ((j:ℝ)+10))^2 ≤ (2*L)^2 := (sq_le_sq₀ hj0 (by linarith)).2 hjlog
    have hb : ‖_‖ ≤ (3*E*Cg)*L^2 := hbottom.trans (by gcongr)
    have ht : ‖_‖ ≤ (3*E*Cg)*(2*L)^2 := htop.trans (by gcongr)
    linarith only [hb, ht]
  have hshort : ‖landauSum B u - landauSum T u‖ ≤ (4*D*E)*L^2 := by
    calc
      _ ≤ (2 * D * Real.log (T + 4)) * Real.exp (|u|/2) :=
        htransfer T B u (by linarith) hTB hBT
      _ ≤ (2 * D * (2*L)) * E := by
        gcongr
        exact Real.log_add_four_le_two_log_add_three hT
      _ = (4*D*E)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLL (by positivity)
  rw [landauSum_add_primePowerLandauKernel_eq_complete q T A B u (by linarith)
    (by linarith) hgoodA hgoodB, sub_eq_add_neg _ (primePowerLandauKernel q T B u)]
  have hn := Complex.norm_add_sub_add_sub_add_le
    (landauSum A u + primePowerLandauKernel q 0 A u)
    (rightLandauLine A B u + primePowerLandauKernel q A B u)
    (leftLandauLine A B u) (horizontalLandauCorrection A B u)
    (landauSum B u - landauSum T u) (-primePowerLandauKernel q T B u)
  rw [norm_neg] at hn
  refine hn.trans ?_
  have hf : 0 ≤ E * ((Ncount 0 A : ℝ) + 11*M + P*S) := by positivity
  have hconst := le_mul_of_one_le_right hf hL1
  have hfirst := (norm_add_le (landauSum A u) (primePowerLandauKernel q 0 A u)).trans
    (add_le_add hlow hcA)
  change _ ≤ C*L^2 + (9+2*S)*(1+1/u)*L
  dsimp only [C]
  have hEM := mul_le_mul_of_nonneg_left hMS hE.le
  nlinarith only [hfirst, hcB, hright, hleft, hhs, hshort, hconst, hEM, sq_nonneg L]

/-- One constant works for every isolated conductor in the compact band.
The conductor may vary with the frequency, including at nearest-prime-power ties. -/
theorem exists_uniform_isolated_landau_bound {a b g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T u : ℝ) (q : ℕ), 9 ≤ T → a ≤ u → u ≤ b →
      (∀ k : ℕ, k ≠ q → mangoldtSquareCoeff k ≠ 0 → g ≤ |u - Real.log k|) →
      ‖landauSum T u + primePowerLandauKernel q 0 T u‖ ≤ C * (Real.log (T + 3)) ^ 2 := by
  obtain ⟨D,hD,h⟩ := exists_isolated_landau_bound_left_cost (b:=b) hg
  let J := (9 + 2 * ∑' k, mangoldtSquareCoeff k) * (1 + 1 / a)
  have hS : 0 ≤ ∑' k, mangoldtSquareCoeff k := tsum_nonneg mangoldtSquareCoeff_nonneg
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨D+J,by positivity,?_⟩
  intro T u q hT hlo hhi hsep
  have hL : 1 ≤ Real.log (T+3) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hJu : (9+2*∑' k, mangoldtSquareCoeff k)*(1+1/u) ≤ J := by
    dsimp [J]
    gcongr
  apply (h T u q hT (ha.trans_le hlo) hhi hsep).trans
  have hh := mul_le_mul hJu (show Real.log (T+3) ≤ (Real.log (T+3))^2 by nlinarith only [hL])
    (by linarith : 0 ≤ Real.log (T+3)) hJ
  linarith

/-- Uniform log-squared error at every height in an isolated compact band. -/
theorem exists_uniform_primePower_landau_bound {a b g : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hsep : ∀ u ∈ Set.Icc a b, ∀ k : ℕ, k ≠ q → mangoldtSquareCoeff k ≠ 0 →
      g ≤ |u - Real.log k|) :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 9 ≤ T → a ≤ u → u ≤ b →
      ‖landauSum T u + primePowerLandauKernel q 0 T u‖ ≤ C * (Real.log (T + 3)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_uniform_isolated_landau_bound (b := b) ha hg
  exact ⟨C, hC, fun T u hT hlo hhi => h T u q hT hlo hhi (hsep u ⟨hlo,hhi⟩)⟩

end RiemannResearch.Analysis.ActualZeroOrdinate
