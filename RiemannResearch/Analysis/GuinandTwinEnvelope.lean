import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.PrimeParetoInversion
import RiemannResearch.RH.WeilExplicitFormula.Poisson.PaperFT
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega

/-!
# A summable majorant for the degree-one Pareto loss

Source: the localized weights of GuinandTwinBand.pdf, equations (1) and (2).
The Fourier estimate here pays the quadratic loss from both weights together.
It needs no lower bound on the number of prime pairs.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped ContDiff
namespace RiemannResearch.Analysis.GuinandTwinBand
open ActualZeroOrdinate CalibratedTwins LocalizedTwins

def q (X : ℕ) (t : ℝ) : ℝ :=
  1 + ((t - 3 * height X / 2) / (8 * (X : ℝ)))^2

theorem q_pos (X : ℕ) (t : ℝ) : 0 < q X t := by unfold q; positivity

def scale (X : ℕ) (A : ℝ) : ℝ :=
  2 * Real.sqrt X * (width X * A) / Real.log X

theorem strip_bound {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, |z.im| ≤ 1 →
      ‖paperFT φ z‖ * (1 + z.re^2)^2 ≤ A := by
  obtain ⟨B,hB,hb⟩ := sixth hf hs
  let L := Real.exp 1 * ∫ u, ‖φ u‖
  have hL : 0 ≤ L := mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun u => norm_nonneg _))
  refine ⟨4 * (B + L + 1), by positivity, ?_⟩
  intro z hz
  have h := Complex.abs_re_le_norm z
  have h2 : z.re^2 ≤ ‖z‖^2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  rcases le_total ‖z‖ 1 with hu | hu
  · have he := norm_paperFT_le
      (hf.continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_of_support_subset_abs hs)) hs z
    rw [mul_one] at he
    have ha : ‖paperFT φ z‖ ≤ L := he.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz)
        (integral_nonneg (fun u => norm_nonneg _)))
    have hs' : (1 + z.re ^ 2) ^ 2 ≤ (2 : ℝ)^2 := by
      gcongr
      nlinarith [norm_nonneg z]
    linarith [mul_le_mul ha hs' (sq_nonneg _) hL]
  · have h3 : 1 + z.re ^ 2 ≤ 2 * ‖z‖ ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr hu)]
    calc
      _ ≤ ‖paperFT φ z‖ * (2 * ‖z‖ ^ 3)^2 := by gcongr
      _ = 4 * (‖paperFT φ z‖ * ‖z‖^6) := by ring
      _ ≤ _ := by linarith [hb z hz]

theorem wave_bound (rh : RiemannHypothesis) {φ : ℝ → ℂ} {A : ℝ}
    (ha : 0 < A) (hb : ∀ z : ℂ, |z.im| ≤ 1 → ‖paperFT φ z‖ * (1 + z.re^2)^2 ≤ A)
    {X n : ℕ} (hx : 2 ≤ X) (hl : X < n) (hu : n ≤ 2 * X + 2)
    (i : Copies (2 * height X)) :
    |wave (height X) (kernel φ X) n i / Real.log n| *
      q X (copyOrdinate (2 * height X) i)^2 ≤ scale X A := by
  have hx' : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have hn : (X : ℝ) < n := by exact_mod_cast hl
  have hn0 : 0 < (n : ℝ) := by linarith
  have hw : 0 < width X := by unfold width; positivity
  have hw1 : width X ≤ 1 := (div_le_iff₀ (by positivity : 0 < 8 * (X : ℝ))).mpr (by linarith)
  have hlog := Real.log_pos (show (1:ℝ) < X by linarith)
  have hlogn := Real.log_le_log hx0 hn.le
  rw [abs_div, abs_of_pos (hlog.trans_le hlogn), div_mul_eq_mul_div, scale]
  refine div_le_div₀ (by positivity) ?_ hlog hlogn
  let s := i.1.val
  have hs : s.re = 1 / 2 := RH_implies_on_line rh (mem_cutoff.mp i.1.property).1
  let z := -Complex.I * (width X : ℂ) * (s - (3 * (height X : ℂ) / 2) * Complex.I)
  have hz : |z.im| ≤ 1 := by
    have e : z.im = -(width X * s.re) := by simp [z, Complex.mul_im, Complex.mul_re]
    rw [e, hs, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  have hq : q X (copyOrdinate (2 * height X) i) = 1 + z.re^2 := by
    have e : z.re = width X * (s.im - 3 * height X / 2) := by
      simp [z, Complex.mul_im, Complex.mul_re]
    rw [q, e, width, div_mul_eq_mul_div, one_mul]
    rfl
  have hp : ‖(n : ℂ) ^ s‖ ≤ 2 * Real.sqrt X := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, hs,
      ← Real.sqrt_eq_rpow]
    have hn' : (n : ℝ) ≤ 4 * X := by exact_mod_cast (show n ≤ 4 * X by omega)
    nlinarith [Real.sq_sqrt hn0.le, Real.sq_sqrt hx0.le, Real.sqrt_nonneg (X : ℝ),
      Real.sqrt_nonneg (n : ℝ)]
  rw [hq, wave]
  split
  · rw [abs_neg]
    refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (sq_nonneg _)).trans ?_
    change ‖(n : ℂ) ^ s * ((width X : ℂ) * paperFT φ z)‖ * _ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    calc
      _ = ‖(n : ℂ)^s‖ * (width X * (‖paperFT φ z‖ * (1 + z.re^2)^2)) := by ring
      _ ≤ _ := by gcongr; exact hb z hz
  · rw [abs_zero, zero_mul]
    positivity

private theorem loss_bound {X : ℕ} (hx : 0 < (X : ℝ)) (s t : ℝ) :
    |PrimePareto.phaseLoss 1 (height X) (s - t)| ≤
      128 * q X s * q X t / (X : ℝ)^2 := by
  have ht : 0 < height X := by unfold height; positivity
  rw [PrimePareto.phaseLoss_eq one_ne_zero ht, PrimePareto.transform,
    abs_of_nonneg (by positivity)]
  have he : (s - t)^2 ≤ 128 * q X s * q X t * (X : ℝ)^2 := by
    let a := (s - 3 * height X / 2) / (8 * (X : ℝ))
    let b := (t - 3 * height X / 2) / (8 * (X : ℝ))
    have hab : (a-b)^2 ≤ 2 * (1+a^2) * (1+b^2) := by
      nlinarith [sq_nonneg (a+b), sq_nonneg (a*b)]
    calc
      _ = (a-b)^2 * (8*(X:ℝ))^2 := by
        rw [← mul_pow, show (a - b) * (8 * (X : ℝ)) = s - t by
          unfold a b
          rw [sub_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
          ring]
      _ ≤ 2 * (1+a^2) * (1+b^2) * (8*(X:ℝ))^2 := by gcongr
      _ = _ := by unfold a b q; ring
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (height X)^2)
    (le_add_of_nonneg_right (sq_nonneg (s-t)))).trans ?_
  rw [height, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (128 * q X s * q X t * (X : ℝ)^2) * (X : ℝ)^2 :=
        mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by ring

/-- Bound a single signed pair without any independence or simplicity input. -/
theorem pair_bound {X : ℕ} (hx : 0 < (X : ℝ)) {s t w v L : ℝ}
    (hw : |w| * q X s ^ 2 ≤ L) (hv : |v| * q X t ^ 2 ≤ L) :
    |w * v * PrimePareto.phaseLoss 1 (height X) (s - t)| ≤
      (128 * L ^ 2 / (X : ℝ)^2) * (1 / q X s) * (1 / q X t) := by
  have hs := q_pos X s
  have ht := q_pos X t
  have hL := (show 0 ≤ |w| * q X s ^ 2 by positivity).trans hw
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (L / q X s ^ 2) * (L / q X t ^ 2) * (128 * q X s * q X t / (X : ℝ)^2) :=
      mul_le_mul (mul_le_mul ((le_div_iff₀ (by positivity)).mpr hw)
        ((le_div_iff₀ (by positivity)).mpr hv) (abs_nonneg _) (by positivity))
          (loss_bound hx s t) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem pair_sum_bound {ι : Type*} [Fintype ι] {X : ℕ} (hx : 0 < (X : ℝ))
    (t w v : ι → ℝ) {L : ℝ}
    (hw : ∀ i, |w i| * q X (t i) ^ 2 ≤ L) (hv : ∀ i, |v i| * q X (t i) ^ 2 ≤ L) :
    |∑ i, ∑ j, w i * v j * PrimePareto.phaseLoss 1 (height X) (t i - t j)| ≤
      (128 * L ^ 2 / (X : ℝ)^2) * (∑ i, 1 / q X (t i))^2 := by
  rw [pow_two (∑ i, _), ← mul_assoc, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_right_comm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact pair_bound hx (hw i) (hv j)

end RiemannResearch.Analysis.GuinandTwinBand
