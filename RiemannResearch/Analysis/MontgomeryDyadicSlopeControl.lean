import RiemannResearch.Analysis.MontgomeryWindowTranslationLoss
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ActualZeroWindowVariance
import Mathlib.Tactic

/-!
# Dyadic control of the one-sided slopes at a gap endpoint

The bound for a secant through x doubles by an exact translation
identity. We keep its entire squared loss, then use its sign. The
normalised errors at successive dyadic widths are paid for by the
decrease of a single nonnegative quantity. No differentiability of
the finite counting function is assumed at the endpoints.
-/

noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroWindowVariance MontgomeryPrimeTrace

def gapWidth (a : ℝ) (n : ℕ) : ℝ := a * (2:ℝ)^n

@[simp] theorem gapWidth_zero (a : ℝ) : gapWidth a 0 = a := by simp [gapWidth]

theorem gapWidth_succ (a : ℝ) (n : ℕ) : gapWidth a (n+1) = 2*gapWidth a n := by
  unfold gapWidth
  rw [pow_succ]
  ring

theorem gapWidth_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < gapWidth a n := by
  unfold gapWidth
  positivity

def windowRatio (T r : ℝ) := unfoldedWindowEnergy T r / r^2

theorem energy_zero_full (T : ℝ) : unfoldedWindowEnergy T 0 = 0 := by
  have hz (x : ℝ) : max (-|x|) 0 = 0 := max_eq_right (by simp)
  simp only [unfoldedWindowEnergy,actualPhysicalTriangleEnergy,zero_div,zero_sub,
    hz,Finset.sum_const_zero]

theorem windowRatio_nonneg {T : ℝ} (ht : 1 < T) (r : ℝ) : 0 ≤ windowRatio T r :=
  div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    le_max_right _ _) (zero_lt_one.trans ht).le) (sq_nonneg _)

theorem windowRatio_drop {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    windowRatio T r - windowRatio T (2*r) = windowLoss T r r / (2*r)^2 := by
  rw [windowLoss_eq ht hr.le le_rfl,sub_self,energy_zero_full,← two_mul]
  unfold windowRatio
  field_simp
  ring

theorem windowRatio_double {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    windowRatio T (2*r) ≤ windowRatio T r := by
  apply sub_nonneg.mp
  rw [windowRatio_drop ht hr]
  exact div_nonneg (windowLoss_nonneg ht _ _) (sq_nonneg _)

/-- Twice the sharp right-continuous count with the tie mass restored. -/
def rightGapSlope (T x : ℝ) := normalizedOrdinateCollision T + 2*positiveGapMass T x

def leftSlack (T x h : ℝ) := h*rightGapSlope T x -
    (unfoldedWindowEnergy T x - unfoldedWindowEnergy T (x-h))

def rightSlack (T x h : ℝ) := unfoldedWindowEnergy T (x+h) -
    unfoldedWindowEnergy T x - h*rightGapSlope T x

theorem gapSlacks_nonneg {T x h : ℝ} (ht : 1 < T) (hh : 0 < h) (hx : h ≤ x) :
    0 ≤ leftSlack T x h ∧ 0 ≤ rightSlack T x h := by
  have hl := (unfoldedWindowEnergy_secant_bounds ht (sub_nonneg.mpr hx)
    (show x-h < x by linarith)).2
  have hu := (unfoldedWindowEnergy_secant_bounds ht (hh.le.trans hx)
    (show x < x+h by linarith)).1
  rw [sub_sub_cancel] at hl
  rw [add_sub_cancel_left] at hu
  unfold leftSlack rightSlack rightGapSlope normalizedOrdinateCollision
  constructor
  · linarith only [(div_le_iff₀ hh).mp hl]
  · linarith only [(le_div_iff₀ hh).mp hu]

theorem gapSlacks_sum {T x h : ℝ} (ht : 1 < T) (hh : 0 ≤ h) (hx : h ≤ x) :
    leftSlack T x h + rightSlack T x h + windowLoss T x h =
      2*unfoldedWindowEnergy T h := by
  rw [windowLoss_eq ht hh hx]
  unfold leftSlack rightSlack
  ring

theorem gapSlacks_double {T x h : ℝ} (ht : 1 < T) (hh : 0 ≤ h) (hx : 2 * h ≤ x) :
    leftSlack T x (2*h) + windowLoss T (x-h) h =
        2*leftSlack T x h + 2*unfoldedWindowEnergy T h ∧
    rightSlack T x (2*h) + windowLoss T (x+h) h =
        2*rightSlack T x h + 2*unfoldedWindowEnergy T h := by
  rw [windowLoss_eq ht hh (show h ≤ x-h by linarith),
    windowLoss_eq ht hh (show h ≤ x+h by linarith),sub_add_cancel,add_sub_cancel_right,
    show x-h-h=x-2*h by ring,show x+h+h=x+2*h by ring]
  unfold leftSlack rightSlack
  constructor <;> ring

def slopeAllowance (T a : ℝ) : ℕ → ℝ
  | 0 => 2*windowRatio T a
  | n+1 => (slopeAllowance T a n + windowRatio T (gapWidth a n))/2

theorem slopeAllowance_ge {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (n : ℕ) :
    windowRatio T (gapWidth a n) ≤ slopeAllowance T a n := by
  induction n with
  | zero =>
    rw [gapWidth_zero,slopeAllowance]
    linarith only [windowRatio_nonneg ht a]
  | succ n ih =>
    rw [gapWidth_succ,slopeAllowance]
    linarith only [ih,windowRatio_double ht (gapWidth_pos ha n)]

theorem gapSlacks_le {T a x : ℝ} (ht : 1 < T) (ha : 0 < a) (n : ℕ)
    (hx : gapWidth a n ≤ x) :
    leftSlack T x (gapWidth a n) ≤ (gapWidth a n)^2*slopeAllowance T a n ∧
    rightSlack T x (gapWidth a n) ≤ (gapWidth a n)^2*slopeAllowance T a n := by
  induction n with
  | zero =>
    rw [gapWidth_zero] at hx
    rw [gapWidth_zero,slopeAllowance,windowRatio,
      show a^2*(2*(unfoldedWindowEnergy T a/a^2))=2*unfoldedWindowEnergy T a by field_simp]
    obtain ⟨hl,hr⟩ := gapSlacks_nonneg ht ha hx
    constructor <;> linarith only [hl,hr,gapSlacks_sum ht ha.le hx,windowLoss_nonneg ht x a]
  | succ n ih =>
    rw [gapWidth_succ] at hx
    have hh := gapWidth_pos ha n
    obtain ⟨hl,hr⟩ := ih (by linarith)
    obtain ⟨el,er⟩ := gapSlacks_double ht hh.le hx
    rw [gapWidth_succ,slopeAllowance,
      show (2*gapWidth a n)^2*((slopeAllowance T a n + windowRatio T (gapWidth a n))/2) =
        2*((gapWidth a n)^2*slopeAllowance T a n)+2*unfoldedWindowEnergy T (gapWidth a n) by
          unfold windowRatio
          field_simp]
    constructor
    · linarith only [hl,el,windowLoss_nonneg ht (x-gapWidth a n) (gapWidth a n)]
    · linarith only [hr,er,windowLoss_nonneg ht (x+gapWidth a n) (gapWidth a n)]

def slopeReserve (T a : ℝ) (n : ℕ) := slopeAllowance T a n + windowRatio T (gapWidth a n)

theorem slopeReserve_bounds {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (n : ℕ) :
    0 ≤ slopeReserve T a (n+1) ∧ slopeReserve T a (n+1) ≤ slopeReserve T a n := by
  have h := slopeAllowance_ge ht ha n
  have hd := windowRatio_double ht (gapWidth_pos ha n)
  unfold slopeReserve
  rw [slopeAllowance,gapWidth_succ]
  constructor <;> linarith only [h,hd,windowRatio_nonneg ht (gapWidth a n),
    windowRatio_nonneg ht (2*gapWidth a n)]

theorem sharpSlope_deviation {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (n : ℕ) :
    |rightGapSlope T (gapWidth a n) / (2*gapWidth a n) - windowRatio T (gapWidth a (n+1))| ≤
      slopeReserve T a n - slopeReserve T a (n+1) := by
  have hh := gapWidth_pos ha n
  obtain ⟨hl,hr⟩ := gapSlacks_le ht ha n (le_refl (gapWidth a n))
  rw [leftSlack,sub_self,energy_zero_full] at hl
  rw [rightSlack,← two_mul] at hr
  rw [mul_comm (2:ℝ) (gapWidth a n)] at hr
  unfold slopeReserve
  rw [slopeAllowance,gapWidth_succ,abs_le]
  unfold windowRatio
  constructor <;> field_simp <;> linarith only [hl,hr]

end RiemannResearch.Analysis.MontgomeryPositiveGap
