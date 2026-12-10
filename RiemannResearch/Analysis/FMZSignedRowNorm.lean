import RiemannResearch.Analysis.FourierWeightedDuality
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.ActualPrimeTorusFMZInterpolation
import RiemannResearch.Analysis.ActualZeroCountUpper

/-!
# Exact weighted norm of the actual signed FMZ error

The centered ordinate coefficient and its arithmetic bias are subtracted
before taking the square. The weighted unit ball has a maximizing test
at every positive height. Source: the signed-norm identity in the
quantitative FMZ endpoint note.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate

def signedMode (T u : ℝ) : ℂ := ordinateMode T u - mainMode u

def signedError {ι : Type*} (T : ℝ) (v : ι → ℝ) (a : ι → ℂ) : ℂ :=
  ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a v ρ.im) / (T : ℂ) -
    ∑' k, a k * mainMode (v k)

theorem norm_mainMode_le (u : ℝ) : ‖mainMode u‖ ≤ 1 / (Real.pi * Real.exp 1) := by
  have hp (x : ℝ) (hx : 0 < x) : |positiveMain x| ≤ 1 / (Real.pi * Real.exp 1) := by
    classical
    unfold positiveMain
    split_ifs with h
    · have hn : 1 < h.choose := by
        by_contra! hle
        have he := h.choose_spec
        rcases (by omega : h.choose = 0 ∨ h.choose = 1) with hz | hz <;> simp [hz] at he <;> linarith
      rw [abs_neg, abs_of_nonneg (rationalLandauMain_nonneg _ _)]
      exact rationalLandauMain_le_exp_constant (by decide) hn
    · simp only [abs_zero]
      positivity
  by_cases hz : u = 0
  · simp [mainMode, orient, hz] <;> positivity
  · have h := hp |u| (abs_pos.mpr hz)
    by_cases hu : 0 < u <;>
      simpa [mainMode, orient, hz, hu, Complex.norm_real, Real.norm_eq_abs] using h

theorem norm_ordinateMode_le {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ‖ordinateMode T u‖ ≤ (Ncount 0 T : ℝ) / T := by
  by_cases hu : u = 0
  · simp [hu, ordinateMode, orient, div_nonneg (Nat.cast_nonneg _) hT.le]
  rw [ordinateMode_eq, if_neg hu, sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hT]
  exact div_le_div_of_nonneg_right (norm_ordinateSum_le_count T u) hT.le

theorem signedError_eq_tsum {ι : Type*} {T : ℝ} (hT : 0 < T) (v : ι → ℝ) (a : ι → ℂ)
    (ha : Summable fun k => ‖a k‖) : signedError T v a = ∑' k, a k * signedMode T (v k) := by
  have ho : Summable (fun k => a k * ordinateMode T (v k)) := by
    apply (ha.mul_right ((Ncount 0 T : ℝ) / T)).of_norm_bounded
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_ordinateMode_le hT _) (norm_nonneg _)
  have hm : Summable (fun k => a k * mainMode (v k)) := by
    apply (ha.mul_right (1 / (Real.pi * Real.exp 1))).of_norm_bounded
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_mainMode_le _) (norm_nonneg _)
  rw [signedError, centeredOrbitTest_exchange a v ha T, ← ho.tsum_sub hm]
  exact tsum_congr (fun k => (mul_sub ..).symm)

theorem summable_signed_dual {ι : Type*} {T : ℝ} (hT : 0 < T) (v : ι → ℝ)
    (w : ι → ℝ) (hw : ∀ k, 0 < w k) (hinv : Summable fun k => (w k)⁻¹) :
    Summable fun k => ‖signedMode T (v k)‖ ^ 2 / w k := by
  let B := (Ncount 0 T : ℝ) / T + 1 / (Real.pi * Real.exp 1)
  apply (hinv.mul_left (B ^ 2)).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hw k).le), div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (hw k).le)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add (norm_ordinateMode_le hT _) (norm_mainMode_le _))

/-- The largest signed error among all tests of squared energy at most one.
The coefficient weight can depend on the frequency and need not be radial. -/
theorem isGreatest_signedError {ι : Type*} {T : ℝ} (hT : 0 < T) (v : ι → ℝ)
    (w : ι → ℝ) (hw : ∀ k, 0 < w k) (hinv : Summable fun k => (w k)⁻¹) :
    IsGreatest {r : ℝ | ∃ a : ι → ℂ, (Summable fun k => ‖a k‖ ^ 2 * w k) ∧
      (∑' k, ‖a k‖ ^ 2 * w k) ≤ 1 ∧ ‖signedError T v a‖ = r}
      (Real.sqrt (∑' k, ‖signedMode T (v k)‖ ^ 2 / w k)) := by
  have hex (a : ι → ℂ) (ha : Summable fun k => ‖a k‖ ^ 2 * w k) :
      signedError T v a = ∑' k, a k * signedMode T (v k) := by
    apply signedError_eq_tsum hT
    simpa using summable_norm_mul_of_weighted_energy a (fun _ => 1) w hw ha
      (by simpa [one_div] using hinv)
  have hset : {r : ℝ | ∃ a : ι → ℂ, (Summable fun k => ‖a k‖ ^ 2 * w k) ∧
      (∑' k, ‖a k‖ ^ 2 * w k) ≤ 1 ∧ ‖signedError T v a‖ = r} =
      unitPairingValues (fun k => signedMode T (v k)) w := by
    ext r
    constructor <;> rintro ⟨a, ha, he, hr⟩ <;> refine ⟨a, ha, he, ?_⟩
    · rwa [hex a ha] at hr
    · rwa [hex a ha]
  rw [hset]
  exact isGreatest_unitPairingValues _ w hw (summable_signed_dual hT v w hw hinv)

end RiemannResearch.Analysis.GeneralFrequencyFMZ
