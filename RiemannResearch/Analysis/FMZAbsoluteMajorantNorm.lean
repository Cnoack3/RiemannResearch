import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FourierWeightedDuality

/-!
# Exact norm of the absolute FMZ majorant

The absolute multiplier attains the square root of its weighted dual sum.
The signed row has its own exact norm in FMZSignedRowNorm.
-/

noncomputable section
open Filter RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint

def absoluteUnitValues {ι : Type* } (q w : ι → ℝ) : Set ℝ :=
  {r | ∃ a : ι → ℂ, (Summable fun k => ‖a k‖ ^ 2 * w k) ∧
    (∑' k, ‖a k‖ ^ 2 * w k) ≤ 1 ∧ (∑' k, ‖a k‖ * q k) = r}

theorem isGreatest_absoluteUnitValues {ι : Type* } (q w : ι → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hw : ∀ k, 0 < w k) (hs : Summable fun k => (q k) ^ 2 / w k) :
    IsGreatest (absoluteUnitValues q w) (Real.sqrt (∑' k, (q k) ^ 2 / w k)) := by
  let z := fun k => (q k : ℂ)
  have hnorm k : ‖z k‖ = q k := by
    change ‖(q k : ℂ)‖ = q k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq k)]
  have hsz : Summable fun k => ‖z k‖ ^ 2 / w k := by simpa only [hnorm] using hs
  obtain ⟨a, ha, hu, hv⟩ := (isGreatest_unitPairingValues z w hw hsz).1
  simp only [hnorm] at hv
  have upper (a : ι → ℂ) (ha : Summable fun k => ‖a k‖ ^ 2 * w k)
      (hu : (∑' k, ‖a k‖ ^ 2 * w k) ≤ 1) :
      (∑' k, ‖a k‖ * q k) ≤ Real.sqrt (∑' k, (q k) ^ 2 / w k) := by
    have hh := weighted_tsum_bound (fun k => ‖a k‖) q w hw
      (fun k => mul_nonneg (norm_nonneg _) (hq k)) ha hs
    have hE : Real.sqrt (∑' k, ‖a k‖ ^ 2 * w k) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu
    exact hh.trans ((mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _)).trans_eq (one_mul _))
  constructor
  · refine ⟨a, ha, hu, le_antisymm (upper a ha hu) ?_⟩
    rw [← hv]
    have hab := summable_norm_mul_of_weighted_energy a z w hw ha hsz
    simp only [hnorm] at hab
    exact tsum_of_norm_bounded hab.hasSum (fun k => by rw [norm_mul, hnorm])
  · rintro r ⟨a, ha, hu, rfl⟩
    exact upper a ha hu

/-- The two-cutoff majorant has its exact norm at every positive logarithmic
height, for every cutoff and every weight above the critical one. -/
theorem isGreatest_absolute_majorant {d : ℕ} (v : Mode d → ℝ) (w : Mode d → ℝ)
    {M L J : ℝ} (hM : 0 ≤ M) (hL : 0 < L) (hv : ∀ k, |v k| ≤ M * ‖k‖)
    (hw : ∀ k, 1 ≤ w k) :
    IsGreatest (absoluteUnitValues (majorantMode v L J) (fun k => weight k * w k))
      (Real.sqrt (∑' k, (majorantMode v L J k) ^ 2 / (weight k * w k))) := by
  have hw' (k) := mul_pos (weight_pos k) (zero_lt_one.trans_le (hw k))
  let B := L⁻¹ + (M * J) ^ 2 / L + L
  have hq (k : Mode d) : 0 ≤ majorantMode v L J k := by
    unfold majorantMode; split_ifs <;> positivity
  have hqB (k : Mode d) : majorantMode v L J k ≤ B := by
    by_cases hj : ‖k‖ ≤ J
    · have h := mul_self_le_mul_self (abs_nonneg _) ((hv k).trans
        (mul_le_mul_of_nonneg_left hj hM))
      have hs : (v k) ^ 2 ≤ (M * J) ^ 2 := by simpa only [← sq, sq_abs] using h
      simp only [majorantMode, hj, if_true, B]
      linarith [div_le_div_of_nonneg_right hs hL.le]
    · simp only [majorantMode, hj, if_false, B]
      linarith [div_nonneg (sq_nonneg (M * J)) hL.le]
  have hInv : Summable (fun k : Mode d => (majorantMode v L J k) ^ 2 / (weight k * w k)) := by
    apply ((inverse_summable d).mul_left (B ^ 2)).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hw' k).le)]
    calc
      _ ≤ B ^ 2 / (weight k * w k) := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (hq k) (hqB k) 2) (hw' k).le
      _ ≤ B ^ 2 / weight k := div_le_div_of_nonneg_left (sq_nonneg _) (weight_pos k)
        (le_mul_of_one_le_right (weight_pos k).le (hw k))
      _ = _ := div_eq_mul_inv ..
  exact isGreatest_absoluteUnitValues _ _ hq hw' hInv

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
