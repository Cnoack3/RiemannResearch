import RiemannResearch.Analysis.FMZWeightedRow
import RiemannResearch.Analysis.FMZOrdinateBlock

/-!
# A real orbit test attains the signed FMZ operator norm

At each height the normalized conjugate row has Hermitian Fourier
coefficients for every even weight. Its centered orbit test is real at
every time, and its signed statistic is the nonnegative dual norm.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate ZeroOrdinate

theorem signedMode_neg (T u : ℝ) : signedMode T (-u) = star (signedMode T u) := by
  rcases lt_trichotomy u 0 with h|rfl|h
  · have hp := neg_pos.mpr h
    simp [signedMode, ordinateMode, mainMode, orient, abs_neg, h.ne, hp.ne', hp, not_lt_of_gt h]
  · simp [signedMode, ordinateMode, mainMode, orient]
  · have hn := neg_lt_zero.mpr h
    simp [signedMode, ordinateMode, mainMode, orient, abs_neg, h.ne', hn.ne, h, not_lt_of_gt hn]

theorem centeredOrbitTest_real {d : ℕ} (a : Mode d → ℂ) (v : Mode d →+ ℝ)
    (ha : ∀ k, a (-k) = star (a k)) (t : ℝ) :
    star (centeredOrbitTest a v t) = centeredOrbitTest a v t := by
  let f := fun k : Mode d => if v k = 0 then (0 : ℂ) else a k * phase (v k) t
  have h (k : Mode d) : star (f k) = f (-k) := by
    by_cases hv : v k = 0 <;> simp [f, hv, ha, phase_neg, mul_comm]
  change star (∑' k, f k) = ∑' k, f k
  rw [tsum_star]
  exact (tsum_congr h).trans ((Equiv.neg (Mode d)).tsum_eq f)

def signedMaximizer {d : ℕ} (T : ℝ) (v : Mode d → ℝ) (w : Mode d → ℝ) (k : Mode d) : ℂ :=
  dualWitness (fun j => signedMode T (v j)) w k / (Real.sqrt (rowMass T v w) : ℂ)

theorem signedMaximizer_hermitian {d : ℕ} (T : ℝ) (v : Mode d →+ ℝ)
    (w : Mode d → ℝ) (hw : ∀ k, w (-k) = w k) (k : Mode d) :
    signedMaximizer T v w (-k) = star (signedMaximizer T v w k) := by
  simp [signedMaximizer, dualWitness, signedMode_neg, hw]

theorem signedMaximizer_attains {d : ℕ} {T : ℝ} (hT : 0 < T) (v : Mode d → ℝ)
    (w : Mode d → ℝ) (hw : ∀ k, 0 < w k) (hi : Summable (fun k => (w k)⁻¹)) :
    let a := signedMaximizer T v w
    (Summable fun k => ‖a k‖ ^ 2 * w k) ∧ (∑' k, ‖a k‖ ^ 2 * w k) ≤ 1 ∧
      signedError T v a = (Real.sqrt (rowMass T v w) : ℂ) := by
  let z := fun k => signedMode T (v k)
  let D := rowMass T v w
  let V := Real.sqrt D
  let a := signedMaximizer T v w
  have hD : 0 ≤ D := tsum_nonneg fun k => div_nonneg (sq_nonneg _) (hw k).le
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hV2 : V ^ 2 = D := Real.sq_sqrt hD
  have hdual := summable_signed_dual hT v w hw hi
  have hpoint (k : Mode d) : ‖a k‖ ^ 2 * w k = (‖z k‖ ^ 2 / w k) / V ^ 2 := by
    dsimp only [a, signedMaximizer]
    change ‖dualWitness z w k / (V : ℂ)‖ ^ 2 * w k = _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV, div_pow,
      ← dualWitness_energy z w hw k]
    ring
  have henergy : Summable (fun k => ‖a k‖ ^ 2 * w k) :=
    (hdual.div_const (V ^ 2)).congr (fun k => (hpoint k).symm)
  refine ⟨henergy, ?_, ?_⟩
  · change (∑' k, ‖a k‖ ^ 2 * w k) ≤ 1
    simp_rw [hpoint]
    rw [tsum_div_const]
    change D / V ^ 2 ≤ 1
    rw [hV2]
    by_cases hz : D = 0 <;> simp [hz]
  · have hmass := summable_norm_mul_of_weighted_energy a (fun _ => 1) w hw henergy
      (by simpa [one_div] using hi)
    rw [signedError_eq_tsum hT v a (by simpa using hmass)]
    change (∑' k, (dualWitness z w k / (V : ℂ)) * z k) = (V : ℂ)
    simp_rw [div_mul_eq_mul_div]
    rw [tsum_div_const, dualWitness_pair]
    change (D : ℂ) / (V : ℂ) = (V : ℂ)
    rw [← hV2, Complex.ofReal_pow]
    by_cases hz : V = 0 <;> simp [hz, pow_two]

/-- The complex norm is attained even after restricting to real-valued
centered orbit tests. This includes the zero signed row. -/
theorem isGreatest_real_orbit_signedError {d : ℕ} {T : ℝ} (hT : 0 < T) (v : Mode d →+ ℝ)
    (w : Mode d → ℝ) (hw : ∀ k, 0 < w k) (hi : Summable fun k => (w k)⁻¹)
    (heven : ∀ k, w (-k) = w k) :
    IsGreatest {r : ℝ | ∃ a : Mode d → ℂ, (∀ t, star (centeredOrbitTest a v t) = centeredOrbitTest a v t) ∧
      (Summable fun k => ‖a k‖ ^ 2 * w k) ∧ (∑' k, ‖a k‖ ^ 2 * w k) ≤ 1 ∧ ‖signedError T v a‖ = r}
      (Real.sqrt (rowMass T v w)) := by
  let a := signedMaximizer T v w
  obtain ⟨hs, hu, hv⟩ := signedMaximizer_attains hT v w hw hi
  refine ⟨⟨a, centeredOrbitTest_real a v (signedMaximizer_hermitian T v w heven), hs, hu, ?_⟩, ?_⟩
  · change ‖signedError T v (signedMaximizer T v w)‖ = _
    rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rintro r ⟨b, _, hs, hu, hb⟩
    exact (isGreatest_signedError hT v w hw hi).2 ⟨b, hs, hu, hb⟩

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
