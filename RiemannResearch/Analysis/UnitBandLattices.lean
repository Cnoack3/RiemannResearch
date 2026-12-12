import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lattice mixtures on the open frequency band

Spectral normalization and the replacement preserving band averages
from SPARSE_SIGN_BAND.md. These identities concern the comparison model,
not the zeta ordinates. The random construction is supplied on paper.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.UnitBandLattices

/-- The multiplicity weights n(n-1) of the uniform simplex marginals
cancel the mixing weights 1/(n(n-1)). -/
theorem mixture_density {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    HasSum (fun n : ℕ => (1-x)^n) (1/x) := by
  simpa [one_div] using hasSum_geometric_of_lt_one (sub_nonneg.mpr hx')
    (by linarith : 1-x < 1)

/-- The two complementary frequencies have the same distribution in
the conditioned four-part simplex. Multiplicity two squares the weight. -/
theorem replace_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Ω → ℝ) (B : ℝ → ℝ)
    (h : (∫ w, B (1 / 2 - A w) ∂μ) = ∫ w, B (A w) ∂μ) :
    (1/2:ℝ) * (4 * (∫ w, B (A w) ∂μ) + 4 * (∫ w, B (1 / 2 - A w) ∂μ)) =
      4 * (∫ w, B (A w) ∂μ) := by
  rw [h]; ring

/-- One positive harmonic. Its integral contributes exactly 1/k² of
the target since the test is zero outside the unit band. -/
theorem harmonic (H : ℝ → ℝ) (hs : ∀ t, 1 < t → H t = 0) {k : ℝ} (hk : 1 ≤ k) :
    (∫ x in (0:ℝ)..1, x * H (k*x)) = 1/k^2 * ∫ u in (0:ℝ)..1, u * H u := by
  have hp : 0 < k := by linarith
  let G (u : ℝ) := u * H u
  have he : (∫ u in (0:ℝ)..k, G u) = ∫ u in (0:ℝ)..1, G u := by
    rw [intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_of_le zero_le_one,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with u
    by_cases h : 1 < u
    · simp [Set.indicator_apply, G,hs u h]
    · simp [Set.indicator_apply, not_lt.mp h, (not_lt.mp h).trans hk]
  have e (x : ℝ) : x * H (k*x) = k⁻¹ * G (k*x) := by
    unfold G
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left G hp.ne',
    mul_zero, mul_one, he, smul_eq_mul]
  unfold G
  ring

/-- The weighting 6/π² makes the entire positive-frequency ramp exact. -/
theorem ramp (H : ℝ → ℝ) (hs : ∀ t, 1 < t → H t = 0) :
    HasSum (fun n : ℕ => (6/Real.pi^2) *
        (if n = 0 then 0 else ∫ x in (0:ℝ)..1, x * H (n*x)))
      (∫ u in (0:ℝ)..1, u * H u) := by
  have he (n : ℕ) :
      (if n = 0 then 0 else ∫ x in (0:ℝ)..1, x * H (n*x)) =
        1/(n:ℝ)^2 * ∫ u in (0:ℝ)..1, u * H u := by
    split
    · rename_i hn
      simp [hn]
    · rename_i hn
      exact harmonic H hs (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  simp_rw [he]
  have hp := (hasSum_zeta_two.mul_right (∫ u in (0:ℝ)..1, u * H u)).mul_left (6/Real.pi^2)
  rw [← mul_assoc, show 6 / Real.pi^2 * (Real.pi^2 / 6) = 1 by
    field_simp [Real.pi_ne_zero], one_mul] at hp
  exact hp

theorem double_component_weight :
    (6 / Real.pi^2) * (1 / ((4:ℝ)*3)) * (1 - 4 * (1/2:ℝ)^3) * (1/2) =
      1 / (8 * Real.pi^2) := by ring

/-- info: 'RiemannResearch.Analysis.UnitBandLattices.ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ramp

/-- info: 'RiemannResearch.Analysis.UnitBandLattices.double_component_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms double_component_weight

end RiemannResearch.Analysis.UnitBandLattices
