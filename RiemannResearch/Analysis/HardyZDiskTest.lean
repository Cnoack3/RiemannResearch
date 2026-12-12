import RiemannResearch.Analysis.HardyZExactRecovery
import Mathlib.Analysis.Complex.Liouville

/-!
# A scale-invariant Cauchy test for the raw zeta detector

Use three nested disks. All estimates are relative to the sum of the
two endpoint magnitudes. No absolute lower bound on a simple slope enters.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ hasDerivAt_zeta_sline)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

open Metric
open Zeta23.XiPrime (hasDerivAt_sline)

private theorem disk_step {f : ℂ → ℂ} {p : ℂ} {r R C : ℝ}
    (hr : 0 < r) (ha : ∀ z, dist z p ≤ R + r → AnalyticAt ℂ f z)
    (hc : ∀ z, dist z p ≤ R + r → ‖f z‖ ≤ C) (x : ℂ) (hx : dist x p ≤ R) :
    ‖deriv f x‖ ≤ C / r := by
  have hi {z : ℂ} (hz : dist z x ≤ r) : dist z p ≤ R + r :=
    (dist_triangle z x p).trans (by linarith)
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · constructor
    · exact fun z hz => (ha z (hi (mem_ball.mp hz).le)).differentiableAt.differentiableWithinAt
    · intro z hz
      have he := closure_ball_subset_closedBall hz
      exact (ha z (hi (mem_closedBall.mp he))).continuousAt.continuousWithinAt
  · exact fun z hz => hc z (hi (mem_sphere.mp hz).le)

/-- Cauchy three times, with the radii kept explicit. -/
theorem disk_third {f : ℂ → ℂ} {p : ℂ} {r C : ℝ}
    (hr : 0 < r) (ha : ∀ z, dist z p ≤ 3 * r → AnalyticAt ℂ f z)
    (hc : ∀ z, dist z p ≤ 3 * r → ‖f z‖ ≤ C) :
    ‖deriv (deriv (deriv f)) p‖ ≤ C / r / r / r := by
  have h₁ := disk_step (f := f) (R := 2 * r) (p := p) (C := C) hr
    (fun z hz => ha z (by linarith)) (fun z hz => hc z (by linarith))
  have h₂ := disk_step (f := deriv f) (R := r) (p := p) (C := C / r) hr
    (fun z hz => (ha z (by linarith)).deriv) (fun z hz => h₁ z (by linarith))
  exact disk_step (f := deriv (deriv f)) (R := 0) (p := p) (C := C / r / r) hr
    (fun z hz => (ha z (by linarith)).deriv.deriv) (fun z hz => h₂ z (by linarith))
    p (by simp)

private theorem sline_analytic (t : ℝ) : AnalyticAt ℂ riemannZeta (sline t) := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (sline_ne_one t))

theorem raw_third_norm (t : ℝ) :
    ‖raw.z t‖ = ‖deriv (deriv (deriv riemannZeta)) (sline t)‖ := by
  have he : raw.v = fun s => deriv riemannZeta (sline s) * Complex.I := funext raw_slope
  have hw : raw.w = fun s =>
      deriv (deriv riemannZeta) (sline s) * Complex.I * Complex.I := by
    funext s
    have hh := raw.dv s
    rw [he] at hh
    exact hh.unique ((((sline_analytic s).deriv.differentiableAt.hasDerivAt.comp s
      (hasDerivAt_sline s))).mul_const Complex.I)
  have hz := raw.dw t
  rw [hw] at hz
  have hu := hz.unique ((((sline_analytic t).deriv.deriv.differentiableAt.hasDerivAt.comp t
    (hasDerivAt_sline t)).mul_const Complex.I).mul_const Complex.I)
  rw [hu]
  simp only [norm_mul, Complex.norm_I, mul_one]

/-- A sufficient disk estimate along the cell. Strictness in the
third-derivative trigger has slack by a factor of two. -/
theorem raw_hit_disk {a b : ℝ} (hab : a < b) (hp : pulse a b = 1)
    (hx : 0 < ‖raw.F a‖ + ‖raw.F b‖)
    (ha : ∀ t ∈ Icc a b, ∀ z : ℂ, dist z (sline t) ≤ 12 * (b - a) → z ≠ 1)
    (hc : ∀ t ∈ Icc a b, ∀ z : ℂ, dist z (sline t) ≤ 12 * (b - a) →
      ‖riemannZeta z‖ ≤ 64 * (‖raw.F a‖ + ‖raw.F b‖)) :
    raw.hit a b = 1 := by
  let X := ‖raw.F a‖ + ‖raw.F b‖
  let r := 4 * (b - a)
  have h₀ := sub_pos.mpr hab
  have hr : 0 < r := by unfold r; positivity
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt
  have hv : (∫ t in a..b, ‖raw.z t‖) ≤ ∫ _ in a..b, 64 * X / r / r / r := by
    apply intervalIntegral.integral_mono_on hab.le (raw.continuous.norm.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b)
    intro t ht
    change ‖raw.z t‖ ≤ 64 * X / r / r / r
    rw [raw_third_norm]
    exact disk_third hr
      (fun z hz => hd.analyticAt (isOpen_compl_singleton.mem_nhds
        (ha t ht z (by unfold r at hz; linarith))))
      (fun z hz => hc t ht z (by unfold r at hz; linarith))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hv
  apply raw.hit_of_sum hp
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv (sq_nonneg (b - a)))
  have he : (b - a) ^ 2 * ((b - a) * (64 * X / r / r / r)) = X := by
    unfold r
    field_simp
    <;> ring
  rw [he]
  unfold X
  linarith

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.disk_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms disk_third

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.raw_third_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_third_norm

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.raw_hit_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_hit_disk

end RiemannResearch.Analysis.CriticalSignDetector
