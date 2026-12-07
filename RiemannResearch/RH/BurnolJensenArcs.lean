import RiemannResearch.RH.BurnolRadialJensen
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rational arc certificates for Burnol's circle means

Source: the user-provided Burnol research agenda (7 December 2026).
The logarithm is integrated separately on each equal-angle arc. Isolated
zeros have measure zero on a positive-radius circle, so an upper bound
strictly below one retains its negative logarithmic contribution.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.RH.Burnol

/-- Endpoints of the equal-angle partition in radians. -/
def arcAngle (M i : ℕ) : ℝ := (i : ℝ) * (2 * Real.pi / M)

/-- The whole-arc norm enclosures are analytic. Their product comparison
and all amplitude bounds in the certificate are rational. -/
def RationalArcCertificate (r : ℝ) (u : ℚ) : Prop :=
  0 < u ∧ ∃ M : ℕ, 0 < M ∧ ∃ U : ℕ → ℚ,
    (∀ i < M, 0 < U i) ∧
    (∀ i < M, ∀ θ ∈ Icc (arcAngle M i) (arcAngle M (i+1)),
      ‖diskZeta (circleMap 0 r θ)‖ ≤ (U i : ℝ)) ∧
    (∏ i ∈ Finset.range M, U i) ≤ u ^ M

/-- The product certificate bounds the signed Jensen mean even with a zero
on an arc endpoint or in an arc interior. -/
theorem jensenMean_le_of_rationalArcCertificate {r : ℝ} {u : ℚ}
    (hr : 0 < r) (hr1 : r < 1) (hc : RationalArcCertificate r u) :
    jensenMean r ≤ Real.log (u : ℝ) := by
  obtain ⟨_, M, hM, U, hU, hbound, hprod⟩ := hc
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let δ := 2 * Real.pi / M
  let f := fun θ : ℝ => Real.log ‖diskZeta (circleMap 0 r θ)‖
  have hδ : 0 < δ := div_pos Real.two_pi_pos hMr
  have h0 : arcAngle M 0 = 0 := by simp [arcAngle]
  have hlast : arcAngle M M = 2 * Real.pi := by
    unfold arcAngle
    field_simp
  have hmono : Monotone (arcAngle M) := fun i j hij =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hδ.le
  have hrad : |r| < 1 := by rwa [abs_of_pos hr]
  have han := analyticOnNhd_diskZeta_closedBall hrad
  have hnh : ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) |r|), diskZeta z ≠ 0 := by
    apply codiscreteWithin_mono Metric.sphere_subset_closedBall
    apply (han.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall (0:ℂ) |r|).isPreconnected).resolve_left
    intro hz
    have hzero := hz (by simp : (0:ℂ) ∈ Metric.closedBall (0:ℂ) |r|)
    simp at hzero
  have hint : IntervalIntegrable f volume (arcAngle M 0) (arcAngle M M) := by
    rw [h0, hlast]
    exact (han.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hint' (i : ℕ) (hi : i < M) :
      IntervalIntegrable f volume (arcAngle M i) (arcAngle M (i+1)) := by
    apply hint.mono_set
    rw [uIcc_of_le (hmono (Nat.le_succ i)), uIcc_of_le (hmono (Nat.zero_le M))]
    exact Icc_subset_Icc (hmono (Nat.zero_le i)) (hmono hi)
  have hpiece (i : ℕ) (hi : i < M) :
      (∫ θ in arcAngle M i..arcAngle M (i+1), f θ) ≤ δ * Real.log (U i : ℝ) := by
    let A := Icc (arcAngle M i) (arcAngle M (i+1))
    have hne : ∀ᵐ θ ∂volume.restrict A, diskZeta (circleMap 0 r θ) ≠ 0 := by
      apply ae_restrict_le_codiscreteWithin measurableSet_Icc
      exact codiscreteWithin_mono (Set.subset_univ A) (circleMap_preimage_codiscrete hr.ne' hnh)
    calc
      _ ≤ ∫ _θ in arcAngle M i..arcAngle M (i+1), Real.log (U i : ℝ) := by
        apply intervalIntegral.integral_mono_ae_restrict (hmono (Nat.le_succ i))
          (hint' i hi) intervalIntegrable_const
        filter_upwards [hne, ae_restrict_mem (μ := volume) (s := A) measurableSet_Icc] with θ hz hθ
        exact Real.log_le_log (norm_pos_iff.mpr hz) (hbound i hi θ hθ)
      _ = δ * Real.log (U i : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        simp only [arcAngle, Nat.cast_add, Nat.cast_one, δ]
        ring
  have hp : (∏ i ∈ Finset.range M, (U i : ℝ)) ≤ (u : ℝ)^M := by exact_mod_cast hprod
  have hpos (i : ℕ) (hi : i ∈ Finset.range M) : (0:ℝ) < U i := by
    exact_mod_cast hU i (Finset.mem_range.mp hi)
  have hlog := Real.log_le_log (Finset.prod_pos hpos) hp
  rw [Real.log_prod (fun i hi => (hpos i hi).ne'), Real.log_pow] at hlog
  have hsum := Finset.sum_le_sum (s := Finset.range M)
    (fun i hi => hpiece i (Finset.mem_range.mp hi))
  rw [intervalIntegral.sum_integral_adjacent_intervals hint', ← Finset.mul_sum, h0, hlast] at hsum
  have he := hsum.trans (mul_le_mul_of_nonneg_left hlog hδ.le)
  have hnorm : δ * (M:ℝ) = 2 * Real.pi := div_mul_cancel₀ _ hMr.ne'
  rw [← mul_assoc, hnorm] at he
  change (2 * Real.pi)⁻¹ * (∫ θ in 0..2 * Real.pi, f θ) ≤ _
  simpa only [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] using
    mul_le_mul_of_nonneg_left he (inv_pos.mpr Real.two_pi_pos).le

/-- Cofinal rational product certificates with allowances tending to one
establish RH. Each good radius may have its own partition. -/
theorem rh_of_frequently_rationalArcCertificate {r : ℕ → ℝ} {u : ℕ → ℚ}
    (hr : Tendsto r atTop (𝓝[<] (1 : ℝ)))
    (hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 1))
    (h : ∃ᶠ n in atTop, RationalArcCertificate (r n) (u n)) : RiemannHypothesis := by
  apply rh_of_frequently_jensenMean_le hr (ε := fun n => Real.log (u n : ℝ))
  · simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hu
  have hp : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 :=
    ((lt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  exact (h.and_eventually (hr.eventually hp)).mono fun _ ⟨hc, h0, h1⟩ =>
    jensenMean_le_of_rationalArcCertificate h0 h1 hc

#print axioms jensenMean_le_of_rationalArcCertificate
/--
info: 'RiemannResearch.RH.Burnol.rh_of_frequently_rationalArcCertificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_frequently_rationalArcCertificate
end RiemannResearch.RH.Burnol
