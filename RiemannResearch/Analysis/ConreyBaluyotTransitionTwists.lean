import RiemannResearch.Analysis.ConreyBaluyotAveragedTwists
import RiemannResearch.Analysis.ConreyBaluyotPrimitiveTwistAssembly
import RiemannResearch.Analysis.ConreyBaluyotTransitionMoment

/-!
# The center-averaged rational-twist test on the Ingham transition strip

The exact pole and the Gaussian mass from outside the sharp height block are
retained before taking the real-part estimate. The width may be chosen for
each block and each abscissa. Baluyot, *On the Zeros of Riemann's Zeta-function*
(2017), §3.6, uses pointwise estimates in the centers to bound the sharp
dyadic moment. Here an averaged estimate only on the transition strip suffices.
https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320
-/

noncomputable section
open Complex Set MeasureTheory
open scoped BigOperators

namespace RiemannResearch.Analysis.ConreyBaluyot

open ActualZeroOrdinate

/-- The averaged core expressed directly through the collected finite
coefficients, both oriented rays, signed pole, and exterior Gaussian mass. -/
theorem averagedDyadicGaussianCore_eq_primitiveTwists (σ ε : ℝ) {y l Δ S : ℝ}
    (hy : 0 < y) (hl : 1 / 4 ≤ l) (hl1 : l < 1) (hΔ : 0 < Δ) (hS : 0 ≤ S)
    (angle : ℝ → ℕ × ℕ → ℝ)
    (ha : ∀ u, ∀ q ∈ (gaussianMollifierIndexPairs y ε).image primitiveTwistIndex,
      angle u q ∈ Ioo 0 Real.pi) :
    averagedDyadicGaussianCore σ y ε l Δ S =
      ∫ u in (S - Δ * Real.log S)..(2 * S + Δ * Real.log S),
        ((∑ q ∈ (gaussianMollifierIndexPairs y ε).image primitiveTwistIndex,
          primitiveTwistWeight (gaussianMollifierIndexPairs y ε)
            (gaussianMollifierTwistWeight σ y l) q *
            primitiveGaussianRayPair l Δ u (angle u q) q) -
          ((2 * Real.sqrt Real.pi / Δ : ℝ) : ℂ) * mollifiedGaussianPoleCoeff σ y ε l Δ u).re -
        ∫ t in (Ioc S (2 * S))ᶜ, Real.gaussianDensity (1 / Δ ^ 2) (t - u) *
          ‖mollifiedZeta σ y ε ((l : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  unfold averagedDyadicGaussianCore
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [← mollifiedGaussianMoment_eq_primitiveTwists σ ε u hy (by linarith only [hl]) hl1
    hΔ (angle u) (ha u), Complex.ofReal_re,
    mollifiedGaussianMoment_source_tail_identity σ y ε hl hl1.ne hΔ hS]
  ring

/-- A single center average with one chosen positive width at each retained
height and abscissa. T denotes the top of the block; its length is S = T/2. -/
def TransitionAveragedGaussianCore (θ ε A : ℝ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T → ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
    A < (σ - 1 / 2) * Real.log T →
    (4 / 3 - 2 * θ) * ((σ - 1 / 2) * Real.log T) < 2 * Real.log (Real.log T) →
    ∃ Δ : ℝ, 0 < Δ ∧ averagedDyadicGaussianCore σ ((T / 2) ^ θ) ε σ Δ (T / 2) ≤
      T / 2 + C * (T / 2) ^ (1 - 2 * θ * (σ - 1 / 2))

/-- Recover the sharp dyadic moment without broadening the transition strip
or imposing growth conditions on the chosen Gaussian widths. -/
theorem transitionDyadicMollifiedMoment_iff_averaged {θ ε A : ℝ} (hθ : 0 ≤ θ) :
    TransitionDyadicMollifiedMoment θ ε A ↔ TransitionAveragedGaussianCore θ ε A := by
  constructor
  · rintro ⟨C, H, hC, hH, hm⟩
    refine ⟨C, H, hC, hH, ?_⟩
    intro T hT σ hσ hlo hhi
    have hS : 1 ≤ T / 2 := by linarith only [hT, hH]
    have hb := (averagedDyadicGaussianCore_bounds σ ((T / 2) ^ θ) ε σ
      (show (0:ℝ) < 1 by norm_num) hS).2
    rw [show 2 * (T / 2) = T by ring] at hb
    exact ⟨1, zero_lt_one, hb.trans (hm T hT σ hσ hlo hhi)⟩
  · rintro ⟨C, H, hC, hH, hm⟩
    let q : ℝ := max 2 θ
    refine ⟨2 * (C + 2), max H (Real.exp (2 * q)), by positivity,
      hH.trans_le (le_max_left _ _), ?_⟩
    intro T hT σ hσ hlo hhi
    have hTH : 2 * H ≤ T := by linarith only [hT, le_max_left H (Real.exp (2*q))]
    have hS : 1 < T / 2 := by linarith only [hTH, hH]
    have hlog : 2 * q ≤ Real.log (T / 2) := by
      rw [← Real.log_exp (2*q)]
      apply Real.log_le_log (Real.exp_pos _)
      linarith only [hT, le_max_right H (Real.exp (2*q))]
    have hw : 2 * θ * (σ - 1 / 2) ≤ q := by
      have h := mul_le_mul_of_nonneg_left hσ.2 hθ
      dsimp only [q]
      linarith only [h, le_max_right (2:ℝ) θ]
    obtain ⟨Δ, hΔ, hc⟩ := hm T hTH σ hσ hlo hhi
    have hsharp := mollifiedSecondMoment_le_of_averagedDyadicGaussianCore
      σ ((T / 2) ^ θ) ε σ (T := T / 2) (q := q) (w := 2 * θ * (σ - 1 / 2))
      hS hΔ hC (le_max_left _ _) hw hlog hc
    simpa only [show 2 * (T / 2) = T by ring] using hsharp

/-- For the actual zero count, no moment bound on a wider range of abscissae
and no pointwise estimates at individual padded centers are needed. -/
theorem uniformSelbergDensity_of_transitionAveragedTwists {θ ε A : ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2 / 3) (hε : 0 ≤ ε)
    (h : TransitionAveragedGaussianCore θ ε A) : UniformSelbergDensity (2 * θ) :=
  uniformSelbergDensity_of_transitionDyadicMollifiedMoment hθ hθhi hε
    ((transitionDyadicMollifiedMoment_iff_averaged hθ.le).2 h)

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_of_transitionAveragedTwists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_of_transitionAveragedTwists

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.averagedDyadicGaussianCore_eq_primitiveTwists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms averagedDyadicGaussianCore_eq_primitiveTwists

end RiemannResearch.Analysis.ConreyBaluyot
