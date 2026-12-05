import RiemannResearch.Analysis.MontgomeryAmplitudeResidual
import RiemannResearch.Analysis.MontgomeryFejerCertificate

/-! # A multiplicity-adjusted amplitude certificate for the critical line

The signed model and residual are those of `MontgomeryAmplitudeResidual`.
Subtracting the analytic diagonal permits arbitrary analytic order on the
critical line. Distinct zeros related by reflection contribute at least two
ordered pairs at a common ordinate.
-/

noncomputable section

open Filter MeasureTheory Zeta23
open scoped Topology ENNReal BigOperators

namespace RiemannResearch.Analysis.MontgomeryAmplitudeResidual

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryFormFactor

/-- The exact residual norm allowed by a positive signed-power margin. -/
theorem residual_budget_lt_iff_sqrt_lt {q e d : ℝ} (hq : 0 ≤ q)
    (he : 0 ≤ e) (hd : 0 < d) :
    2 * Real.sqrt q * Real.sqrt e + e < d ↔
      Real.sqrt e < Real.sqrt (q + d) - Real.sqrt q := by
  have hsum : 0 ≤ Real.sqrt q + Real.sqrt e :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hqd : 0 ≤ q + d := add_nonneg hq hd.le
  have hs := Real.sq_sqrt hq
  have hr := Real.sq_sqrt he
  have ht := Real.sq_sqrt hqd
  constructor
  · intro h
    by_contra! hn
    have hle : Real.sqrt (q + d) ≤ Real.sqrt q + Real.sqrt e := by linarith only [hn]
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    nlinarith only [h, hs, hr, ht, hsq]
  · intro h
    have hlt : Real.sqrt q + Real.sqrt e < Real.sqrt (q + d) := by linarith only [h]
    have hsq := mul_self_lt_mul_self hsum hlt
    nlinarith only [hs, hr, ht, hsq]

/-- A positive residual threshold written without subtraction of two roots. -/
theorem sqrt_margin_eq_div_add_sqrt {q d : ℝ} (hq : 0 ≤ q) (hd : 0 < d) :
    Real.sqrt (q + d) - Real.sqrt q = d / (Real.sqrt (q + d) + Real.sqrt q) := by
  have hqd : 0 < q + d := add_pos_of_nonneg_of_pos hq hd
  have hden : 0 < Real.sqrt (q + d) + Real.sqrt q :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hqd) (Real.sqrt_nonneg _)
  apply (eq_div_iff hden.ne').2
  nlinarith only [Real.sq_sqrt hqd.le, Real.sq_sqrt hq]

/-- A signed Fourier amplitude fit below the multiplicity-adjusted absolute
threshold on arbitrarily large prefixes forces every nontrivial zero onto
the critical line. -/
theorem rh_of_cofinal_analytic_amplitude_certificates
    (h : ∃ᶠ T : ℝ in atTop, ∃ (w f : ℝ → ℝ) (B : ℝ → ℂ),
      Integrable w ∧ (∀ x, f x = ∫ v, w v * Real.cos (2 * Real.pi * x * v)) ∧
      f 0 = 1 ∧ (∀ x, 0 < x → 0 ≤ f x) ∧
      Integrable (fun v => w v * ‖B v‖ ^ 2) ∧
      MemLp (weightedAmplitude w B) 2 volume ∧
      MemLp (weightedAmplitude w (actualAmplitude T - B)) 2 volume ∧
      spectralPower w B + 2 * Real.sqrt (spectralPower (fun v => |w v|) B) *
        Real.sqrt (spectralPower (fun v => |w v|) (actualAmplitude T - B)) +
        spectralPower (fun v => |w v|) (actualAmplitude T - B) <
          (analyticPairCount T : ℝ) + 2) : RiemannHypothesis := by
  apply cofinal_fejer_critical_line_iff_RH.mp
  intro H
  obtain ⟨T, ⟨⟨w, f, B, hw, hinv, h0, hpos, hB, hM, hE, hsmall⟩, hHT, hT⟩⟩ :=
    (h.and_eventually ((eventually_ge_atTop H).and (eventually_gt_atTop (1 : ℝ)))).exists
  have hlt := (collision_le_model_plus_residual hT hw hinv h0 hpos B hB hM hE).trans_lt hsmall
  have hnat : actualCollision T < analyticPairCount T + 2 := by exact_mod_cast hlt
  have hall : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
    intro ρ hρ
    by_contra hoff
    have hbad := two_le_distinctZeroCollision_of_off_line hρ hoff
    have hid := collision_eq_analytic_add_distinctZeroCollision T
    omega
  obtain ⟨R,hR,hcap⟩ := (fejer_critical_line_iff hT).2 hall
  exact ⟨T,R,hHT,hT,hR,hcap⟩

/-- At height `T`, the arithmetic input is a weighted residual norm below
`d / (√(q+d) + √q)`. The margin `d` uses signed model power, whereas `q`
uses the absolute weight. -/
theorem rh_of_cofinal_analytic_residual_norm
    (h : ∃ᶠ T : ℝ in atTop, ∃ (w f : ℝ → ℝ) (B : ℝ → ℂ),
      Integrable w ∧ (∀ x, f x = ∫ v, w v * Real.cos (2 * Real.pi * x * v)) ∧
      f 0 = 1 ∧ (∀ x, 0 < x → 0 ≤ f x) ∧
      Integrable (fun v => w v * ‖B v‖ ^ 2) ∧
      MemLp (weightedAmplitude w B) 2 volume ∧
      MemLp (weightedAmplitude w (actualAmplitude T - B)) 2 volume ∧
      (let d := (analyticPairCount T : ℝ) + 2 - spectralPower w B
       let q := spectralPower (fun v => |w v|) B
       let e := spectralPower (fun v => |w v|) (actualAmplitude T - B)
       0 < d ∧ Real.sqrt e < d / (Real.sqrt (q + d) + Real.sqrt q))) :
    RiemannHypothesis := by
  apply rh_of_cofinal_analytic_amplitude_certificates
  apply h.mono
  rintro T ⟨w, f, B, hw, hinv, h0, hpos, hB, hM, hE, hd, hsmall⟩
  refine ⟨w, f, B, hw, hinv, h0, hpos, hB, hM, hE, ?_⟩
  have hn (X : ℝ → ℂ) : 0 ≤ spectralPower (fun v => |w v|) X :=
    integral_nonneg fun v => mul_nonneg (abs_nonneg (w v)) (sq_nonneg ‖X v‖)
  have hbudget := (residual_budget_lt_iff_sqrt_lt (hn B)
    (hn (actualAmplitude T - B)) hd).2
    (lt_of_lt_of_eq hsmall (sqrt_margin_eq_div_add_sqrt (hn B) hd).symm)
  linarith only [hbudget]

/--
info: 'RiemannResearch.Analysis.MontgomeryAmplitudeResidual.rh_of_cofinal_analytic_amplitude_certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_cofinal_analytic_amplitude_certificates

/--
info: 'RiemannResearch.Analysis.MontgomeryAmplitudeResidual.rh_of_cofinal_analytic_residual_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_cofinal_analytic_residual_norm

end RiemannResearch.Analysis.MontgomeryAmplitudeResidual
