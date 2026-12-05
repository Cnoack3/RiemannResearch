import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace

/-!
# Simple critical zeros from a one-sided signed prime trace

Goldston, Lee, Schettler and Suriajaya, *Pair Correlation Conjecture for the
zeros of the Riemann zeta-function I*, §§5–8, https://arxiv.org/abs/2503.15449,
use the unconditional Fujii variance estimate and the full positive-gap
conjecture. Here a lower estimate for the integrated actual prime–zero trace
at arbitrarily large fixed widths suffices for the same counting conclusion.
The Fujii estimate and the one-sided trace input are explicit hypotheses.
-/

noncomputable section

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter Asymptotics Zeta23 MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate
open scoped Topology

/-- Widths can be arbitrarily sparse. Heights are eventually unrestricted
after each test width and its tolerance have been selected. -/
def CofinalSignedTraceLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ R : ℝ, max B 1 ≤ R ∧
    ∀ᶠ T : ℝ in atTop, -ε ≤ cesaroSignedTrace T R

/-- The fixed-width Fujii estimate absorbs the moment error at *every*
sufficiently large fixed width. This permits independently selected trace widths. -/
theorem eventually_small_moment_deficit_of_fujii (hf : FujiiArgumentIncrementUpper)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop, shortWindowMomentDeficit T R ≤ ε := by
  obtain ⟨C, hC, hfujii⟩ := hf
  let δ := ε / (3 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hl : IsLittleO atTop Real.log (fun x : ℝ => x) := by
    simpa only [Real.rpow_one] using isLittleO_log_rpow_atTop (r := 1) zero_lt_one
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hl.bound hδ)
  filter_upwards [eventually_ge_atTop (max (1 : ℝ) R₀)] with R hR
  have hR1 := (le_max_left (1 : ℝ) R₀).trans hR
  have hRpos := zero_lt_one.trans_le hR1
  have hR₂ : R₀ ≤ R + 2 := (le_max_right (1 : ℝ) R₀).trans (by linarith)
  have hlog : Real.log (R + 2) ≤ δ * (R + 2) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R + 2)] using hR₀ _ hR₂
  have hbudget : (C + 1) * Real.log (R + 2) ≤ ε * R := calc
    _ ≤ (C + 1) * (δ * (R + 2)) := mul_le_mul_of_nonneg_left hlog (by linarith)
    _ ≤ (C + 1) * (δ * (3 * R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hδ.le) (by linarith)
    _ = _ := by dsimp [δ]; field_simp [show C + 1 ≠ 0 by linarith] <;> ring
  have hlogpos : 0 < Real.log (R + 2) := Real.log_pos (by linarith)
  have hdiff := (unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hRpos.le).eventually
    (gt_mem_nhds hlogpos)
  filter_upwards [hdiff, hfujii R hR1] with T h1 h2
  change (unfoldedWindowEnergy T R - R ^ 2) / R ≤ ε
  apply (div_le_iff₀ hRpos).2
  linarith only [h1, h2, hbudget]

/-- No upper comparison for the actual trace and no all-width PCC assumption
are required for the horizontal collision limit. -/
theorem collision_limit_of_cofinal_signedTrace_lower (hf : FujiiArgumentIncrementUpper)
    (hs : CofinalSignedTraceLower) :
    Tendsto (fun T : ℝ => (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)))
      atTop (𝓝 1) := by
  apply collision_limit_of_integratedGapDeficits
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_small_moment_deficit_of_fujii hf he)
  obtain ⟨R, hR, htrace⟩ := hs (ε / 3) he B
  have hR1 := (le_max_right B 1).trans hR
  have hRpos := zero_lt_one.trans_le hR1
  refine ⟨R, hR1, ?_⟩
  have hc := (cesaroSignedTrace_add_gapDeficit_fixed hRpos).eventually (gt_mem_nhds he)
  filter_upwards [hB R ((le_max_left B 1).trans hR), htrace, hc] with T hmoment ht hsum
  linarith only [hmoment, ht, hsum]

/-- All GLSS count asymptotics, including density one of simple critical zeros,
from the published variance input and a sparse one-sided arithmetic test. -/
theorem glss_counts_of_cofinal_signedTrace_lower (hf : FujiiArgumentIncrementUpper)
    (hs : CofinalSignedTraceLower) : GLSSCountAsymptotics := by
  have hc := collision_limit_of_cofinal_signedTrace_lower hf hs
  apply glss_counts_of_horizontal_multiplicity
  have hN := isEquivalent_of_tendsto_one (u := fun T : ℝ => (Ncount 0 T : ℝ))
    (v := fun T => T * Real.log T / (2 * Real.pi)) tendsto_count_div_mainTerm
  have hC := isEquivalent_of_tendsto_one (u := fun T : ℝ => (actualCollision T : ℝ))
    (v := fun T => T * Real.log T / (2 * Real.pi)) hc
  simpa only [actualCollision_eq_sum_multiplicity_sq, Nat.cast_sum, Nat.cast_pow] using
    hC.trans hN.symm

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.glss_counts_of_cofinal_signedTrace_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glss_counts_of_cofinal_signedTrace_lower

end RiemannResearch.Analysis.MontgomeryPrimeTrace
