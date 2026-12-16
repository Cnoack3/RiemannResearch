import RiemannResearch.RH.PrimeAiryDisplacement
import RiemannResearch.RH.PrimeAiryCost
import RiemannResearch.Analysis.ArithmeticKPZ
import RiemannResearch.Analysis.ParabolicGrowth
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.RH.PrimeAiryGrid

/-!
# Reading the same defect from the prime grid and the two clocks

Source: C. Noack, Prime phases and the Airy sheet, Corollary 7 and
Theorem 10. The new part is the common normalization. In particular,
the price in the inner limit is the actual CDF cost, not a parameter
in a hypothesis. All stochastic model inputs remain visible.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open RiemannResearch.Analysis.ArithmeticKPZ

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → ℝ → ℝ) {F : ℝ → ℝ}

/-- The inner limit is evaluated at fixed center before moving the center. -/
def outerCost (s : ℕ) : ℝ := (s:ℝ)^3 * limUnder atTop
  (fun n : ℕ => normalizedCost n (cdf μ A s n 0))

theorem cost_displacement (h : SharpLeft F) (ext : LandscapeData μ A F) :
    Tendsto (outerCost μ A) atTop (𝓝 (maximalDisplacement^3)) := by
  refine cubic_outer_limit.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with s hs
  unfold outerCost
  rw [(landscape_rate μ A h ext hs).2.limUnder_eq]

theorem cost_zero_iff_RH (h : SharpLeft F) (ext : LandscapeData μ A F) :
    Tendsto (outerCost μ A) atTop (𝓝 0) ↔ RiemannHypothesis := by
  have he := cost_displacement μ A h ext
  rw [← maximalDisplacement_eq_zero_iff_RH]
  constructor
  · intro ht
    by_contra hne
    exact (pow_ne_zero 3 hne) (tendsto_nhds_unique he ht)
  · intro hz
    simpa only [hz,zero_pow (by decide : (3:ℕ) ≠ 0)] using he

/-- Equal zero criteria for an actual probability cost and a sheet kernel. -/
theorem cost_zero_iff_sheet (h : SharpLeft F) (ext : LandscapeData μ A F)
    {S : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ v, |S v 0 + v ^ 2| ≤ C * (1 + |v|)) :
    Tendsto (outerCost μ A) atTop (𝓝 0) ↔
      Speed (airy (zeroMass 0) (sheetKernel S)) 0 :=
  (cost_zero_iff_RH μ A h ext).trans (single_sheet_iff_RH hC hs).symm

/-- Physical time. The shift is t/24; the variational clock has speed D²/4. -/
theorem physical_zero_iff_RH {K : ℝ → ℝ → ℝ}
    (hs : Shape (centered K)) (hm : ∀ t, Measurable (K t)) :
    Speed (fun t => kpz (zeroMass 0) K t + t/24) 0 ↔ RiemannHypothesis := by
  have hh := physical_kpz_speed hs hm (le_refl (0:ℝ))
  rw [show strip 0 = maximalDisplacement from by
      simp [strip,max_eq_left maximalDisplacement_nonneg]] at hh
  rw [← maximalDisplacement_eq_zero_iff_RH]
  constructor
  · intro ht
    have he := tendsto_nhds_unique hh ht
    nlinarith
  · intro hd
    simpa [hd] using hh

theorem cost_zero_iff_physical (h : SharpLeft F) (ext : LandscapeData μ A F)
    {K : ℝ → ℝ → ℝ} (hs : Shape (centered K)) (hm : ∀ t, Measurable (K t)) :
    Tendsto (outerCost μ A) atTop (𝓝 0) ↔
    Speed (fun t => kpz (zeroMass 0) K t + t/24) 0 :=
  (cost_zero_iff_RH μ A h ext).trans (physical_zero_iff_RH hs hm).symm

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cost_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cost_displacement
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cost_zero_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cost_zero_iff_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cost_zero_iff_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cost_zero_iff_sheet
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.physical_zero_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_zero_iff_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.cost_zero_iff_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cost_zero_iff_physical

end RiemannResearch.RH.Burnol.PrimeAiryGrid
