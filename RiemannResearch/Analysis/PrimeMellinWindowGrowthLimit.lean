import RiemannResearch.Analysis.PrimeMellinWindowGrowth
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact growth rate of the signed Mellin window energy

The largest observed displacement increases to the supremum over all
positive heights. A frequency dominating the logarithm of the sample
size recovers this supremum from the energy at any positive bandwidth.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeMellinWindowEnergy

open ActualZeroOrdinate ActualZeroCoshMass MontgomeryFormFactor

theorem maxDisplacement_mono : Monotone maxDisplacement := by
  intro S T hST
  obtain ⟨hn, hm, _⟩ := maxDisplacement_spec T
  rcases (maxDisplacement_spec S).2.2 with hz | ⟨ρ, hρ, he⟩
  · exact hz.trans_le hn
  · exact he.symm.trans_le (hm ρ (cutoff_subset_of_le hST hρ))

theorem maxDisplacement_bdd : BddAbove (Set.range maxDisplacement) := by
  refine ⟨1/2, ?_⟩
  rintro _ ⟨T, rfl⟩
  rcases (maxDisplacement_spec T).2.2 with hz | ⟨ρ, hρ, he⟩
  · rw [hz]; norm_num
  · exact he.symm.trans_le (displacement_lt_half hρ).le

/-- Every finite positive-height cutoff is included in the supremum. -/
theorem sup_maxDisplacement_zero_iff_RH :
    (⨆ T : ℝ, maxDisplacement T) = 0 ↔ RiemannHypothesis := by
  have hrh := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  constructor
  · intro hz
    apply hrh.mp
    intro T ρ hρ
    have hm := ((maxDisplacement_spec T).2.1 ρ hρ).trans (le_ciSup maxDisplacement_bdd T)
    rw [hz] at hm
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hm (abs_nonneg _)))
  · intro h
    apply le_antisymm
    · apply ciSup_le
      intro T
      rcases (maxDisplacement_spec T).2.2 with hz | ⟨ρ, hρ, he⟩
      · exact hz.le
      · rw [← he, hrh.mpr h T ρ hρ, sub_self, abs_zero]
    · exact (maxDisplacement_spec 0).1.trans (le_ciSup maxDisplacement_bdd 0)

/-- The additive unit keeps the readout defined when the energy vanishes. -/
def energyLogRate (A T R u : ℝ) : ℝ :=
  Real.log (1 + windowEnergy (windowHeights 0 T) (jumpExcess A u) R) / (2*u)

/-- Along any sufficiently fast frequency schedule, the exact limit reads
the extreme displacement even if its frequency among occurrences is zero. -/
theorem energyLogRate_tendsto {ι : Type*} {l : Filter ι} {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) {T R u : ι → ℝ}
    (hT : Tendsto T l atTop) (hR : ∀ᶠ i in l, 0 < R i)
    (hu : Tendsto u l atTop)
    (hc : Tendsto (fun i => Real.log (1 + (Ncount 0 (T i) : ℝ)^2) / (2*u i)) l (𝓝 0)) :
    Tendsto (fun i => energyLogRate A (T i) (R i) (u i)) l
      (𝓝 (⨆ t : ℝ, maxDisplacement t)) := by
  have hm := (tendsto_atTop_ciSup maxDisplacement_mono maxDisplacement_bdd).comp hT
  have h2 : Tendsto (fun i => 2*u i) l atTop := tendsto_atTop.mpr
    fun b => (hu.eventually (eventually_ge_atTop (b/2))).mono fun _ h => by linarith
  have he := (tendsto_const_nhds (x := Real.log 16)).div_atTop h2
  have hlo := hm.sub he
  have hhi := hm.add hc
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hR, hu.eventually (eventually_gt_atTop 0)] with i hr hp
    exact (log_windowEnergy_bounds (T := T i) hA hb hr hp).1
  · filter_upwards [hR, hu.eventually (eventually_gt_atTop 0)] with i hr hp
    exact (log_windowEnergy_bounds (T := T i) hA hb hr hp).2

/-- An explicit frequency with upper logarithmic error at most 1/(2T). -/
def peakFrequency (T : ℝ) : ℝ := T * (1 + Real.log (1 + (Ncount 0 T : ℝ)^2))

/-- The prescribed frequency recovers the global supremum unconditionally. -/
theorem peakFrequency_energyLogRate_tendsto {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) {R : ℝ → ℝ}
    (hR : ∀ᶠ T in atTop, 0 < R T) :
    Tendsto (fun T => energyLogRate A T (R T) (peakFrequency T)) atTop
      (𝓝 (⨆ t : ℝ, maxDisplacement t)) := by
  have hlog (T : ℝ) : 0 ≤ Real.log (1 + (Ncount 0 T : ℝ)^2) :=
    Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have ht : Tendsto peakFrequency atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0:ℝ)] with T hb' hp
    exact hb'.trans (le_mul_of_one_le_right hp (le_add_of_nonneg_right (hlog T)))
  apply energyLogRate_tendsto hA hb tendsto_id hR ht
  have h2 : Tendsto (fun T : ℝ => 2*T) atTop atTop := tendsto_atTop.mpr
    fun b => (eventually_ge_atTop (b/2)).mono fun _ h => by linarith
  have he := (tendsto_const_nhds (x := (1:ℝ))).div_atTop h2
  apply squeeze_zero' _ _ he
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with T hp
    exact div_nonneg (hlog T) (mul_nonneg (by norm_num) hp.le)
  · filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (eventually_gt_atTop 0)]
      with T hp hu
    change Real.log (1 + (Ncount 0 T : ℝ)^2) / (2 * peakFrequency T) ≤ 1 / (2*T)
    rw [div_le_div_iff₀ (by positivity) (by positivity), peakFrequency]
    linarith only [hp]

end RiemannResearch.Analysis.PrimeMellinWindowEnergy
