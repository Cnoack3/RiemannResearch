import RiemannResearch.Analysis.MontgomeryFixedFrequencyResidual
import RiemannResearch.Analysis.MontgomeryHorizontalTransfer
import RiemannResearch.Analysis.MontgomerySharpEdgeLayer
import RiemannResearch.Analysis.MontgomeryFormFactor
import RiemannResearch.Analysis.MontgomeryBGSTBTransitionComponents
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FMZPrimeRHComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed criterion for the ordinate form factor at every positive frequency

Sources: RH editions of the Montgomery and band-edge papers, p. i.
The convention counts positive-height occurrences with multiplicity.
Compare BGSTB, corrected §3, https://arxiv.org/html/2501.14545v3.
The spectral target is pointwise. Convergence integrated against tests
and the higher correlations of the sine process are separate questions.
-/
noncomputable section
open Filter Zeta23 Set
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryHorizontalTransfer
open MontgomeryFormFactor ActualZeroOrdinate FMZQuantitativeEndpoint
open MontgomeryHorizontalBessel

theorem sharp_eq_ordinate {T : ℝ} (h : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2) (α : ℝ) :
    sharpFormFactor T α = formFactor T α := by
  rw [sharpFormFactor, formFactor_eq_rawIntegral]
  simp only [sharpIntegral, rawIntegral, fun u => landau_eq_ordinate_of_cutoff T u h]

theorem defect_zero {T : ℝ} (h : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2) (α : ℝ) :
    horizontalDefect T α = 0 := by
  have hc (u : ℝ) : coshCorrection T u = 0 := by
    have he := exact_signed_correction T u
    rw [landau_eq_ordinate_of_cutoff T u h] at he
    exact sub_eq_self.mp he.symm
  simp [horizontalDefect, defectIntegral, hc]

/-- Arbitrary profile at a fixed positive frequency. -/
theorem profile_iff (rh : RiemannHypothesis) {α : ℝ} (hα : 0 < α) (v : ℝ) :
    Tendsto (fun T : ℝ => formFactor T α) atTop (𝓝 v) ↔
    Tendsto (fun T : ℝ => normalizedThirdAndPrimeOffDiagonal T α) atTop (𝓝 (v - α)) := by
  have hh := sharpFormFactor_sub_normalizedThirdAndPrimeOffDiagonal_tendsto hα
  have he (T : ℝ) := sharp_eq_ordinate
    (T := T) (fun _ hz => RH_implies_on_line rh (mem_cutoff.mp hz).1) α
  simp_rw [he] at hh
  constructor
  · intro h
    simpa only [sub_sub_cancel] using h.sub hh
  · intro h
    have hlim := hh.add h
    rw [show α + (v - α) = v by ring] at hlim
    simpa only [sub_add_cancel] using hlim

theorem pointwise_iff (rh : RiemannHypothesis) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun T : ℝ => formFactor T α) atTop (𝓝 (min α 1)) ↔
    Tendsto (fun T : ℝ => normalizedThirdAndPrimeOffDiagonal T α) atTop
      (𝓝 (-max (α - 1) 0)) := by
  rw [profile_iff rh hα]
  have hh : min α 1 - α = -max (α - 1) 0 := by
    rcases le_total α 1 with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  rw [hh]

/-- Simultaneous convergence in the product topology. No uniformity in
the frequencies is silently inferred from the pointwise conditions. -/
theorem joint_profile_iff {ι : Type*} (rh : RiemannHypothesis)
    (a v : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (fun T : ℝ => fun i => formFactor T (a i)) atTop (𝓝 v) ↔
    Tendsto (fun T : ℝ => fun i => normalizedThirdAndPrimeOffDiagonal T (a i))
      atTop (𝓝 (fun i => v i - a i)) := by
  rw [tendsto_pi_nhds, tendsto_pi_nhds]
  exact forall_congr' fun i => profile_iff rh (ha i) (v i)

theorem edge_bounds {T x D M C : ℝ} (h : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2)
    (hT : 3 ≤ T) (hx : T ≤ x) (hxmax : x ≤ T * Real.log T / 8)
    (hC : 0 ≤ C) (hD : |D - Real.log x| ≤ C)
    (hM : ∀ w ∈ Icc (1 : ℝ) (T / 4),
      |M - T * D| ≤ C * (w * D + x * (1 + Real.log (T / w))))
    (hF : |T * Real.log T * sharpFormFactor T (Real.log x / Real.log T) - M| ≤ C * x) :
    let y := x / (T * Real.log T)
    |formFactor T (Real.log x / Real.log T) - Real.log x / Real.log T| ≤
      (C * (C + 5)) * (y * (1 + Real.log (1 / y))) ∧
    |formFactor T (Real.log x / Real.log T) - 1| ≤
      (C * (C + 5) + 1) * (y * (1 + Real.log (1 / y))) := by
  simpa only [sharp_eq_ordinate h] using
    sharpFormFactor_edgeLayer_le hT hx hxmax hC hD hM hF

/-- info: 'RiemannResearch.Analysis.MontgomeryHorizontalTransfer.pointwise_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_iff

/-- info: 'RiemannResearch.Analysis.MontgomeryHorizontalTransfer.joint_profile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_profile_iff

/-- info: 'RiemannResearch.Analysis.MontgomeryHorizontalTransfer.edge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_bounds

end RiemannResearch.Analysis.MontgomeryHorizontalTransfer
