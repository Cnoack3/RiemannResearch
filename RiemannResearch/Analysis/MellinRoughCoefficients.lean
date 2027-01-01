import RiemannResearch.Analysis.MellinRoughMean
import RiemannResearch.Analysis.MellinTotientLoss
import RiemannResearch.Analysis.MellinRoughPairs
import RiemannResearch.Analysis.MellinTruncation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Both reciprocal weights and the double coefficient

Source: Note 487 and CompositeMellinEstimates, at z = X^(1/(log log X)^2).
All three coefficients have arbitrary logarithmic savings in the
range used in Notes 458 and 493. There is no prime-distribution hypothesis.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.CompositeMellinTransfer

def alpha (X : ℕ) (Y : ℝ) :=
  ∑ d ∈ roughRange X ⌊Y⌋₊, signedRecip d

def alphaPhi (X : ℕ) (Y : ℝ) :=
  ∑ d ∈ roughRange X ⌊Y⌋₊, (ArithmeticFunction.moebius d : ℝ) / Nat.totient d

theorem alpha_rapid {Y : ℕ → ℝ}
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X) :
    Rapid (fun X => alpha X (Y X)) := rough_rapid hy

theorem alphaPhi_rapid {Y : ℕ → ℝ}
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X)
    (hu : ∀ᶠ X : ℕ in atTop, ⌊Y X⌋₊ ≤ X) :
    Rapid (fun X => alphaPhi X (Y X)) := by
  intro a
  have h := (totient_difference_rapid (fun X => ⌊Y X⌋₊) hu a).add (alpha_rapid hy a)
  rw [add_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun X => ?_
  simp only [alphaPhi, alpha, roughRange, signedRecip, sum_sub_distrib, mul_sub, sub_add_cancel]

theorem rough_range {Y T : ℕ → ℝ} (h : Admissible Y T)
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X) :
    ∀ᶠ X : ℕ in atTop, ⌊Y X⌋₊ ≤ X := by
  filter_upwards [h, parameters h hy, buffer_le] with X ha hp hb
  have hY : Y X ≤ (X : ℝ) :=
    (le_mul_of_one_le_right ha.1.le ((buffer_one X).trans hb)).trans hp.2.2.2.1
  exact_mod_cast (Nat.floor_le ha.1.le).trans hY

def CoefficientDecay (Y : ℕ → ℝ) : Prop :=
  (Rapid fun X => alpha X (Y X)) ∧
  (Rapid fun X => alphaPhi X (Y X)) ∧
  (Rapid fun X => roughPair X ⌊Y X⌋₊)

theorem note487_weights {Y : ℕ → ℝ}
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X)
    (hu : ∀ᶠ X : ℕ in atTop, ⌊Y X⌋₊ ≤ X) : CoefficientDecay Y :=
  ⟨alpha_rapid hy, alphaPhi_rapid hy hu,
   pair_rapid_of_mean (fun X => ⌊Y X⌋₊) hu (alpha_rapid hy)⟩

theorem wide_coefficients {Y T : ℕ → ℝ} (h : Admissible Y T)
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X) :
    CoefficientDecay Y :=
  note487_weights hy (rough_range h hy)

theorem both_cutoffs : CoefficientDecay original ∧ CoefficientDecay alternate :=
  ⟨wide_coefficients six_bands.1.2.2 (cutoff_lower.mono fun _ h => h.1),
   wide_coefficients six_bands.2.2.2 (cutoff_lower.mono fun _ h => h.2)⟩

end RiemannResearch.Analysis.CompositeMellinTransfer
